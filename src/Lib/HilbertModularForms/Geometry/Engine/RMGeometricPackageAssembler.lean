module

public import Lib.HilbertModularForms.Geometry.Engine.AuxFullLevelBuilder
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspSplitBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMFlatBridgeAndShimura
public import Lib.HilbertModularForms.Geometry.Engine.RationalCurveBridge
public import Lib.HilbertModularForms.Geometry.Engine.SchemeHodgeGlobal
public import Lib.HilbertModularForms.Geometry.Engine.Sil24GeomBuilder
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
import Lib.HilbertModularForms.Interface.HilbertNewforms
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Explicit-Immersion `AuxFullLevelGeom` / `Sil24Prop82Geom` & `GeometricHMFEngineProp` Assembler -/
@[expose] public section
noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Limits MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine

/-! ### 1. Explicit-immersion `AuxFullLevelGeom` assembler -/
section AuxFullLevelExplicit

/-- Helper discharging `(p : Γ(Y, ⊤)) ≠ 0` from any `Spec (.of ℂ)`-point of `Y`. -/
theorem natCast_prime_ne_zero_of_complex_point {p : ℕ} [Fact p.Prime] {Y : Scheme.{0}} (η : Spec (.of ℂ) ⟶ Y) :
    (p : Γ(Y, ⊤)) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun x ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (η.appTop x)) h0
  simp only [map_natCast, map_zero] at h1; exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero h1

/-- Explicit-immersion input bundle for `AuxFullLevelGeom D`, stating `hω_ample` directly against
`projSpaceTwistingSheafOne T` and deriving `hMonoP` automatically from `[IsIntegral Y_N]`. -/
structure AuxFullLevelExplicitData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P) : Type 1 where
  O_N : Type
  [instCommRingON : CommRing O_N]
  [instIsDomainON : IsDomain O_N]
  [instIsDVRON : IsDiscreteValuationRing O_N]
  [instAlgON : Algebra ℤ_[p] O_N]
  [instFinON : Module.Finite ℤ_[p] O_N]
  T : Type
  [instFiniteT : Finite T]
  Y_N : Scheme.{0}
  [instIntegralY : AlgebraicGeometry.IsIntegral Y_N]
  hp_ne_zero : (p : Γ(Y_N, ⊤)) ≠ 0
  i_N : Y_N ⟶ New.ProjSpace T ⨯ Spec (.of O_N)
  [instClosedI : IsClosedImmersion i_N]
  ω : InvertibleSheaf Y_N
  m_N : ℕ
  hm_N : 0 < m_N
  d_N : ℕ
  hd_N : 0 < d_N
  hω_ample : Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow ω m_N) d_N).obj ≅ ((InvertibleSheaf.pullback (i_N ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T)).obj)
  hasseFullPow : ∀ n : ℕ, Γ(cokernel ((TauCeti.tensorPow ω (n * (p - 1))).obj.globalSectionsSmul (p : Γ(Y_N, ⊤))), ⊤)
  qexpFull : ∀ k : ℕ, Γ((TauCeti.tensorPow ω k).obj, ⊤) →ₗ[ℤ] QExpansion F O_N
  constFull : ∀ k : ℕ, Γ((TauCeti.tensorPow ω k).obj, ⊤) →ₗ[ℤ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O_N)
  qexpFull_mulFull : ∀ {k₁ k₂ : ℕ} (x : Γ((TauCeti.tensorPow ω k₁).obj, ⊤)) (y : Γ((TauCeti.tensorPow ω k₂).obj, ⊤)), qexpFull (k₁ + k₂) (fullLevelMul ω x y) = QExpansion.mul P (qexpFull k₁ x) (qexpFull k₂ y)
  constFull_mulFull : ∀ {k₁ k₂ : ℕ} (x : Γ((TauCeti.tensorPow ω k₁).obj, ⊤)) (y : Γ((TauCeti.tensorPow ω k₂).obj, ⊤)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), constFull (k₁ + k₂) (fullLevelMul ω x y) g = constFull k₁ x g * constFull k₂ y g
  lift_hasseFullPow_mod_p : ∀ (n : ℕ) (A₀ : Γ((TauCeti.tensorPow ω (n * (p - 1))).obj, ⊤)), (cokernel.π ((TauCeti.tensorPow ω (n * (p - 1))).obj.globalSectionsSmul (p : Γ(Y_N, ⊤)))).app ⊤ A₀ = hasseFullPow n → (∀ 𝔪 : (Ideal (𝓞 F))⁰, (p : O_N) ∣ (qexpFull _ A₀).coeff 𝔪) ∧ (∀ c : NarrowClassGroup F, (p : O_N) ∣ (qexpFull _ A₀).const c - 1) ∧ (∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], (p : O_N) ∣ constFull _ A₀ g - 1)
  Δ : Type
  [instGroupΔ : Group Δ]
  [instFiniteΔ : Finite Δ]
  act : ∀ k : ℕ, Δ →* Module.End ℤ (Γ((TauCeti.tensorPow ω k).obj, ⊤))
  act_preserves_one_mod : ∀ (k : ℕ), Even k → ∀ (r : ℕ) (δ : Δ) (A : Γ((TauCeti.tensorPow ω k).obj, ⊤)), (∀ 𝔪, (p : O_N) ^ r ∣ (qexpFull k A).coeff 𝔪) → (∀ c, (p : O_N) ^ r ∣ (qexpFull k A).const c - 1) → (∀ g, (p : O_N) ^ r ∣ constFull k A g - 1) → (∀ 𝔪, (p : O_N) ^ r ∣ (qexpFull k (act k δ A)).coeff 𝔪) ∧ (∀ c, (p : O_N) ^ r ∣ (qexpFull k (act k δ A)).const c - 1) ∧ (∀ g, (p : O_N) ^ r ∣ constFull k (act k δ A) g - 1)
  descend_invariants : ∀ (k : ℕ), Even k → 1 ≤ k → ∀ (S : Γ((TauCeti.tensorPow ω k).obj, ⊤)), (∀ δ : Δ, act k δ S = S) → ∃ S₁ : D.AlgHMF k 1 ℤ_[p], (∀ a : NarrowRayClassGroup 1, D.diamondAlg k 1 ℤ_[p] a S₁ = S₁) ∧ QExpansion.map (algebraMap ℤ_[p] O_N) (D.qexpAlg k 1 ℤ_[p] S₁) = qexpFull k S ∧ ∀ g, algebraMap ℤ_[p] O_N (D.constAlg k 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] S₁ g) = constFull k S g

attribute [instance] AuxFullLevelExplicitData.instCommRingON AuxFullLevelExplicitData.instIsDomainON AuxFullLevelExplicitData.instIsDVRON AuxFullLevelExplicitData.instAlgON AuxFullLevelExplicitData.instFinON AuxFullLevelExplicitData.instFiniteT AuxFullLevelExplicitData.instIntegralY AuxFullLevelExplicitData.instClosedI AuxFullLevelExplicitData.instGroupΔ AuxFullLevelExplicitData.instFiniteΔ

/-- Assemble `AuxFullLevelGeom D` directly from `AuxFullLevelExplicitData D`. -/
theorem nonempty_auxFullLevelGeom_of_explicitData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} {D : AlgHMFData p F P} (G : AuxFullLevelExplicitData D) : Nonempty (AuxFullLevelGeom D) := by
  have : ∀ k : ℕ, Mono ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤))) := fun k ↦ mono_globalSectionsSmul_of_isIntegral_invertible (TauCeti.tensorPow G.ω k) G.hp_ne_zero
  obtain ⟨hpb⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso G.O_N G.T G.i_N; obtain ⟨hω⟩ := G.hω_ample
  exact ⟨{
    O_N := G.O_N, M_N := G.T →₀ G.O_N, instFinMN := Module.Finite.finsupp, Y_N := G.Y_N, j_N := projSymImmersionExplicit G.O_N G.T G.i_N,
    ℒ_N := TauCeti.tensorPow G.ω G.m_N, d_N := G.d_N, hd_N := G.hd_N, hℒ_N := ⟨hω ≪≫ hpb.symm⟩, m_N := G.m_N, hm_N := G.hm_N,
    ℒ' := fun k ↦ TauCeti.tensorPow G.ω k, eTwist := fun q r ↦ (nonempty_tensorPow_period_iso G.ω G.m_N q r).some,
    𝒬' := fun k ↦ cokernel ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤))),
    instQcoh𝒬' := fun k ↦ isQuasicoherent_cokernel_globalSectionsSmul (TauCeti.tensorPow G.ω k).obj _, instFT𝒬' := fun k ↦ isFiniteType_cokernel_of_isFiniteType ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul _),
    π_p := fun k ↦ cokernel.π ((TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤))),
    hSE := fun k ↦ ⟨(TauCeti.tensorPow G.ω k).obj.globalSectionsSmul (p : Γ(G.Y_N, ⊤)), cokernel.condition _, shortExact_globalSectionsSmul_cokernel (TauCeti.tensorPow G.ω k).obj _⟩,
    mulFull := fullLevelMul G.ω, hasseFullPow := G.hasseFullPow, qexpFull := G.qexpFull, constFull := G.constFull, qexpFull_mulFull := G.qexpFull_mulFull,
    constFull_mulFull := G.constFull_mulFull, lift_hasseFullPow_mod_p := G.lift_hasseFullPow_mod_p, Δ := G.Δ, act := G.act, act_preserves_one_mod := G.act_preserves_one_mod, descend_invariants := G.descend_invariants }⟩
end AuxFullLevelExplicit

/-! ### 2. Explicit-immersion `Sil24Prop82Geom` assembler -/
section Sil24Explicit

/-- Wrapper equipping `Γ(Z_O, ⊤)` with the `O`-algebra structure induced by `fZ_O : Z_O ⟶ Spec O`. -/
structure BdryRingO {O : Type} [CommRing O] {Z_O : Scheme.{0}} (fZ_O : Z_O ⟶ Spec (.of O)) : Type where val : Γ(Z_O, ⊤)

section BdryBaseChange
variable (O R : Type) [CommRing O] [CommRing R] [Algebra O R] {Z_O : Scheme.{0}} (fZ_O : Z_O ⟶ Spec (.of O))
instance instCommRingBdryRingO : CommRing (BdryRingO fZ_O) := Equiv.commRing ⟨BdryRingO.val, BdryRingO.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
def bdryRingORingEquiv : BdryRingO fZ_O ≃+* Γ(Z_O, ⊤) := ⟨⟨BdryRingO.val, BdryRingO.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
instance instAlgebraOBdryRingO : Algebra O (BdryRingO fZ_O) := ((bdryRingORingEquiv O fZ_O).symm.toRingHom.comp ((Scheme.ΓSpecIso (.of O)).inv ≫ fZ_O.appTop).hom).toAlgebra
abbrev bdryBaseChangeRing : Type := R ⊗[O] BdryRingO fZ_O
abbrev bdryBaseChangeScheme : Scheme.{0} := Spec (.of (bdryBaseChangeRing O R fZ_O))
def bdryBaseChangeToZO [IsFinite fZ_O] : bdryBaseChangeScheme O R fZ_O ⟶ Z_O := letI : IsAffine Z_O := isAffine_of_isAffineHom fZ_O
  Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight (R := O) (A := R) (B := BdryRingO fZ_O)).toRingHom.comp (bdryRingORingEquiv O fZ_O).symm.toRingHom)) ≫ Z_O.isoSpec.inv
def bdryBaseChangeToSpecR : bdryBaseChangeScheme O R fZ_O ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R (bdryBaseChangeRing O R fZ_O)))
theorem isPullback_bdryBaseChange [IsFinite fZ_O] : IsPullback (bdryBaseChangeToZO O R fZ_O) (bdryBaseChangeToSpecR O R fZ_O) fZ_O (Spec.map (CommRingCat.ofHom (algebraMap O R))) := by
  have : IsAffine Z_O := isAffine_of_isAffineHom fZ_O; let eR : Spec (.of (BdryRingO fZ_O)) ≅ Spec Γ(Z_O, ⊤) := (Scheme.Spec.mapIso (bdryRingORingEquiv O fZ_O).toCommRingCatIso.op).symm
  let eZ : Spec (.of (BdryRingO fZ_O)) ≅ Z_O := eR ≪≫ Z_O.isoSpec.symm; let φ : CommRingCat.of O ⟶ Γ(Z_O, ⊤) := (Scheme.ΓSpecIso (.of O)).inv ≫ fZ_O.appTop
  have hf : Z_O.isoSpec.inv ≫ fZ_O = Spec.map φ := by have h1 : fZ_O = Z_O.isoSpec.hom ≫ Spec.map φ := (by rw [Scheme.isoSpec_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]); rw [h1, Iso.inv_hom_id_assoc]
  have heZ : eZ.hom ≫ fZ_O = Spec.map (CommRingCat.ofHom (algebraMap O (BdryRingO fZ_O))) := by change Spec.map (CommRingCat.ofHom (bdryRingORingEquiv O fZ_O).symm.toRingHom) ≫ Z_O.isoSpec.inv ≫ fZ_O = _; rw [hf, ← Spec.map_comp]; rfl
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct O R (BdryRingO fZ_O))).flip.of_iso (Iso.refl _) eZ (Iso.refl _) (Iso.refl _) (by simp [bdryBaseChangeToZO, eZ, eR]) (by simp [bdryBaseChangeToSpecR]) (by simpa using heZ.symm) (by simp)
end BdryBaseChange

/-- Canonical `R →+* Γ(Y, ⊤)` induced by `[Y.Over (Spec (.of R))]`. -/
def overSpecRingHom (R : Type) [CommRing R] (Y : Scheme.{0}) [Y.Over (Spec (.of R))] : R →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appTop).hom

/-- `C_pkSpace p ε 𝔫 R` carrying an `R`-compatible `A`-module action `smulBdry`. -/
structure BdryCuspCarrier {p : ℕ} {F : Type} [Field F] [NumberField F] {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2}
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (smulBdry : A →ₐ[R] Module.End R (C_pkSpace p (ε.1 : ℤ) 𝔫 R)) : Type where val : C_pkSpace p (ε.1 : ℤ) 𝔫 R

section BdryCuspModule
variable {p : ℕ} {F : Type} [Field F] [NumberField F] {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (smulBdry : A →ₐ[R] Module.End R (C_pkSpace p (ε.1 : ℤ) 𝔫 R))
instance : AddCommGroup (BdryCuspCarrier smulBdry) := Equiv.addCommGroup ⟨BdryCuspCarrier.val, BdryCuspCarrier.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance : Module A (BdryCuspCarrier smulBdry) :=
  { smul := fun a x ↦ ⟨smulBdry a x.val⟩, one_smul := fun _ ↦ congrArg BdryCuspCarrier.mk (by simp), mul_smul := fun _ _ _ ↦ congrArg BdryCuspCarrier.mk (by simp [map_mul]; rfl),
    smul_zero := fun _ ↦ congrArg BdryCuspCarrier.mk (map_zero _), smul_add := fun _ _ _ ↦ congrArg BdryCuspCarrier.mk (map_add _ _ _),
    add_smul := fun _ _ _ ↦ congrArg BdryCuspCarrier.mk (by simp [map_add]; rfl), zero_smul := fun _ ↦ congrArg BdryCuspCarrier.mk (by simp) }
instance : Module R (BdryCuspCarrier smulBdry) :=
  { smul := fun r x ↦ ⟨r • x.val⟩, one_smul := fun _ ↦ congrArg BdryCuspCarrier.mk (one_smul _ _), mul_smul := fun _ _ _ ↦ congrArg BdryCuspCarrier.mk (mul_smul _ _ _),
    smul_zero := fun _ ↦ congrArg BdryCuspCarrier.mk (smul_zero _), smul_add := fun _ _ _ ↦ congrArg BdryCuspCarrier.mk (smul_add _ _ _),
    add_smul := fun _ _ _ ↦ congrArg BdryCuspCarrier.mk (add_smul _ _ _), zero_smul := fun _ ↦ congrArg BdryCuspCarrier.mk (zero_smul _ _) }
instance : IsScalarTower R A (BdryCuspCarrier smulBdry) := ⟨fun r a x ↦ congrArg BdryCuspCarrier.mk (by change smulBdry (r • a) x.val = r • smulBdry a x.val; rw [_root_.map_smul]; rfl)⟩
def bdryCuspCarrierEquiv (k : ℕ) : BdryCuspCarrier smulBdry ≃ₗ[R] C_pkSpace p ((2 * k + ε.1 : ℕ) : ℤ) 𝔫 R :=
  let heq : C_pkSpace p (ε.1 : ℤ) 𝔫 R = C_pkSpace p ((2 * k + ε.1 : ℕ) : ℤ) 𝔫 R := by
    ext φ; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ b ↦ ?_
    have hev : Even (ε.1 : ℤ) ↔ Even ((2 * k + ε.1 : ℕ) : ℤ) := by push_cast; exact ⟨fun ⟨t, ht⟩ ↦ ⟨k + t, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t - k, by omega⟩⟩
    simp [borelSign, hev]
  { toFun := fun x ↦ (LinearEquiv.ofEq _ _ heq) x.val, invFun := fun y ↦ ⟨(LinearEquiv.ofEq _ _ heq).symm y⟩, left_inv := fun ⟨x⟩ ↦ congrArg BdryCuspCarrier.mk ((LinearEquiv.ofEq _ _ heq).symm_apply_apply x), right_inv := fun y ↦ (LinearEquiv.ofEq _ _ heq).apply_symm_apply y, map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ _root_.map_smul _ _ _ }
def bdryCuspCarrierAction (hcomm : ∀ a g x, diamondCuspAction p (ε.1 : ℤ) 𝔫 R g (smulBdry a x) = smulBdry a (diamondCuspAction p (ε.1 : ℤ) 𝔫 R g x)) :
    NarrowRayClassGroup 𝔫 →* Module.End A (BdryCuspCarrier smulBdry) :=
  { toFun := fun g ↦ { toFun := fun x ↦ ⟨diamondCuspAction p (ε.1 : ℤ) 𝔫 R g x.val⟩, map_add' := fun _ _ ↦ congrArg BdryCuspCarrier.mk (map_add _ _ _), map_smul' := fun a x ↦ congrArg BdryCuspCarrier.mk (hcomm a g x.val) },
    map_one' := LinearMap.ext fun x ↦ congrArg BdryCuspCarrier.mk (by simp), map_mul' := fun _ _ ↦ LinearMap.ext fun x ↦ congrArg BdryCuspCarrier.mk (by simp [map_mul]) }
def bdryCuspSheaf : (Spec (.of A)).Modules := tilde (R := .of A) (ModuleCat.of A (BdryCuspCarrier smulBdry))
def bdryCuspSheafAction (hcomm : ∀ a g x, diamondCuspAction p (ε.1 : ℤ) 𝔫 R g (smulBdry a x) = smulBdry a (diamondCuspAction p (ε.1 : ℤ) 𝔫 R g x)) : NarrowRayClassGroup 𝔫 →* CategoryTheory.End (bdryCuspSheaf smulBdry) := tildeAction (bdryCuspCarrierAction smulBdry hcomm)
end BdryCuspModule

section BdryImmersionAndEquivs
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {Y_O Y : Scheme.{0}} [Y_O.Over (Spec (.of O))] [Y.Over (Spec (.of R))] {pY : Y ⟶ Y_O}
  (hpY : IsPullback pY (Y ↘ Spec (.of R)) (Y_O ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom (algebraMap O R))))
  {Z_O : Scheme.{0}} (iBdry_O : Z_O ⟶ Y_O) [IsFinite (iBdry_O ≫ (Y_O ↘ Spec (.of O)))]
/-- Base-changed boundary immersion `iBdry : Z ⟶ Y` induced by `iBdry_O : Z_O ⟶ Y_O`. -/
def bdryBaseChangeImmersion : bdryBaseChangeScheme O R (iBdry_O ≫ (Y_O ↘ Spec (.of O))) ⟶ Y :=
  hpY.lift (bdryBaseChangeToZO O R (iBdry_O ≫ (Y_O ↘ Spec (.of O))) ≫ iBdry_O) (bdryBaseChangeToSpecR O R (iBdry_O ≫ (Y_O ↘ Spec (.of O)))) (by rw [Category.assoc]; exact (isPullback_bdryBaseChange O R _).w)
theorem isClosedImmersion_bdryBaseChangeImmersion [IsClosedImmersion iBdry_O] : IsClosedImmersion (bdryBaseChangeImmersion hpY iBdry_O) :=
  MorphismProperty.of_isPullback (IsPullback.of_bot' (isPullback_bdryBaseChange O R (iBdry_O ≫ (Y_O ↘ Spec (.of O)))) hpY) inferInstance
theorem nonempty_pullback_bdryBaseChangeImmersion_trivial [IsLocalRing O] (ℒ_O : InvertibleSheaf Y_O) (ℒ : InvertibleSheaf Y) (hℒ_bc : Nonempty (ℒ ≅ (InvertibleSheaf.pullback pY).obj ℒ_O)) :
    Nonempty ((InvertibleSheaf.pullback (bdryBaseChangeImmersion hpY iBdry_O)).obj ℒ ≅ InvertibleSheaf.trivial (bdryBaseChangeScheme O R (iBdry_O ≫ (Y_O ↘ Spec (.of O))))) := by
  let iBdry := bdryBaseChangeImmersion hpY iBdry_O; let gZ := bdryBaseChangeToZO O R (iBdry_O ≫ (Y_O ↘ Spec (.of O)))
  obtain ⟨e_bc⟩ := hℒ_bc; obtain ⟨e_triv⟩ := nonempty_pullback_invertibleSheaf_iso_trivial_of_baseChange (iBdry_O ≫ (Y_O ↘ Spec (.of O))) ((InvertibleSheaf.pullback iBdry_O).obj ℒ_O) gZ
  exact ⟨(InvertibleSheaf.pullback iBdry).mapIso e_bc ≪≫ (InvertibleSheaf.pullbackComp iBdry pY).app ℒ_O ≪≫ eqToIso (by rw [show iBdry ≫ pY = gZ ≫ iBdry_O from hpY.lift_fst _ _ _]) ≪≫ ((InvertibleSheaf.pullbackComp gZ iBdry_O).symm.app ℒ_O) ≪≫ e_triv⟩
variable {p : ℕ} {F : Type} [Field F] [NumberField F] {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2}
  (smulBdry : bdryBaseChangeRing O R (iBdry_O ≫ (Y_O ↘ Spec (.of O))) →ₐ[R] Module.End R (C_pkSpace p (ε.1 : ℤ) 𝔫 R))
  (hcomm : ∀ a g x, diamondCuspAction p (ε.1 : ℤ) 𝔫 R g (smulBdry a x) = smulBdry a (diamondCuspAction p (ε.1 : ℤ) 𝔫 R g x))
def bdryTwistEquiv [IsLocalRing O] [IsClosedImmersion iBdry_O] (ℒ_O : InvertibleSheaf Y_O) (ℒ : InvertibleSheaf Y) (hℒ_bc : Nonempty (ℒ ≅ (InvertibleSheaf.pullback pY).obj ℒ_O)) (q : ℕ) :
    let iBdry := bdryBaseChangeImmersion hpY iBdry_O; let M := bdryCuspSheaf smulBdry; let ρM := bdryCuspSheafAction smulBdry hcomm
    { e : Γ((pushforward iBdry).obj M, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward iBdry).obj M, ⊤) // IsEquivariant (sectionsAction ⊤ (pushforwardAction iBdry ρM)) (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry ρM))) e.toLinearMap } := by
  let iBdry := bdryBaseChangeImmersion hpY iBdry_O; have : IsClosedImmersion iBdry := isClosedImmersion_bdryBaseChangeImmersion hpY iBdry_O
  have htriv := nonempty_pullback_bdryBaseChangeImmersion_trivial hpY iBdry_O ℒ_O ℒ hℒ_bc; let M := bdryCuspSheaf smulBdry; let ρM := bdryCuspSheafAction smulBdry hcomm
  letI : Module Γ(Y, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) iBdry.appTop.hom
  have hex := exists_equivariant_eB_of_trivBdry iBdry ℒ htriv M ρM (sectionsAction ⊤ (pushforwardAction iBdry ρM)) (pushforwardSectionsEquiv iBdry M).toAddEquiv (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q; exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
def bdryCuspEquiv (k : ℕ) :
    let iBdry := bdryBaseChangeImmersion hpY iBdry_O; let B := Γ((pushforward iBdry).obj (bdryCuspSheaf smulBdry), ⊤)
    { eB_cusp : B ≃ C_pkSpace p ((2 * k + ε.1 : ℕ) : ℤ) 𝔫 R // (∀ (r : R) (b : B), eB_cusp (overSpecRingHom R Y r • b) = r • eB_cusp b) ∧ (∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (b : B), (eB_cusp (sectionsAction ⊤ (pushforwardAction iBdry (bdryCuspSheafAction smulBdry hcomm)) (rayClassMk (narrowRayModulus 𝔫) 𝔞) b)).1 = diamondCusp 𝔫 𝔞 R (eB_cusp b).1) } := by
  let iBdry := bdryBaseChangeImmersion hpY iBdry_O
  refine cuspBoundaryModule_equiv_C_pkSpace (bdryCuspCarrierAction smulBdry hcomm) (bdryCuspCarrierEquiv smulBdry k) (fun 𝔞 m ↦ diamondCuspAction_rayClassMk 𝔞 m.val) iBdry (overSpecRingHom R Y) fun r ↦ ?_
  have hcomp : iBdry ≫ (Y ↘ Spec (.of R)) = bdryBaseChangeToSpecR O R _ := hpY.lift_snd _ _ _
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appTop ≫ iBdry.appTop) r = _; rw [← Scheme.Hom.comp_appTop, hcomp, bdryBaseChangeToSpecR, ← Scheme.ΓSpecIso_inv_naturality]; rfl
end BdryImmersionAndEquivs

/-- Explicit-immersion minimal input bundle for `Sil24Prop82Geom`. -/
structure Sil24ExplicitData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P) (𝔫 : (Ideal (𝓞 F))⁰) (ε : Fin 2)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R] [IsScalarTower ℤ_[p] O R] : Type 1 where
  T : Type
  [instFiniteT : Finite T]
  Y_O : Scheme.{0}
  [instOverO : Y_O.Over (Spec (.of O))]
  Y : Scheme.{0}
  [instOverR : Y.Over (Spec (.of R))]
  pY : Y ⟶ Y_O
  hpY : IsPullback pY (Y ↘ Spec (.of R)) (Y_O ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom (algebraMap O R)))
  i : Y ⟶ New.ProjSpace T ⨯ Spec (.of R)
  [instClosedI : IsClosedImmersion i]
  hi_spec : i ≫ Limits.prod.snd = Y ↘ Spec (.of R)
  ℒ_O : InvertibleSheaf Y_O
  ℒ : InvertibleSheaf Y
  hℒ_bc : Nonempty (ℒ ≅ (InvertibleSheaf.pullback pY).obj ℒ_O)
  d : ℕ
  hd : 0 < d
  hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅ ((InvertibleSheaf.pullback (i ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T)).obj)
  m : ℕ
  hm : 0 < m
  ℰ : Fin m → Y.Modules
  [instQcohℰ : ∀ r, (ℰ r).IsQuasicoherent]
  [instFTℰ : ∀ r, (ℰ r).IsFiniteType]
  ρℰ : ∀ r, NarrowRayClassGroup 𝔫 →* CategoryTheory.End (ℰ r)
  Z_O : Scheme.{0}
  iBdry_O : Z_O ⟶ Y_O
  [instClosedZO : IsClosedImmersion iBdry_O]
  [instFinZO : IsFinite (iBdry_O ≫ (Y_O ↘ Spec (.of O)))]
  smulBdry : bdryBaseChangeRing O R (iBdry_O ≫ (Y_O ↘ Spec (.of O))) →ₐ[R] Module.End R (C_pkSpace p (ε.1 : ℤ) 𝔫 R)
  hsmulBdry_diamond : ∀ a g x, diamondCuspAction p (ε.1 : ℤ) 𝔫 R g (smulBdry a x) = smulBdry a (diamondCuspAction p (ε.1 : ℤ) 𝔫 R g x)
  φ : ∀ r, ℰ r ⟶ (pushforward (bdryBaseChangeImmersion hpY iBdry_O)).obj (bdryCuspSheaf smulBdry)
  hφ : ∀ r, SheafEquivariant (ρℰ r) (pushforwardAction (bdryBaseChangeImmersion hpY iBdry_O) (bdryCuspSheafAction smulBdry hsmulBdry_diamond)) (φ r)
  hsplit_cusp : ∀ (r : Fin m) (y : Y), y ∈ Set.range (bdryBaseChangeImmersion hpY iBdry_O).base → ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (((pushforward (bdryBaseChangeImmersion hpY iBdry_O)).obj (bdryCuspSheaf smulBdry)).presheaf.stalk y) →+ AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((ℰ r).presheaf.stalk y), (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) = globalToCompletedStalk Y y a • s x) ∧ (∀ g x, s (adicCompletionAction _ (stalkAction y (pushforwardAction (bdryBaseChangeImmersion hpY iBdry_O) (bdryCuspSheafAction smulBdry hsmulBdry_diamond))) g x) = adicCompletionAction _ (stalkAction y (ρℰ r)) g (s x)) ∧ ∀ x, AdicCompletion.map _ ((φ r).stalkₗ y) (s x) = x
  ιA : ∀ (q : ℕ) (r : Fin m), Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ r, ⊤) → D.AlgHMF (2 * (m * q + r.1) + ε.1) 𝔫 R
  ιA_smul : ∀ q r (c : R) a, ιA q r (overSpecRingHom R Y c • a) = D.mapAlg (Algebra.lmul ℤ_[p] R c) (ιA q r a)
  ιA_diamond : ∀ q r (g : NarrowRayClassGroup 𝔫) a, ιA q r (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r)) g a) = D.diamondAlg (2 * (m * q + r.1) + ε.1) 𝔫 R g (ιA q r a)
  hcompat : ∀ (q : ℕ) (r : Fin m), ∃ α : C_pkSpace p ((2 * (m * q + r.1) + ε.1 : ℕ) : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p ((2 * (m * q + r.1) + ε.1 : ℕ) : ℤ) 𝔫 R, (∀ 𝔞 x, (α (diamondCuspAction p _ 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞) x)).1 = diamondCusp 𝔫 𝔞 R (α x).1) ∧ ∀ a, D.constAlg (2 * (m * q + r.1) + ε.1) 𝔫 O ζ hζ R (ιA q r a) = (α ((bdryCuspEquiv hpY iBdry_O smulBdry hsmulBdry_diamond (m * q + r.1)).1 ((bdryTwistEquiv hpY iBdry_O smulBdry hsmulBdry_diamond ℒ_O ℒ hℒ_bc q).1.symm (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom a)))).1

attribute [instance] Sil24ExplicitData.instFiniteT Sil24ExplicitData.instOverO Sil24ExplicitData.instOverR Sil24ExplicitData.instClosedI Sil24ExplicitData.instQcohℰ Sil24ExplicitData.instFTℰ Sil24ExplicitData.instClosedZO Sil24ExplicitData.instFinZO

private def sectionsModEquiv {Y : Scheme.{0}} {G : Type*} [Monoid G] (ℒ : InvertibleSheaf Y) {m : ℕ} (ℰ : Fin m → Y.Modules) (ρℰ : ∀ r, G →* CategoryTheory.End (ℰ r)) {q₁ q₂ : ℕ} (hq : q₁ = q₂) {r₁ r₂ : Fin m} (hr : r₁ = r₂) :
    { e : Γ((TauCeti.tensorPow ℒ q₁).obj ⊗ ℰ r₁, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q₂).obj ⊗ ℰ r₂, ⊤) // IsEquivariant (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r₁))) (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r₂))) e.toLinearMap } := by subst hq; subst hr; exact ⟨LinearEquiv.refl _ _, fun _ ↦ rfl⟩
private lemma sectionsModEquiv_comp_res {Y : Scheme.{0}} {G : Type*} [Monoid G] (ℒ : InvertibleSheaf Y) {m : ℕ} (ℰ : Fin m → Y.Modules) (𝒬 : Y.Modules) (ρℰ : ∀ r, G →* CategoryTheory.End (ℰ r)) (φ : ∀ r, ℰ r ⟶ 𝒬) (eTw : ∀ q, Γ(𝒬, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ 𝒬, ⊤)) {q₁ q₂ : ℕ} (hq : q₁ = q₂) {r₁ r₂ : Fin m} (hr : r₁ = r₂) :
    (eTw q₂).toLinearMap ∘ₗ ((eTw q₁).symm.toLinearMap ∘ₗ ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q₁).obj).map (φ r₁))).hom) = ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q₂).obj).map (φ r₂))).hom ∘ₗ (sectionsModEquiv ℒ ℰ ρℰ hq hr).1.toLinearMap := by subst hq; subst hr; ext x; exact (eTw q₁).apply_symm_apply _
private lemma transport_eq_props {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P) {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] [Algebra O R] [IsScalarTower ℤ_[p] O R] {A B : Type} (sA : R → A → A) (dA : NarrowRayClassGroup 𝔫 → A → A) (sB : R → B → B) (dB : NarrowRayClassGroup 𝔫 → B → B) (res : A → B)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (ι : A → D.AlgHMF (2 * k₁ + ε.1) 𝔫 R) (eCu : ∀ k, B ≃ C_pkSpace p ((2 * k + ε.1 : ℕ) : ℤ) 𝔫 R) (α : C_pkSpace p ((2 * k₁ + ε.1 : ℕ) : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p ((2 * k₁ + ε.1 : ℕ) : ℤ) 𝔫 R)
    (h1 : ∀ c a, ι (sA c a) = D.mapAlg (Algebra.lmul ℤ_[p] R c) (ι a)) (h2 : ∀ g a, ι (dA g a) = D.diamondAlg (2 * k₁ + ε.1) 𝔫 R g (ι a)) (h3 : ∀ c b, eCu k₁ (sB c b) = c • eCu k₁ b)
    (h4 : ∀ 𝔞 b, (eCu k₁ (dB (rayClassMk (narrowRayModulus 𝔫) 𝔞) b)).1 = diamondCusp 𝔫 𝔞 R (eCu k₁ b).1) (h5 : ∀ 𝔞 x, (α (diamondCuspAction p _ 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞) x)).1 = diamondCusp 𝔫 𝔞 R (α x).1)
    (h6 : ∀ a, D.constAlg (2 * k₁ + ε.1) 𝔫 O ζ hζ R (ι a) = (α (eCu k₁ (res a))).1) :
    let ι' : A → D.AlgHMF (2 * k₂ + ε.1) 𝔫 R := fun a ↦ hk ▸ ι a
    let eB' : B ≃ C_pkSpace p ((2 * k₂ + ε.1 : ℕ) : ℤ) 𝔫 R := (eCu k₂).trans ((hk ▸ α : C_pkSpace p ((2 * k₂ + ε.1 : ℕ) : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p ((2 * k₂ + ε.1 : ℕ) : ℤ) 𝔫 R).toEquiv)
    (∀ c a, ι' (sA c a) = D.mapAlg (Algebra.lmul ℤ_[p] R c) (ι' a)) ∧ (∀ g a, ι' (dA g a) = D.diamondAlg (2 * k₂ + ε.1) 𝔫 R g (ι' a)) ∧
    (∀ c b, eB' (sB c b) = c • eB' b) ∧ (∀ 𝔞 b, (eB' (dB (rayClassMk (narrowRayModulus 𝔫) 𝔞) b)).1 = diamondCusp 𝔫 𝔞 R (eB' b).1) ∧ (∀ a, D.constAlg (2 * k₂ + ε.1) 𝔫 O ζ hζ R (ι' a) = (eB' (res a)).1) := by
  subst hk; refine ⟨h1, h2, fun c b ↦ by change α (eCu k₁ (sB c b)) = c • α (eCu k₁ b); rw [h3 c b, _root_.map_smul], fun 𝔞 b ↦ ?_, h6⟩
  have hdia : eCu k₁ (dB (rayClassMk (narrowRayModulus 𝔫) 𝔞) b) = diamondCuspAction p _ 𝔫 R (rayClassMk (narrowRayModulus 𝔫) 𝔞) (eCu k₁ b) := Subtype.ext ((h4 𝔞 b).trans (diamondCuspAction_rayClassMk 𝔞 _).symm)
  change (α _).1 = _; rw [hdia]; exact h5 𝔞 (eCu k₁ b)

/-- Assemble `Sil24Prop82Geom` directly from `Sil24ExplicitData`. -/
theorem nonempty_sil24Prop82Geom_of_explicitData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F} {D : AlgHMFData p F P} {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R] [IsScalarTower ℤ_[p] O R] (G : Sil24ExplicitData D 𝔫 ε O ζ hζ R) : Nonempty (Sil24Prop82Geom D 𝔫 ε O ζ hζ R) := by
  let iBdry := bdryBaseChangeImmersion G.hpY G.iBdry_O; have : IsClosedImmersion iBdry := isClosedImmersion_bdryBaseChangeImmersion G.hpY G.iBdry_O
  have : G.Y.IsProjectiveOver R := isProjectiveOver_of_closed_in_projSpace_prod R G.T G.i G.hi_spec; have : IsLocallyNoetherian G.Y := isLocallyNoetherian_of_isProjectiveOver R
  have : Module.Finite R (G.T →₀ R) := Module.Finite.finsupp; let MBdry := bdryCuspSheaf G.smulBdry; let ρMBdry := bdryCuspSheafAction G.smulBdry G.hsmulBdry_diamond
  have : Module.Finite R (C_pkSpace p ((2 * 0 + ε.1 : ℕ) : ℤ) 𝔫 R) := moduleFinite_C_pkSpace P p _ 𝔫 R; have : Module.Finite R (BdryCuspCarrier G.smulBdry) := Module.Finite.equiv (bdryCuspCarrierEquiv G.smulBdry 0).symm
  have : Module.Finite (bdryBaseChangeRing O R (G.iBdry_O ≫ (G.Y_O ↘ Spec (.of O)))) (BdryCuspCarrier G.smulBdry) := Module.Finite.of_restrictScalars_finite R _ _
  have : MBdry.IsQuasicoherent := show (tilde _).IsQuasicoherent from inferInstance; have : MBdry.IsFiniteType := show (tilde _).IsFiniteType from ModuleCat.isFiniteType_tilde _
  have : ((pushforward iBdry).obj MBdry).IsQuasicoherent := (isQuasicoherent_and_isFiniteType_closedPushforward iBdry MBdry).1
  have : ((pushforward iBdry).obj MBdry).IsFiniteType := (isQuasicoherent_and_isFiniteType_closedPushforward iBdry MBdry).2
  let eTw (q : ℕ) := bdryTwistEquiv G.hpY G.iBdry_O G.smulBdry G.hsmulBdry_diamond G.ℒ_O G.ℒ G.hℒ_bc q; let eCu (k : ℕ) := bdryCuspEquiv G.hpY G.iBdry_O G.smulBdry G.hsmulBdry_diamond k
  let rOf (k : ℕ) : Fin G.m := ⟨k % G.m, Nat.mod_lt k G.hm⟩; let hdiv (k : ℕ) : G.m * (k / G.m) + (rOf k).1 = k := Nat.div_add_mod k G.m
  let resK (k : ℕ) : Γ((TauCeti.tensorPow G.ℒ (k / G.m)).obj ⊗ G.ℰ (rOf k), ⊤) →ₗ[Γ(G.Y, ⊤)] Γ((pushforward iBdry).obj MBdry, ⊤) :=
    (eTw (k / G.m)).1.symm.toLinearMap ∘ₗ ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow G.ℒ (k / G.m)).obj).map (G.φ (rOf k)))).hom
  have heTw_symm (q : ℕ) : IsEquivariant (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry ρMBdry))) (sectionsAction ⊤ (pushforwardAction iBdry ρMBdry)) (eTw q).1.symm.toLinearMap := fun g ↦ by
    ext x; apply (eTw q).1.injective; have h := LinearMap.congr_fun ((eTw q).2 g) ((eTw q).1.symm x); exact ((eTw q).1.apply_symm_apply _).trans (by simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, (eTw q).1.apply_symm_apply] using h.symm)
  have htr (k : ℕ) := transport_eq_props D (hζ := hζ) (fun c a ↦ overSpecRingHom R G.Y c • a) (fun g a ↦ sectionsAction ⊤ (tensorLeftAction _ (G.ρℰ (rOf k))) g a)
    (fun c b ↦ overSpecRingHom R G.Y c • b) (fun g b ↦ sectionsAction ⊤ (pushforwardAction iBdry ρMBdry) g b) (resK k) (hdiv k) (G.ιA (k / G.m) (rOf k)) (fun n ↦ (eCu n).1)
    (Classical.choose (G.hcompat (k / G.m) (rOf k))) (G.ιA_smul (k / G.m) (rOf k)) (G.ιA_diamond (k / G.m) (rOf k)) (eCu _).2.1 (eCu _).2.2 (Classical.choose_spec (G.hcompat (k / G.m) (rOf k))).1 (Classical.choose_spec (G.hcompat (k / G.m) (rOf k))).2
  obtain ⟨hpb⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso R G.T G.i; obtain ⟨hℒi⟩ := G.hℒ
  refine ⟨{
    M := G.T →₀ R, Y := G.Y, j := projSymImmersionExplicit R G.T G.i, eR := overSpecRingHom R G.Y, ℒ := G.ℒ, d := G.d, hd := G.hd, hℒ := ⟨hℒi ≪≫ hpb.symm⟩, m := G.m, hm := G.hm,
    A := fun k ↦ Γ((TauCeti.tensorPow G.ℒ (k / G.m)).obj ⊗ G.ℰ (rOf k), ⊤), B := fun _ ↦ Γ((pushforward iBdry).obj MBdry, ⊤),
    ρA := fun k ↦ sectionsAction ⊤ (tensorLeftAction _ (G.ρℰ (rOf k))), ρB := fun _ ↦ sectionsAction ⊤ (pushforwardAction iBdry ρMBdry), res := resK,
    hres := fun k g ↦ by have h1 := sections_isEquivariant ⊤ (tensorLeft_sheafEquivariant (TauCeti.tensorPow G.ℒ (k / G.m)).obj (G.hφ (rOf k))) g; ext x; exact (congrArg (eTw (k / G.m)).1.symm (LinearMap.congr_fun h1 x)).trans (LinearMap.congr_fun (heTw_symm (k / G.m) g) _),
    ℰ := G.ℰ, 𝒬 := fun _ ↦ (pushforward iBdry).obj MBdry, ρℰ := G.ρℰ, ρ𝒬 := fun _ ↦ pushforwardAction iBdry ρMBdry, φ := G.φ, hφ := G.hφ,
    hsplit := fun r y ↦ by
      by_cases hy : y ∈ Set.range iBdry.base; · exact G.hsplit_cusp r y hy
      · obtain ⟨s, hs, hfs⟩ := exists_equivariant_split_adicCompletion_off_closed iBdry (G.ρℰ r) (pushforwardAction iBdry ρMBdry) (G.φ r) hy
        exact ⟨s.toAddMonoidHom, fun a x ↦ s.map_smul _ x, fun g x ↦ LinearMap.congr_fun (hs g) x, fun x ↦ LinearMap.congr_fun hfs x⟩,
    eA := fun q r ↦ (sectionsModEquiv G.ℒ G.ℰ G.ρℰ (by rw [Nat.mul_add_div G.hm, Nat.div_eq_of_lt r.2, add_zero]) (Fin.ext (by dsimp only [rOf]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]))).1, eB := fun q _ ↦ (eTw q).1, heB := fun q _ ↦ (eTw q).2,
    heA := fun q r ↦ (sectionsModEquiv G.ℒ G.ℰ G.ρℰ (by rw [Nat.mul_add_div G.hm, Nat.div_eq_of_lt r.2, add_zero]) (Fin.ext (by dsimp only [rOf]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]))).2,
    hcomm := fun q r ↦ sectionsModEquiv_comp_res G.ℒ G.ℰ ((pushforward iBdry).obj MBdry) G.ρℰ G.φ (fun n ↦ (eTw n).1) (by rw [Nat.mul_add_div G.hm, Nat.div_eq_of_lt r.2, add_zero]) (Fin.ext (by dsimp only [rOf]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])),
    ιA := fun k a ↦ hdiv k ▸ G.ιA (k / G.m) (rOf k) a, ιA_smul := fun k ↦ (htr k).1, ιA_diamond := fun k ↦ (htr k).2.1,
    eB_cusp := fun k ↦ (eCu k).1.trans ((hdiv k ▸ Classical.choose (G.hcompat (k / G.m) (rOf k)) : C_pkSpace p ((2 * k + ε.1 : ℕ) : ℤ) 𝔫 R ≃ₗ[R] C_pkSpace p ((2 * k + ε.1 : ℕ) : ℤ) 𝔫 R).toEquiv), eB_smul := fun k ↦ (htr k).2.2.1, eB_diamond := fun k ↦ (htr k).2.2.2.1, hcompat := fun k ↦ (htr k).2.2.2.2 }⟩
end Sil24Explicit

/-! ### 3. Master `GeometricHMFEngineProp` dichotomy & Clause 2 assembly -/
section MasterAssembly

private lemma diamond_eq_of_rayClassMk_eq_mod {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)} (heq : rayClassMk (narrowRayModulus 𝔫) 𝔞₁ = rayClassMk (narrowRayModulus 𝔫) 𝔞₂) : diamond 𝔫 𝔞₁ f = diamond 𝔫 𝔞₂ f := by
  obtain ⟨γ, hγ, hγ_id⟩ := mem_ray_iff.mp ((rayClassMk_eq_one_iff (I := 𝔞₁ * 𝔞₂⁻¹)).mp (by rw [map_mul, map_inv, heq, mul_inv_cancel]))
  let x := primeToIdele 𝔫 𝔞₁; let y := primeToIdele 𝔫 𝔞₂; let γ_𝔸 := unitEmbedding (𝓞 F) F γ; let u := (y * γ_𝔸)⁻¹ * x
  have hu : u ∈ integralUnits (𝓞 F) F := by rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, toFractionalIdeal_unitEmbedding, hγ_id]; simp
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫); rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v; rw [FiniteAdeleRing.mul_apply, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hγ_inv := mem_congruenceSubgroup.mp ((congruenceSubgroup (narrowRayModulus 𝔫)).inv_mem (mem_congruenceSubgroup.mpr hγ))
      have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by simp only [u, x, y, γ_𝔸, mul_inv_rev, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, primeToIdele_apply_eq_one 𝔫 𝔞₁ hv, primeToIdele_apply_eq_one 𝔫 𝔞₂ hv, inv_one, mul_one]; rw [← coe_units_inv_apply, ← map_inv, unitEmbedding_apply]; rfl
      have hval := hγ_inv.valuation_sub_one_le (by simpa using hv); simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      have hsub : Valued.v (((⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v) ≤ WithZero.exp (-(FractionalIdeal.count F v 𝔫.1 : ℤ)) := by
        change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _; rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]; change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _; rwa [v.valuedAdicCompletion_eq_valuation', FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2)]
      have hord := count_coe_toFractionalIdeal t v; rw [ht, FractionalIdeal.coe_mk0, adicOrd_def] at hord
      rw [valued_coe_units_inv_apply, ← WithZero.exp_log ((Valued.v).zero_iff.not.mpr (coe_units_apply_ne_zero t v)), ← neg_neg (Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v)).log, ← hord, WithZero.exp_neg, inv_inv]; exact (mul_le_mul_of_nonneg_left hsub zero_le).trans (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
    · have hord : adicOrd t v = 0 := by rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one, one_mul]; exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (mem_integralAdeles.mp (Subtype.prop _) v)
  let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ; have hγ_pos : γ_mat ∈ GL2Plus F := by rw [mem_GL2Plus_iff]; simp [γ_mat, sq]
  have hdiag : diagEmb γ_mat = scalarGL γ_𝔸 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, γ_𝔸, unitEmbedding_apply]
  have hsm : ∀ z : HilbertHalfSpace F, γ_mat • z = z := fun z ↦ by ext w; rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (by simp [toGLReal, γ_mat, sq])]; simp [toGLReal, γ_mat, UpperHalfPlane.num, UpperHalfPlane.denom]
  have hnp : 0 < Algebra.norm ℚ (γ : F) := NumberField.norm_pos_of_isTotallyPositive γ.ne_zero (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ hγ.pos (show ⟨w, hw⟩ ∈ (narrowRayModulus 𝔫).infinitePart from mem_narrowModulus_infinitePart _))
  have hcomm_sc : ∀ z₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], scalarGL γ_𝔸 * z₂ = z₂ * scalarGL γ_𝔸 := fun z₂ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  change rightTranslate (scalarGL x) f = rightTranslate (scalarGL y) f; rw [show x = y * γ_𝔸 * u by simp [u, mul_assoc], map_mul, map_mul]; ext z g
  have h1 := mem_invariantSubmodule_iff.mp hf.1.1.2 _ (scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem) z (g * (scalarGL y * scalarGL γ_𝔸))
  have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ_mat hγ_pos (g * scalarGL y)) z
  simp only [slash, γ_mat, automorphyFactor_scalar, hnp, ↓reduceIte, one_mul, hsm, hdiag, hcomm_sc] at haut
  change f z (g * (scalarGL y * scalarGL γ_𝔸 * scalarGL u)) = f z (g * scalarGL y); rw [← mul_assoc g _ (scalarGL u), h1]; rwa [← mul_assoc]

/-- Automatic Clause 2 (`diamondIntegralCuspStable`) from Clause 3 (`AlgHMFData` at all primes `p`)
plus `ℚ`-rationality of `diamond 𝔫 𝔟 f`, via Fourier eigen-decomposition over `CyclotomicField |G| ℚ`. -/
theorem diamondIntegralCuspStable_of_all_algHMF_and_rat {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫))
    (hAlg : ∀ (p : ℕ) [Fact p.Prime], Nonempty (AlgHMFData p F P)) (hc : ∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f)
    (hrat : ∀ 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫), ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔟 f)) :
    ∃ c' : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f) := by
  classical
  let _ : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _; let m : ℕ := Nat.card (NarrowRayClassGroup 𝔫); have hm : 0 < m := Nat.card_pos
  have : NeZero m := ⟨hm.ne'⟩; have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩; have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension m ℚ
  let ιL_a : CyclotomicField m ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift; let ιL := ιL_a.toRingHom
  obtain ⟨ζL, hζL⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField m ℚ) (Set.mem_singleton m) hm.ne'; have hζC : IsPrimitiveRoot (ιL ζL) m := hζL.map_of_injective ιL.injective
  have : Finite (NarrowRayClassGroup 𝔫 →* ℂˣ) := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity _ ℂ).some.toEquiv.finite_iff.mpr inferInstance; let _ : Fintype (NarrowRayClassGroup 𝔫 →* ℂˣ) := Fintype.ofFinite _
  have hlift (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (g : NarrowRayClassGroup 𝔫) : ∃ u : (CyclotomicField m ℚ)ˣ, ιL (u : CyclotomicField m ℚ) = (χ g : ℂ) := by
    obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one (show (χ g : ℂ) ^ m = 1 by rw [← Units.val_pow_eq_pow_val, ← map_pow]; dsimp only [m]; rw [← Fintype.card_eq_nat_card, pow_card_eq_one, map_one, Units.val_one])
    exact ⟨Units.mk0 (ζL ^ a) (pow_ne_zero a (hζL.ne_zero hm.ne')), by simpa [map_pow] using ha⟩
  let ψ : (NarrowRayClassGroup 𝔫 →* ℂˣ) → NarrowRayClassGroup 𝔫 →* (CyclotomicField m ℚ)ˣ := fun χ ↦
    { toFun := fun g ↦ Classical.choose (hlift χ g), map_one' := Units.ext <| ιL.injective <| by rw [Classical.choose_spec (hlift χ 1), map_one, Units.val_one, Units.val_one, map_one],
      map_mul' := fun g₁ g₂ ↦ Units.ext <| ιL.injective <| by rw [Classical.choose_spec (hlift χ (g₁ * g₂)), map_mul, Units.val_mul, Units.val_mul, map_mul, Classical.choose_spec (hlift χ g₁), Classical.choose_spec (hlift χ g₂)] }
  have hψC (χ) : (Units.map ιL.toMonoidHom).comp (ψ χ) = χ := MonoidHom.ext fun g ↦ Units.ext (Classical.choose_spec (hlift χ g))
  choose rep hrep using rayClassMk_surjective (narrowRayModulus 𝔫); choose qrep hqrep using fun c ↦ hrat (rep c)
  let fᵢ : (NarrowRayClassGroup 𝔫 →* ℂˣ) → AdelicFn F := fun χ ↦ ((m : ℂ)⁻¹) • ∑ c : NarrowRayClassGroup 𝔫, ((χ c)⁻¹ : ℂ) • diamond 𝔫 (rep c) f
  let qᵢ : (NarrowRayClassGroup 𝔫 →* ℂˣ) → QExpansion F (CyclotomicField m ℚ) := fun χ ↦ ((m : CyclotomicField m ℚ)⁻¹) • ∑ c : NarrowRayClassGroup 𝔫, ((ψ χ c)⁻¹ : CyclotomicField m ℚ) • QExpansion.map (algebraMap ℚ (CyclotomicField m ℚ)) (qrep c)
  have hf_mod := CuspForms_le_ModularForms k (K1 𝔫) hf; have hdia_mem (c) := CuspForms_le_ModularForms k (K1 𝔫) (diamond_mem_CuspForms (rep c) hf)
  have hdia_mul (𝔟₁ 𝔟₂ : idealsPrimeTo (narrowRayModulus 𝔫)) : diamond 𝔫 (𝔟₁ * 𝔟₂) f = diamond 𝔫 𝔟₁ (diamond 𝔫 𝔟₂ f) := by
    rw [← diamond_eq_rightTranslate_scalarGL (𝔟₁ * 𝔟₂) (x := primeToIdele 𝔫 𝔟₁ * primeToIdele 𝔫 𝔟₂) (by simp [map_mul, toFractionalIdeal_primeToIdele]) (fun v hv ↦ by simp [primeToIdele_apply_eq_one 𝔫 _ hv]) hf_mod]; ext z g; simp [diamond, rightTranslate, map_mul, mul_assoc]
  have hfᵢ (χ) : fᵢ χ ∈ ModularFormsChar k 𝔫 ((Units.map ιL.toMonoidHom).comp (ψ χ)) := by
    rw [hψC χ]; refine ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (hdia_mem c)), (Submodule.mem_iInf _).2 fun 𝔟 ↦ ?_⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, _root_.map_smul, map_sum, smul_comm ((χ (rayClassMk (narrowRayModulus 𝔫) 𝔟) : ℂ))]; congr 1; rw [Finset.smul_sum]; let c₀ := rayClassMk (narrowRayModulus 𝔫) 𝔟
    have hterm (c) : diamond 𝔫 𝔟 (((χ c)⁻¹ : ℂ) • diamond 𝔫 (rep c) f) = ((χ c)⁻¹ : ℂ) • diamond 𝔫 (rep (c₀ * c)) f := by rw [_root_.map_smul, ← hdia_mul]; exact congrArg (((χ c)⁻¹ : ℂ) • ·) (diamond_eq_of_rayClassMk_eq_mod hf_mod (by rw [map_mul, hrep, hrep]))
    simp_rw [hterm]; refine Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun c ↦ ?_; dsimp only [Equiv.coe_mulLeft, c₀]; rw [smul_smul, map_mul, Units.val_mul, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero _)]
  have hqᵢ (χ) : qExp P k (fᵢ χ) = QExpansion.map ιL (qᵢ χ) := by
    have hhol (c) := ModularForms_le_holomorphic k (K1 𝔫) (hdia_mem c)
    have hlin := congrArg (qExpLinear P k) (Subtype.ext (by simp [fᵢ]) : (⟨fᵢ χ, ModularForms_le_holomorphic k (K1 𝔫) (ModularFormsChar_le k 𝔫 _ (hfᵢ χ))⟩ : holomorphicSubmodule) = ((m : ℂ)⁻¹) • ∑ c : NarrowRayClassGroup 𝔫, ((χ c)⁻¹ : ℂ) • ⟨diamond 𝔫 (rep c) f, hhol c⟩)
    rw [_root_.map_smul, map_sum] at hlin; simp only [_root_.map_smul] at hlin; have hcomp : ιL.comp (algebraMap ℚ (CyclotomicField m ℚ)) = algebraMap ℚ ℂ := RingHom.ext fun q ↦ ιL_a.commutes q
    refine hlin.trans ?_; rw [show qᵢ χ = _ from rfl, ← QExpansion.mapSemilinear_apply ιL, map_smulₛₗ, map_sum, map_inv₀, map_natCast]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smulₛₗ, QExpansion.mapSemilinear_apply, ← QExpansion.map_comp, hcomp, hqrep c, map_inv₀, show ιL (ψ χ c : CyclotomicField m ℚ) = (χ c : ℂ) from Classical.choose_spec (hlift χ c)]; rfl
  have hsum : f = ∑ χ : NarrowRayClassGroup 𝔫 →* ℂˣ, fᵢ χ := by
    have horth (c : NarrowRayClassGroup 𝔫) : ∑ χ : NarrowRayClassGroup 𝔫 →* ℂˣ, ((χ c)⁻¹ : ℂ) = if c = 1 then (m : ℂ) else 0 := by
      by_cases hc1 : c = 1
      · subst hc1; simp only [map_one, inv_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte]; exact congrArg Nat.cast ((Fintype.card_eq_nat_card).trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ))
      · simp only [hc1, ↓reduceIte]; obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ hc1
        simpa using sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval c⁻¹)) fun heq ↦ hχ₀ (inv_eq_one.mp (Units.val_eq_one.mp (by simpa using DFunLike.congr_fun heq χ₀)))
    have h1 : diamond 𝔫 (rep 1) f = f := by rw [diamond_eq_of_rayClassMk_eq_mod hf_mod ((hrep 1).trans (map_one _).symm), ← diamond_eq_rightTranslate_scalarGL 1 (x := 1) (by simp) (fun _ _ ↦ by simp) hf_mod]; ext z g; simp [rightTranslate]
    calc f = ((m : ℂ)⁻¹) • ((m : ℂ) • diamond 𝔫 (rep 1) f) := by rw [h1, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
      _ = ((m : ℂ)⁻¹) • ∑ c : NarrowRayClassGroup 𝔫, (∑ χ : NarrowRayClassGroup 𝔫 →* ℂˣ, ((χ c)⁻¹ : ℂ)) • diamond 𝔫 (rep c) f := by congr 1; simp only [horth, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = ∑ χ : NarrowRayClassGroup 𝔫 →* ℂˣ, fᵢ χ := by simp_rw [Finset.sum_smul]; rw [Finset.sum_comm, Finset.smul_sum]
  exact diamondIntegralCuspStable_of_all_algHMF P k hk 𝔫 𝔞 hAlg hc (hrat 𝔞) hm ιL ψ fᵢ qᵢ hfᵢ hqᵢ hsum

/-- Per-field Clause 1, `ℚ`-rationality of `diamond`, and Clause 3 predicates for the `g = 1` vs `g ≥ 2` dichotomy. -/
abbrev HMFClause1Prop (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] : Prop :=
  ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ 𝔫 : (Ideal (𝓞 F))⁰, IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ
abbrev HMFDiamondRatProp (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] : Prop :=
  ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {f : AdelicFn F}, f ∈ CuspForms k (K1 𝔫) → (∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) → ∃ q : QExpansion F ℚ, QExpansion.map (algebraMap ℚ ℂ) q = qExp P k (diamond 𝔫 𝔞 f)
abbrev HMFGeomPackageProp (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] : Prop :=
  ∀ (P : PolarizationData F), ∃ D : AlgHMFData p F P, Nonempty (AuxFullLevelGeom D) ∧
    ∀ (𝔫 : (Ideal (𝓞 F))⁰) (ε : Fin 2) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
      (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R] [IsScalarTower ℤ_[p] O R],
      IsAdmissibleWeight p ε.1 𝔫 R → Nonempty (Sil24Prop82Geom D 𝔫 ε O ζ hζ R)

/-- Master dichotomy assembly of `GeometricHMFEngineProp`, splitting `finrank ℚ F = 1` vs
`2 ≤ finrank ℚ F` and deriving Clause 2 automatically from Clause 3 + `ℚ`-rationality of `diamond`. -/
theorem mkGeometricHMFEngineProp_of_dichotomy
    (hClause1_g1 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], Module.finrank ℚ F = 1 → HMFClause1Prop F) (hClause1_ge2 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], 2 ≤ Module.finrank ℚ F → HMFClause1Prop F)
    (hDiaRat_g1 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], Module.finrank ℚ F = 1 → HMFDiamondRatProp F) (hDiaRat_ge2 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], 2 ≤ Module.finrank ℚ F → HMFDiamondRatProp F)
    (hGeom_g1 : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], Module.finrank ℚ F = 1 → HMFGeomPackageProp p F) (hGeom_ge2 : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], 2 ≤ Module.finrank ℚ F → HMFGeomPackageProp p F) :
    GeometricHMFEngineProp :=
  have hGeom : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], HMFGeomPackageProp p F := fun p _ F _ _ _ ↦ (finrank_eq_one_or_two_le F).elim (hGeom_g1 p F) (hGeom_ge2 p F)
  { integralLatticeFull := fun F _ _ _ ↦ (finrank_eq_one_or_two_le F).elim (hClause1_g1 F) (hClause1_ge2 F),
    diamondIntegralCuspStable := fun F _ _ _ P k hk 𝔫 𝔞 _ hf hc ↦ diamondIntegralCuspStable_of_all_algHMF_and_rat P k hk 𝔫 𝔞 hf (fun p _ ↦ let ⟨D, _⟩ := hGeom p F P; ⟨D⟩) hc fun 𝔟 ↦ (finrank_eq_one_or_two_le F).elim (fun h1 ↦ hDiaRat_g1 F h1 P k hk 𝔫 𝔟 hf hc) (fun h2 ↦ hDiaRat_ge2 F h2 P k hk 𝔫 𝔟 hf hc),
    geometricPackage := fun p _ F _ _ _ P ↦ hGeom p F P }

end MasterAssembly
end Lib.HilbertModularForms.Geometry.Engine
