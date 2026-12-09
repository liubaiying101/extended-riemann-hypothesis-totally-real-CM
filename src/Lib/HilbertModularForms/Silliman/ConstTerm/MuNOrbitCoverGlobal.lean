module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitSegreQuotient
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitNormalCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.TwistedWreathExtension
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegreClosed
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Global `μ_𝔫`-Level Cover `Y'_glob` and `Y₁(𝔫)_{μ, glob}` Over `O_glob = CycAway`

For `M : S7CommonGlobalModels P p m_aux hpm` and any nonzero ideal `𝔫 : (Ideal (𝓞 F))⁰` (both
even and odd `𝔫`), assembles all `Cl⁺(F)²`-orbits `o : NarrowClassGroup F ⧸ (sqClass 𝔫).range`
over `O_glob = M.OGlob` into `MuNGlobalCover M 𝔫`:
- normal, reduced, proper `O_glob`-scheme `Y' := ∐ o, ∐ q : OrbitQ 𝔫, Y'_{orbitBaseClass 𝔫 o}`;
- finite group `G`, normal subgroup `H₁ ◁ G`, `eDia : G ⧸ H₁ ≃* NarrowRayClassGroup 𝔫`;
- `orbitRep`-aligned `G`-action `σY' : G →* Aut Y'` over `Spec M.OGlob`;
- equal-weight finite projective map `f_theta : Y' ⟶ Proj M.OGlob[X_σ]` (using the `d_o`-fold
  Segre diagonal so `f_theta^* 𝒪(1)` has uniform modular weight
  `W₀ = N_prod · |OrbitQ 𝔫| · (2 · 2^g)` across every connected component `(o, q)`).

Base-changed to `O_unr` in `LevelCoverUnr.lean`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

section GlobalCoverHelpers

/-- A coproduct of normal schemes is normal. -/
theorem isNormalScheme_sigma {ι : Type} (Y : ι → Scheme.{0}) [∀ i, IsNormalScheme (Y i)] :
    IsNormalScheme (∐ Y) :=
  IsNormalScheme.of_forall_exists_isOpenImmersion fun x ↦ by
    obtain ⟨⟨i, y⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk Y).surjective x
    exact ⟨Y i, Sigma.ι Y i, inferInstance, inferInstance, ⟨y, by simp⟩⟩

/-- `Proj R[X_σ] ⟶ Spec R` is proper for any finite coordinate type `σ`. -/
theorem isProper_proj_toSpecCoeff (R σ : Type) [CommRing R] [Finite σ] :
    IsProper (Proj.toSpecCoeff (homogeneousSubmodule σ R)) := by
  let : Fintype σ := Fintype.ofFinite σ
  have : Algebra.IsIntegral R (homogeneousSubmodule σ R 0) :=
    ⟨fun x ↦ RingHom.isIntegral_of_surjective _ (fun p ↦ ⟨p.1.coeff 0, Subtype.ext <| by
      rw [SetLike.GradeZero.coe_algebraMap]
      change MvPolynomial.C (p.1.coeff 0) = p.1
      rw [p.1.as_sum, Finset.sum_eq_single 0]
      · simp [MvPolynomial.monomial_zero']
      · intro d hd hd0; exfalso
        have hdeg := ((mem_homogeneousSubmodule _ _).mp p.2) (Finsupp.mem_support_iff.mp hd)
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
        apply hd0; ext i; by_contra hi
        have hpos : 0 < ∑ j ∈ d.support, d j :=
          Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
        omega
      · intro h0; simp [Finsupp.notMem_support_iff.mp h0]⟩) x⟩
  infer_instance

/-- `d`-fold Segre diagonal `Proj R[X_σ] ↪ Proj R[X_{Fin d → σ}]` over `Spec R`, pulling back
`𝒪(1)` to `𝒪(1)^{⊗ d}`. -/
def segreDiagPow (R σ : Type) [CommRing R] (d : ℕ) :
    Proj (homogeneousSubmodule σ R) ⟶ Proj (homogeneousSubmodule (Fin d → σ) R) :=
  (Pi.lift (fun _ : Fin d ↦ 𝟙 (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)))) :
      Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)) ⟶ piProj R (Fin d) σ).left ≫
    piSegre R (Fin d) σ

theorem segreDiagPow_toSpecCoeff (R σ : Type) [CommRing R] (d : ℕ) :
    segreDiagPow R σ d ≫ Proj.toSpecCoeff (homogeneousSubmodule (Fin d → σ) R) =
      Proj.toSpecCoeff (homogeneousSubmodule σ R) := by
  rw [segreDiagPow, Category.assoc, piSegre_toSpecCoeff]
  exact Over.w _

theorem isClosedImmersion_segreDiagPow (R σ : Type) [CommRing R] [Finite σ] {d : ℕ} (hd : 0 < d) :
    IsClosedImmersion (segreDiagPow R σ d) := by
  let : Fintype σ := Fintype.ofFinite σ
  let diag : Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)) ⟶ piProj R (Fin d) σ :=
    Pi.lift fun _ : Fin d ↦ 𝟙 (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)))
  have : Mono diag.left := ⟨fun {T} a b hab ↦ by
    have h0 := congrArg (· ≫ (Pi.π (fun _ : Fin d ↦
      Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R))) ⟨0, hd⟩).left) hab
    have hπ : diag.left ≫ (Pi.π (fun _ : Fin d ↦
        Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R))) ⟨0, hd⟩).left = 𝟙 _ := by
      change (diag ≫ Pi.π _ ⟨0, hd⟩).left = _; simp [diag]
    simpa only [Category.assoc, hπ, Category.comp_id] using h0⟩
  have hmono : Mono (segreDiagPow R σ d) := mono_comp diag.left (piSegre R (Fin d) σ)
  have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule σ R)) := isProper_proj_toSpecCoeff R σ
  have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule (Fin d → σ) R)) :=
    isProper_proj_toSpecCoeff R (Fin d → σ)
  have : IsSeparated (Proj.toSpecCoeff (homogeneousSubmodule (Fin d → σ) R)) := inferInstance
  have : IsProper (segreDiagPow R σ d ≫ Proj.toSpecCoeff (homogeneousSubmodule (Fin d → σ) R)) := by
    rwa [segreDiagPow_toSpecCoeff]
  have hprop : IsProper (segreDiagPow R σ d) :=
    IsProper.of_comp (segreDiagPow R σ d) (Proj.toSpecCoeff (homogeneousSubmodule (Fin d → σ) R))
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, hmono⟩

end GlobalCoverHelpers

section MuNGlobalCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Space of `Cl⁺(F)²`-orbits in `NarrowClassGroup F` for `sqClass 𝔫`. -/
abbrev OrbitIndex (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  NarrowClassGroup F ⧸ (sqClass 𝔫).range

instance finite_orbitIndex (𝔫 : (Ideal (𝓞 F))⁰) : Finite (OrbitIndex 𝔫) :=
  Quotient.finite _

/-- Chosen basepoint narrow ideal class for each `Cl⁺(F)²`-orbit `o : OrbitIndex 𝔫`. -/
def orbitBaseClass (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) : NarrowClassGroup F :=
  Quotient.out o

/-- Common product `N_prod := ∏ o, |OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o)|` equalizing the projective
twisting weight across all `Cl⁺(F)²`-orbits. -/
def orbitWeightProd (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  letI : Fintype (OrbitIndex 𝔫) := Fintype.ofFinite _
  ∏ o : OrbitIndex 𝔫, Nat.card (OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o))

theorem orbitWeightProd_pos (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    0 < orbitWeightProd M 𝔫 := by
  let : Fintype (OrbitIndex 𝔫) := Fintype.ofFinite _
  exact Finset.prod_pos fun o _ ↦ Nat.card_pos

/-- Per-orbit Segre multiplicity `d_o := N_prod / |OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o)|`. -/
def orbitSegreMult (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : ℕ :=
  orbitWeightProd M 𝔫 / Nat.card (OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o))

theorem orbitSegreMult_mul_card (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    orbitSegreMult M 𝔫 o * Nat.card (OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o)) = orbitWeightProd M 𝔫 := by
  let : Fintype (OrbitIndex 𝔫) := Fintype.ofFinite _
  exact Nat.div_mul_cancel
    (Finset.dvd_prod_of_mem (fun o' : OrbitIndex 𝔫 ↦ Nat.card (OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o')))
      (Finset.mem_univ o))

theorem orbitSegreMult_pos (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : 0 < orbitSegreMult M 𝔫 o := by
  by_contra h0
  have heq : orbitSegreMult M 𝔫 o = 0 := by omega
  have hprod := orbitSegreMult_mul_card M 𝔫 o
  rw [heq, zero_mul] at hprod
  exact (orbitWeightProd_pos M 𝔫).ne hprod

/-- Per-orbit equalized Segre coordinate type `Fin d_o → OrbitBaseSegreCoord`. -/
abbrev OrbitGlobalFactorCoord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : Type :=
  Fin (orbitSegreMult M 𝔫 o) → OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o)

/-- Global finite projective coordinate type across all `Cl⁺(F)²`-orbits. -/
abbrev MuNGlobalCoord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  Σ o : OrbitIndex 𝔫, OrbitGlobalFactorCoord M 𝔫 o

instance finite_muNGlobalCoord (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (MuNGlobalCoord M 𝔫) := inferInstance

/-- Per-orbit equal-weight finite map into the global projective space `Proj M.OGlob[X_σ]`. -/
def orbitNormalToGlobalProj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    orbitNormalScheme M 𝔫 (orbitBaseClass 𝔫 o) ⟶
      Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) :=
  letI : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  orbitNormalToProj M 𝔫 (orbitBaseClass 𝔫 o) ≫
    segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o)) (orbitSegreMult M 𝔫 o) ≫
    projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o

theorem isFinite_orbitNormalToGlobalProj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    IsFinite (orbitNormalToGlobalProj M 𝔫 o) := by
  let : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  have : IsFinite (orbitNormalToProj M 𝔫 (orbitBaseClass 𝔫 o)) :=
    isFinite_orbitNormalToProj M 𝔫 (orbitBaseClass 𝔫 o)
  have : IsClosedImmersion (segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o))
      (orbitSegreMult M 𝔫 o)) :=
    isClosedImmersion_segreDiagPow M.OGlob _ (orbitSegreMult_pos M 𝔫 o)
  have : IsClosedImmersion (projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o) :=
    isClosedImmersion_projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o
  change IsFinite (orbitNormalToProj M 𝔫 (orbitBaseClass 𝔫 o) ≫
    segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o)) (orbitSegreMult M 𝔫 o) ≫
    projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o)
  infer_instance

theorem orbitNormalToGlobalProj_toSpecCoeff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    orbitNormalToGlobalProj M 𝔫 o ≫
        Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) =
      orbitNormalBase M 𝔫 (orbitBaseClass 𝔫 o) := by
  let : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  dsimp only [orbitNormalToGlobalProj]
  rw [Category.assoc, Category.assoc, projSigmaCoordIncl_toSpecCoeff, segreDiagPow_toSpecCoeff,
    orbitNormalToProj_toSpecCoeff]

/-- Per-orbit `OrbitG0`-element aligning `cosetSec (diamondStab 𝔫) q` with `orbitRep_spec` at
coset `q : OrbitQ 𝔫`. -/
def orbitCosetAlignElem (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) :=
  let c₀ := orbitBaseClass 𝔫 o
  let 𝔞_q := (orbitRep_spec P 𝔫 c₀ q).2.choose
  have hq : QuotientGroup.mk (s := diamondStab 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞_q) = q :=
    (orbitRep_spec P 𝔫 c₀ q).2.choose_spec.choose_spec.2.1
  let δ : diamondStab 𝔫 := ⟨(rayClassMk (narrowRayModulus 𝔫) 𝔞_q)⁻¹ * cosetSec (diamondStab 𝔫) q, by
    rw [← QuotientGroup.eq]
    exact hq.trans (mk_cosetSec (diamondStab 𝔫) q).symm⟩
  (orbitG0Proj_surjective M 𝔫 c₀ δ).choose

/-- Per-orbit diagonal aligning automorphism on `∐ _ : OrbitQ 𝔫, Y'_{c₀}` over `Spec M.OGlob`. -/
def orbitCosetAlignAut (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    Aut (∐ fun _ : OrbitQ 𝔫 ↦ orbitNormalScheme M 𝔫 (orbitBaseClass 𝔫 o)) :=
  let c₀ := orbitBaseClass 𝔫 o
  ⟨{ hom := Sigma.desc fun q ↦ (orbitNormalAct M 𝔫 c₀ (orbitCosetAlignElem M 𝔫 o q)).asIso.hom ≫
       Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitNormalScheme M 𝔫 c₀) q
     inv := Sigma.desc fun q ↦ (orbitNormalAct M 𝔫 c₀ (orbitCosetAlignElem M 𝔫 o q)).asIso.inv ≫
       Sigma.ι (fun _ : OrbitQ 𝔫 ↦ orbitNormalScheme M 𝔫 c₀) q
     hom_inv_id := by
       apply Sigma.hom_ext; intro q
       rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
         Iso.hom_inv_id_assoc, Category.comp_id]
     inv_hom_id := by
       apply Sigma.hom_ext; intro q
       rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
         Iso.inv_hom_id_assoc, Category.comp_id] }⟩

/-- Per-orbit `orbitRep`-aligned twisted wreath action on `∐ _ : OrbitQ 𝔫, Y'_{c₀}`. -/
def orbitTwistedAction (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    TwistedWreathExt (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o)) →*
      Aut (∐ fun _ : OrbitQ 𝔫 ↦ orbitNormalScheme M 𝔫 (orbitBaseClass 𝔫 o)) :=
  (MulAut.conj (orbitCosetAlignAut M 𝔫 o)).toMonoidHom.comp
    (twistedWreathCoprodAction (orbitNormalAct M 𝔫 (orbitBaseClass 𝔫 o)))

theorem orbitTwistedAction_over (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (x : TwistedWreathExt (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o))) :
    (orbitTwistedAction M 𝔫 o x).asIso.hom ≫
        Sigma.desc (fun _ : OrbitQ 𝔫 ↦ orbitNormalBase M 𝔫 (orbitBaseClass 𝔫 o)) =
      Sigma.desc (fun _ : OrbitQ 𝔫 ↦ orbitNormalBase M 𝔫 (orbitBaseClass 𝔫 o)) := by
  let s := Sigma.desc (fun _ : OrbitQ 𝔫 ↦ orbitNormalBase M 𝔫 (orbitBaseClass 𝔫 o))
  have hhom : (orbitCosetAlignAut M 𝔫 o).asIso.hom ≫ s = s := by
    apply Sigma.hom_ext; intro q
    dsimp only [orbitCosetAlignAut, s]
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app]
    exact orbitNormalAct_over M 𝔫 (orbitBaseClass 𝔫 o) _
  have hinv : (orbitCosetAlignAut M 𝔫 o).asIso.inv ≫ s = s := by
    calc (orbitCosetAlignAut M 𝔫 o).asIso.inv ≫ s
        = (orbitCosetAlignAut M 𝔫 o).asIso.inv ≫ (orbitCosetAlignAut M 𝔫 o).asIso.hom ≫ s := by
            rw [hhom]
      _ = s := Iso.inv_hom_id_assoc _ _
  have htw : (twistedWreathCoprodAction (orbitNormalAct M 𝔫 (orbitBaseClass 𝔫 o)) x).asIso.hom ≫ s = s :=
    twistedWreathCoprodAction_over _ _ (orbitNormalAct_over M 𝔫 (orbitBaseClass 𝔫 o)) x
  change ((orbitCosetAlignAut M 𝔫 o).asIso.inv ≫
      (twistedWreathCoprodAction (orbitNormalAct M 𝔫 (orbitBaseClass 𝔫 o)) x).asIso.hom ≫
      (orbitCosetAlignAut M 𝔫 o).asIso.hom) ≫ s = s
  rw [Category.assoc, Category.assoc, hhom, htw, hinv]

/-- **Global `μ_𝔫`-Level Cover Package Over `O_glob = M.OGlob`:** valid for EVERY nonzero ideal
`𝔫 : (Ideal (𝓞 F))⁰` (even or odd!). Directly reusable by Track `S3` over `O_glob = CycAway` and
base-changed to `O_unr` for Track `S7`. -/
structure MuNGlobalCover (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    Type 1 where
  G : Type
  [instGroupG : Group G]
  [instFintypeG : Fintype G]
  [instDecEqG : DecidableEq G]
  H₁ : Subgroup G
  [instNormalH₁ : H₁.Normal]
  [instFintypeH₁ : Fintype H₁]
  eDia : (G ⧸ H₁) ≃* NarrowRayClassGroup 𝔫
  σ : Type
  [instFintypeσ : Fintype σ]
  Y' : Scheme.{0}
  [instNormalY' : IsNormalScheme Y']
  [instReducedY' : IsReduced Y']
  sY' : Y' ⟶ Spec (.of M.OGlob)
  [instProperY' : IsProper sY']
  [instLftY' : LocallyOfFiniteType sY']
  σY' : G →* Aut Y'
  hσY'_over : ∀ g : G, (σY' g).asIso.hom ≫ sY' = sY'
  f_theta : Y' ⟶ Proj (homogeneousSubmodule σ M.OGlob)
  [instFiniteF : IsFinite f_theta]
  hf_over : f_theta ≫ Proj.toSpecCoeff (homogeneousSubmodule σ M.OGlob) = sY'

attribute [instance] MuNGlobalCover.instGroupG MuNGlobalCover.instFintypeG
  MuNGlobalCover.instDecEqG MuNGlobalCover.instNormalH₁ MuNGlobalCover.instFintypeH₁
  MuNGlobalCover.instFintypeσ MuNGlobalCover.instNormalY' MuNGlobalCover.instReducedY'
  MuNGlobalCover.instProperY' MuNGlobalCover.instLftY' MuNGlobalCover.instFiniteF

/-- Unconditional construction of the global `μ_𝔫`-level cover `MuNGlobalCover M 𝔫` over
`O_glob = M.OGlob` for ANY nonzero ideal `𝔫` (even or odd). -/
def mkMuNGlobalCover (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    MuNGlobalCover M 𝔫 := by
  classical
  letI : Fintype (OrbitIndex 𝔫) := Fintype.ofFinite _
  letI : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  letI : ∀ o : OrbitIndex 𝔫, Fintype (OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o)) :=
    fun _ ↦ Fintype.ofFinite _
  letI : Fintype (MuNGlobalCoord M 𝔫) := Fintype.ofFinite _
  let proj_o : ∀ o : OrbitIndex 𝔫,
      TwistedWreathExt (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o)) →* NarrowRayClassGroup 𝔫 :=
    fun o ↦ TwistedWreathExt.proj (orbitG0Proj M 𝔫 (orbitBaseClass 𝔫 o))
  let G := OrbitFiberProd proj_o
  let o₀ : OrbitIndex 𝔫 := QuotientGroup.mk 1
  let H₁ : Subgroup G := (OrbitFiberProd.proj proj_o o₀).ker
  let eDia : G ⧸ H₁ ≃* NarrowRayClassGroup 𝔫 :=
    OrbitFiberProd.quotKerEquiv proj_o o₀ fun o ↦
      TwistedWreathExt.proj_surjective (orbitG0Proj_surjective M 𝔫 (orbitBaseClass 𝔫 o))
  let Y_o : OrbitIndex 𝔫 → Scheme.{0} := fun o ↦
    ∐ fun _ : OrbitQ 𝔫 ↦ orbitNormalScheme M 𝔫 (orbitBaseClass 𝔫 o)
  haveI hnorm_o : ∀ o, IsNormalScheme (Y_o o) := fun o ↦
    @isNormalScheme_sigma _ _ fun _ ↦ isNormalScheme_orbitNormalScheme M 𝔫 (orbitBaseClass 𝔫 o)
  let Y' : Scheme.{0} := ∐ Y_o
  haveI hnorm : IsNormalScheme Y' := isNormalScheme_sigma Y_o
  haveI hred : IsReduced Y' := inferInstance
  let s_o : ∀ o, Y_o o ⟶ Spec (.of M.OGlob) := fun o ↦
    Sigma.desc fun _ ↦ orbitNormalBase M 𝔫 (orbitBaseClass 𝔫 o)
  let sY' : Y' ⟶ Spec (.of M.OGlob) := Sigma.desc s_o
  let f_o : ∀ o, Y_o o ⟶ Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) := fun o ↦
    Sigma.desc fun _ ↦ orbitNormalToGlobalProj M 𝔫 o
  have hfin_o : ∀ o, IsFinite (f_o o) := fun o ↦
    TauCeti.IsFinite.sigmaDesc fun _ ↦ isFinite_orbitNormalToGlobalProj M 𝔫 o
  let f_theta : Y' ⟶ Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) := Sigma.desc f_o
  haveI hfin : IsFinite f_theta := TauCeti.IsFinite.sigmaDesc hfin_o
  have hf_over : f_theta ≫ Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) = sY' := by
    apply Sigma.hom_ext; intro o
    dsimp only [f_theta, sY', f_o, s_o]
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app]
    apply Sigma.hom_ext; intro q
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app,
      orbitNormalToGlobalProj_toSpecCoeff]
  haveI hprop_proj : IsProper (Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob)) :=
    isProper_proj_toSpecCoeff M.OGlob (MuNGlobalCoord M 𝔫)
  haveI hprop_sY' : IsProper sY' := by
    rw [← hf_over]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  haveI hlft_sY' : LocallyOfFiniteType sY' := inferInstance
  let σY' : G →* Aut Y' := orbitFiberProdCoprodAction (p := proj_o) (orbitTwistedAction M 𝔫)
  have hσY'_over : ∀ g : G, (σY' g).asIso.hom ≫ sY' = sY' :=
    orbitFiberProdCoprodAction_over s_o (orbitTwistedAction M 𝔫) (orbitTwistedAction_over M 𝔫)
  exact
    { G := G
      H₁ := H₁
      eDia := eDia
      σ := MuNGlobalCoord M 𝔫
      Y' := Y'
      sY' := sY'
      σY' := σY'
      hσY'_over := hσY'_over
      f_theta := f_theta
      hf_over := hf_over }

/-- Global `H₁`-quotient `Y₁(𝔫)_{μ, glob} := Y'_glob ⧸ H₁` over `O_glob = M.OGlob` (ready for direct
consumption by Track `S3`!). -/
def MuNGlobalCover.Y₁ {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (C : MuNGlobalCover M 𝔫) : Scheme.{0} :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  quotient (C.σY'.comp C.H₁.subtype)

end MuNGlobalCover

end Lib.HilbertModularForms.Silliman.ConstTerm
