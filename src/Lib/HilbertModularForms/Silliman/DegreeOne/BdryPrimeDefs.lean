module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCuspLabel
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTarget
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Abstract Boundary Ring and Module Base-Change Helpers (`g = 1`)

Ring-abstract (`O →+* R'`) definitions of `bdryRing'`, `bdryMod'`, `ρbdryMod'`, `piMapRingHom`,
`isPullback_spec_pi`, and `bdryMod'BaseChangeIso`, keeping `extRing` / `RLoc` completely opaque
during scalar-extension elaboration.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BdryPrimeDefs

/-- Base-changed boundary ring `CuspOrbits pe m → R'`. -/
abbrev bdryRing' (pe m : ℕ) [NeZero pe] [NeZero m] (R' : Type) : Type :=
  CuspOrbits pe m → R'

/-- Ring homomorphism `bdryRing' pe m R' →+* (Gamma1CuspsUnram pe m → R')` via `cuspOrbitProj`. -/
def bdryRingToModHom' (pe m : ℕ) [NeZero pe] [NeZero m] (R' : Type) [CommRing R'] :
    bdryRing' pe m R' →+* (Gamma1CuspsUnram pe m → R') :=
  RingHom.pi fun u ↦ Pi.evalRingHom (fun _ : CuspOrbits pe m ↦ R') (cuspOrbitProj pe m u)

/-- Base-changed boundary module `Gamma1CuspsUnram pe m → R'` as a `bdryRing' pe m R'`-module. -/
def bdryMod' (pe m : ℕ) [NeZero pe] [NeZero m] (R' : Type) : Type :=
  Gamma1CuspsUnram pe m → R'

instance (pe m : ℕ) [NeZero pe] [NeZero m] (R' : Type) [CommRing R'] :
    AddCommGroup (bdryMod' pe m R') :=
  inferInstanceAs (AddCommGroup (Gamma1CuspsUnram pe m → R'))

instance (pe m : ℕ) [NeZero pe] [NeZero m] (R' : Type) [CommRing R'] :
    Module (bdryRing' pe m R') (bdryMod' pe m R') :=
  Module.compHom (Gamma1CuspsUnram pe m → R') (bdryRingToModHom' pe m R')

lemma bdryMod'_smul_apply {pe m : ℕ} [NeZero pe] [NeZero m] {R' : Type} [CommRing R']
    (f : bdryRing' pe m R') (φ : bdryMod' pe m R') (u : Gamma1CuspsUnram pe m) :
    (f • φ) u = f (cuspOrbitProj pe m u) * φ u := rfl

lemma bdryMod'_ext {pe m : ℕ} [NeZero pe] [NeZero m] {R' : Type}
    {φ ψ : bdryMod' pe m R'} (h : ∀ u, φ u = ψ u) : φ = ψ :=
  funext h

/-- Diamond action on `bdryMod' pe m R'` matching `ρbdryMod`. -/
def ρbdryMod' {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (R' : Type) [CommRing R'] :
    (ZMod (pe * m))ˣ →* Module.End (bdryRing' pe m R') (bdryMod' pe m R') where
  toFun a :=
    { toFun := fun φ u ↦ (cuspKappa a u : ℤ) • φ (a⁻¹ • u)
      map_add' := fun φ ψ ↦ bdryMod'_ext fun u ↦ by
        change (cuspKappa a u : ℤ) • (φ (a⁻¹ • u) + ψ (a⁻¹ • u)) =
          (cuspKappa a u : ℤ) • φ (a⁻¹ • u) + (cuspKappa a u : ℤ) • ψ (a⁻¹ • u)
        rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_add]
      map_smul' := fun f φ ↦ bdryMod'_ext fun u ↦ by
        change (cuspKappa a u : ℤ) • (f (cuspOrbitProj pe m (a⁻¹ • u)) * φ (a⁻¹ • u)) =
          f (cuspOrbitProj pe m u) * ((cuspKappa a u : ℤ) • φ (a⁻¹ • u))
        rw [cuspOrbitProj_smul, zsmul_eq_mul, zsmul_eq_mul]; ring }
  map_one' := LinearMap.ext fun φ ↦ bdryMod'_ext fun u ↦ by
    change (cuspKappa 1 u : ℤ) • φ ((1 : (ZMod (pe * m))ˣ)⁻¹ • u) = φ u
    rw [inv_one, one_smul, cuspKappa_one u, Units.val_one, one_zsmul]
  map_mul' a b := LinearMap.ext fun φ ↦ bdryMod'_ext fun u ↦ by
    change (cuspKappa (a * b) u : ℤ) • φ ((a * b)⁻¹ • u) =
      (cuspKappa a u : ℤ) • ((cuspKappa b (a⁻¹ • u) : ℤ) • φ (b⁻¹ • (a⁻¹ • u)))
    rw [cuspKappa_mul hpe, mul_inv_rev, mul_smul, Units.val_mul,
      zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]; ring

/-- Pointwise extension `(κ → O) →+* (κ → R')` along `ι : O →+* R'`. -/
def piMapRingHom (κ : Type) {O R' : Type} [CommRing O] [CommRing R'] (ι : O →+* R') :
    (κ → O) →+* (κ → R') :=
  RingHom.pi fun c ↦ ι.comp (Pi.evalRingHom (fun _ : κ ↦ O) c)

/-- Algebra isomorphism `(κ → O) ⊗[O] R' ≃ₐ[O] (κ → R')` for finite `κ`. -/
private def piTensorAlgEquiv (κ : Type) [Fintype κ] {O R' : Type} [CommRing O] [CommRing R']
    [Algebra O R'] :
    ((κ → O) ⊗[O] R') ≃ₐ[O] (κ → R') := by
  classical
  let toA : ((κ → O) ⊗[O] R') →ₐ[O] (κ → R') :=
    Algebra.TensorProduct.lift
      { toRingHom := piMapRingHom κ (algebraMap O R'), commutes' := fun _ ↦ rfl }
      { toRingHom := Pi.constRingHom κ R', commutes' := fun _ ↦ rfl }
      (fun _ _ ↦ mul_comm _ _)
  let invF : (κ → R') → ((κ → O) ⊗[O] R') :=
    fun g ↦ ∑ c : κ, Pi.single (M := fun _ ↦ O) c (1 : O) ⊗ₜ[O] g c
  have hleft : Function.LeftInverse invF toA := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul f r =>
      have hto : ∀ c, toA (f ⊗ₜ[O] r) c = algebraMap O R' (f c) * r := fun c ↦ rfl
      change ∑ c : κ, Pi.single (M := fun _ ↦ O) c 1 ⊗ₜ[O] toA (f ⊗ₜ[O] r) c = f ⊗ₜ[O] r
      calc ∑ c : κ, Pi.single (M := fun _ ↦ O) c 1 ⊗ₜ[O] toA (f ⊗ₜ[O] r) c
          = ∑ c : κ, Pi.single (M := fun _ ↦ O) c 1 ⊗ₜ[O] (f c • r) :=
            Finset.sum_congr rfl fun c _ ↦ by rw [hto c, Algebra.smul_def]
        _ = ∑ c : κ, (f c • Pi.single (M := fun _ ↦ O) c 1) ⊗ₜ[O] r :=
            Finset.sum_congr rfl fun c _ ↦ (TensorProduct.smul_tmul (f c) _ r).symm
        _ = (∑ c : κ, f c • Pi.single (M := fun _ ↦ O) c 1) ⊗ₜ[O] r :=
            (map_sum ((TensorProduct.mk O (κ → O) R').flip r) _ _).symm
        _ = f ⊗ₜ[O] r := by
            congr 1; funext d; rw [Finset.sum_apply, Finset.sum_eq_single d]
            · simp
            · intro c _ hcd; simp [Pi.single_eq_of_ne hcd.symm]
            · intro hd; exact False.elim (hd (Finset.mem_univ d))
    | add x y ihx ihy =>
      change ∑ c, Pi.single (M := fun _ ↦ O) c 1 ⊗ₜ[O] toA (x + y) c = x + y
      simp only [map_add, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ihx ihy
  have hright : Function.RightInverse invF toA := fun g ↦ funext fun d ↦ by
    dsimp only [invF]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single d]
    · simp [toA, piMapRingHom]
    · intro c _ hcd; simp [toA, piMapRingHom, Pi.single_eq_of_ne hcd.symm]
    · intro hd; exact False.elim (hd (Finset.mem_univ d))
  exact AlgEquiv.ofBijective toA ⟨hleft.injective, hright.surjective⟩

/-- Cartesian square `Spec (κ → R') ≅ Spec (κ → O) ×_{Spec O} Spec R'` for finite `κ`. -/
theorem isPullback_spec_pi (κ : Type) [Fintype κ] {O R' : Type} [CommRing O] [CommRing R']
    (ι : O →+* R') :
    IsPullback
      (Spec.map (CommRingCat.ofHom (piMapRingHom κ ι)))
      (Spec.map (CommRingCat.ofHom (Pi.constRingHom κ R')))
      (Spec.map (CommRingCat.ofHom (Pi.constRingHom κ O)))
      (Spec.map (CommRingCat.ofHom ι)) := by
  let _ : Algebra O R' := ι.toAlgebra
  let e : ((κ → O) ⊗[O] R') ≃ₐ[O] (κ → R') := piTensorAlgEquiv κ
  let eRing : CommRingCat.of ((κ → O) ⊗[O] R') ≅ CommRingCat.of (κ → R') :=
    e.toRingEquiv.toCommRingCatIso
  let eSpec : Spec (.of ((κ → O) ⊗[O] R')) ≅ Spec (.of (κ → R')) :=
    { hom := Spec.map eRing.inv
      inv := Spec.map eRing.hom
      hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id] }
  have hL : Spec.map (CommRingCat.ofHom (piMapRingHom κ ι)) =
      Spec.map eRing.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := κ → O) (B := R'))) := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext f c
    change ι (f c) = ι (f c) * 1; exact (mul_one _).symm
  have hR : Spec.map (CommRingCat.ofHom (Pi.constRingHom κ R')) =
      Spec.map eRing.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := O) (A := κ → O) (B := R')).toRingHom) := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext r c
    change r = ι 1 * r; rw [map_one, one_mul]
  let pIso := pullbackSpecIso O (κ → O) R' ≪≫ eSpec
  refine (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (algebraMap O (κ → O))))
      (Spec.map (CommRingCat.ofHom (algebraMap O R')))).of_iso
    pIso (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, hL, Iso.trans_hom, Category.assoc,
      ← Category.assoc eSpec.hom, show eSpec.hom ≫ Spec.map eRing.hom = 𝟙 _ from eSpec.hom_inv_id,
      Category.id_comp, ← pullbackSpecIso_inv_fst O (κ → O) R', Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, hR, Iso.trans_hom, Category.assoc,
      ← Category.assoc eSpec.hom, show eSpec.hom ≫ Spec.map eRing.hom = 𝟙 _ from eSpec.hom_inv_id,
      Category.id_comp, AlgHom.toRingHom_eq_coe,
      ← pullbackSpecIso_inv_snd O (κ → O) R', Iso.hom_inv_id_assoc]

/-- Adjunct morphism `bdryMod' pe m O ⟶ restrictScalars (piMapRingHom ι) (bdryMod' pe m R')`. -/
def bdryMod'AdjHom (pe m : ℕ) [NeZero pe] [NeZero m] {O R' : Type} [CommRing O] [CommRing R']
    (ι : O →+* R') :
    ModuleCat.of (bdryRing' pe m O) (bdryMod' pe m O) ⟶
      (ModuleCat.restrictScalars (piMapRingHom (CuspOrbits pe m) ι)).obj
        (ModuleCat.of (bdryRing' pe m R') (bdryMod' pe m R')) :=
  let X : ModuleCat (bdryRing' pe m O) := ModuleCat.of (bdryRing' pe m O) (bdryMod' pe m O)
  let Y : ModuleCat (bdryRing' pe m O) :=
    (ModuleCat.restrictScalars (piMapRingHom (CuspOrbits pe m) ι)).obj
      (ModuleCat.of (bdryRing' pe m R') (bdryMod' pe m R'))
  ModuleCat.ofHom (X := X) (Y := Y)
    { toFun := fun φ u ↦ ι (φ u)
      map_add' := fun φ₁ φ₂ ↦ bdryMod'_ext fun u ↦ map_add ι (φ₁ u) (φ₂ u)
      map_smul' := fun a φ ↦ bdryMod'_ext fun u ↦ map_mul ι (a (cuspOrbitProj pe m u)) (φ u) }

/-- Ring-abstract scalar-extension isomorphism for `bdryMod'`. -/
def bdryMod'BaseChangeIso (pe m : ℕ) [NeZero pe] [NeZero m] {O R' : Type} [CommRing O] [CommRing R']
    (ι : O →+* R') :
    (ModuleCat.extendScalars (piMapRingHom (CuspOrbits pe m) ι)).obj
        (ModuleCat.of (bdryRing' pe m O) (bdryMod' pe m O)) ≅
      ModuleCat.of (bdryRing' pe m R') (bdryMod' pe m R') := by
  classical
  let inc := piMapRingHom (CuspOrbits pe m) ι
  let M₀ : ModuleCat (bdryRing' pe m O) := ModuleCat.of (bdryRing' pe m O) (bdryMod' pe m O)
  let M₁ : ModuleCat (bdryRing' pe m R') := ModuleCat.of (bdryRing' pe m R') (bdryMod' pe m R')
  let E₀ : ModuleCat (bdryRing' pe m R') := (ModuleCat.extendScalars inc).obj M₀
  let adj := ModuleCat.extendRestrictScalarsAdj inc
  let hom : E₀ ⟶ M₁ := (adj.homEquiv M₀ M₁).symm (bdryMod'AdjHom pe m ι)
  let u₀ : M₀ → E₀ := fun φ ↦ (adj.unit.app M₀).hom φ
  let δ (u : Gamma1CuspsUnram pe m) : M₀ := Pi.single (M := fun _ ↦ O) u (1 : O)
  let inv : M₁ ⟶ E₀ :=
    ModuleCat.ofHom (X := M₁) (Y := E₀)
      { toFun := fun v ↦ ∑ u : Gamma1CuspsUnram pe m,
          (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v u) : bdryRing' pe m R') • u₀ (δ u)
        map_add' := fun v₁ v₂ ↦ by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          change (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v₁ u + v₂ u) :
            bdryRing' pe m R') • u₀ (δ u) = _
          rw [Pi.single_add, add_smul]
        map_smul' := fun g v ↦ by
          let v' : bdryMod' pe m R' := v
          rw [RingHom.id_apply]
          change ∑ u : Gamma1CuspsUnram pe m,
              (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u)
                (g (cuspOrbitProj pe m u) * v' u) : bdryRing' pe m R') • u₀ (δ u) =
            g • ∑ u : Gamma1CuspsUnram pe m,
              (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v' u) : bdryRing' pe m R') •
                u₀ (δ u)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hmul : (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u)
              (g (cuspOrbitProj pe m u) * v' u) : bdryRing' pe m R') =
              g * Pi.single (cuspOrbitProj pe m u) (v' u) := by
            funext c; by_cases hc : c = cuspOrbitProj pe m u
            · subst hc; simp
            · simp [Pi.single_eq_of_ne hc]
          rw [hmul, mul_smul] }
  have hhom_u : ∀ φ : M₀, hom.hom (u₀ φ) = fun u ↦ ι (φ u) := fun φ ↦
    congrArg (fun g ↦ g.hom φ) (Equiv.apply_symm_apply (adj.homEquiv M₀ M₁) (bdryMod'AdjHom pe m ι))
  have hu_smul : ∀ (a : bdryRing' pe m O) (φ : M₀), inc a • u₀ φ = u₀ (a • φ) := fun a φ ↦
    ((adj.unit.app M₀).hom.map_smul a φ).symm
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (adj.homEquiv M₀ E₀).injective
    apply ModuleCat.hom_ext; ext φ
    change inv.hom (hom.hom (u₀ φ)) = u₀ φ
    rw [hhom_u]
    change ∑ u : Gamma1CuspsUnram pe m,
        (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (ι (φ u)) : bdryRing' pe m R') •
          u₀ (δ u) = u₀ φ
    have hsum_eq : ∀ u : Gamma1CuspsUnram pe m,
        (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (ι (φ u)) : bdryRing' pe m R') •
          u₀ (δ u) =
        u₀ ((Pi.single (M := fun _ ↦ O) (cuspOrbitProj pe m u) (φ u) : bdryRing' pe m O) • δ u) :=
      fun u ↦ by
        have hp : (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (ι (φ u)) :
            bdryRing' pe m R') = inc (Pi.single (M := fun _ ↦ O) (cuspOrbitProj pe m u) (φ u)) := by
          funext c; by_cases hc : c = cuspOrbitProj pe m u
          · subst hc; simp [inc, piMapRingHom]
          · simp [inc, piMapRingHom, Pi.single_eq_of_ne hc]
        rw [hp, hu_smul]
    simp_rw [hsum_eq]
    have hsum_u : ∀ (f : Gamma1CuspsUnram pe m → M₀), ∑ u, u₀ (f u) = u₀ (∑ u, f u) := fun f ↦
      (map_sum (adj.unit.app M₀).hom f Finset.univ).symm
    rw [hsum_u]; congr 1; apply bdryMod'_ext; intro w
    have hsw : (∑ u : Gamma1CuspsUnram pe m,
        (Pi.single (M := fun _ ↦ O) (cuspOrbitProj pe m u) (φ u) : bdryRing' pe m O) • δ u) w =
        ∑ u : Gamma1CuspsUnram pe m,
          Pi.single (M := fun _ ↦ O) (cuspOrbitProj pe m u) (φ u) (cuspOrbitProj pe m w) *
            δ u w := Finset.sum_apply _ _ _
    rw [hsw, Finset.sum_eq_single w]
    · simp [δ]
    · intro u _ huw; simp [δ, Pi.single_eq_of_ne huw.symm]
    · intro hw; exact False.elim (hw (Finset.mem_univ w))
  · apply ModuleCat.hom_ext; ext v; apply bdryMod'_ext; intro w
    change hom.hom (∑ u : Gamma1CuspsUnram pe m,
        (Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v u) : bdryRing' pe m R') •
          u₀ (δ u)) w = v w
    rw [map_sum]
    have hsw : (∑ u : Gamma1CuspsUnram pe m,
        hom.hom ((Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v u) : bdryRing' pe m R') •
          u₀ (δ u))) w =
        ∑ u : Gamma1CuspsUnram pe m,
          (hom.hom ((Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v u) : bdryRing' pe m R') •
            u₀ (δ u))) w := Finset.sum_apply _ _ _
    rw [hsw]
    have hterm : ∀ u, (hom.hom ((Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v u) :
          bdryRing' pe m R') • u₀ (δ u))) w =
        Pi.single (M := fun _ ↦ R') (cuspOrbitProj pe m u) (v u) (cuspOrbitProj pe m w) *
          ι (δ u w) := fun u ↦ by rw [map_smul, hhom_u]; rfl
    simp_rw [hterm]
    rw [Finset.sum_eq_single w]
    · simp [δ]
    · intro u _ huw; simp [δ, Pi.single_eq_of_ne huw.symm]
    · intro hw; exact False.elim (hw (Finset.mem_univ w))

lemma bdryMod'BaseChangeIso_hom_unit (pe m : ℕ) [NeZero pe] [NeZero m] {O R' : Type}
    [CommRing O] [CommRing R'] (ι : O →+* R') (φ : bdryMod' pe m O) :
    (bdryMod'BaseChangeIso pe m ι).hom.hom
        (((ModuleCat.extendRestrictScalarsAdj (piMapRingHom (CuspOrbits pe m) ι)).unit.app
          (ModuleCat.of (bdryRing' pe m O) (bdryMod' pe m O))).hom φ) =
      (fun u ↦ ι (φ u)) :=
  congrArg (fun g ↦ g.hom φ)
    (Equiv.apply_symm_apply
      ((ModuleCat.extendRestrictScalarsAdj (piMapRingHom (CuspOrbits pe m) ι)).homEquiv
        (ModuleCat.of (bdryRing' pe m O) (bdryMod' pe m O))
        (ModuleCat.of (bdryRing' pe m R') (bdryMod' pe m R')))
      (bdryMod'AdjHom pe m ι))

lemma bdryMod'BaseChangeIso_hom_equivariant {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {O R' : Type} [CommRing O] [CommRing R']
    (ι : O →+* R') (a : (ZMod (pe * m))ˣ) :
    (ModuleCat.extendScalars (piMapRingHom (CuspOrbits pe m) ι)).map
          (ModuleCat.ofHom (ρbdryMod' hpe O a)) ≫
        (bdryMod'BaseChangeIso pe m ι).hom =
      (bdryMod'BaseChangeIso pe m ι).hom ≫ ModuleCat.ofHom (ρbdryMod' hpe R' a) := by
  let inc := piMapRingHom (CuspOrbits pe m) ι
  let adj := ModuleCat.extendRestrictScalarsAdj inc
  let M₀ : ModuleCat (bdryRing' pe m O) := ModuleCat.of (bdryRing' pe m O) (bdryMod' pe m O)
  let E₀ : ModuleCat (bdryRing' pe m R') := (ModuleCat.extendScalars inc).obj M₀
  let u₀ : M₀ → E₀ := fun φ ↦ (adj.unit.app M₀).hom φ
  let d₀ : M₀ ⟶ M₀ := ModuleCat.ofHom (ρbdryMod' hpe O a)
  apply (adj.homEquiv M₀ _).injective
  apply ModuleCat.hom_ext; ext φ; apply bdryMod'_ext; intro u
  have hnat : ((ModuleCat.extendScalars inc).map d₀).hom (u₀ φ) = u₀ (ρbdryMod' hpe O a φ) :=
    (ConcreteCategory.congr_hom (adj.unit.naturality d₀) φ).symm
  have hL : ((bdryMod'BaseChangeIso pe m ι).hom.hom
      (((ModuleCat.extendScalars inc).map d₀).hom (u₀ φ))) u =
      ι ((cuspKappa a u : ℤ) • φ (a⁻¹ • u)) := by
    rw [hnat, show (bdryMod'BaseChangeIso pe m ι).hom.hom (u₀ _) = _ from
      bdryMod'BaseChangeIso_hom_unit pe m ι (ρbdryMod' hpe O a φ)]; rfl
  have hR : (ρbdryMod' hpe R' a ((bdryMod'BaseChangeIso pe m ι).hom.hom (u₀ φ))) u =
      (cuspKappa a u : ℤ) • ι (φ (a⁻¹ • u)) := by
    rw [show (bdryMod'BaseChangeIso pe m ι).hom.hom (u₀ φ) = _ from
      bdryMod'BaseChangeIso_hom_unit pe m ι φ]; rfl
  change ((bdryMod'BaseChangeIso pe m ι).hom.hom
      (((ModuleCat.extendScalars inc).map d₀).hom (u₀ φ))) u =
    (ρbdryMod' hpe R' a ((bdryMod'BaseChangeIso pe m ι).hom.hom (u₀ φ))) u
  rw [hL, hR, zsmul_eq_mul, map_mul, map_intCast, zsmul_eq_mul]

end BdryPrimeDefs

end Lib.HilbertModularForms.Silliman.DegreeOne
