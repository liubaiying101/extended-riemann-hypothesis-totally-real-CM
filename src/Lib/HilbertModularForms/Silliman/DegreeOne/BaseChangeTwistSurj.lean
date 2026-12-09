module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedStalkSplitO
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormalCodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.OddWeightEquivSurj
public import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeGeom
public import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeGlobalSec
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesComm
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphLoc
import Mathlib.Tactic.TypeStar

/-!
# Flat Base Change of Odd-Weight Twist Surjectivity (`g = 1`)

Lifts `O`-level periodic twist data `(eA, eB, heA, heB, hcomm)` along a flat extension `O →+* R'`
(`R'` Noetherian) together with completed-stalk splittings on `Y' = Y ×_{Spec O} Spec R'` to
`ConstTerm.odd_weight_coverage_of_restriction_twist`, and instantiates on `yMid` / `Y'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractBaseChangeSurj

/-- Flat base change of an `O`-level periodic twist diagram into
`ConstTerm.odd_weight_coverage_of_restriction_twist` over a Noetherian flat `O`-algebra `R'`. -/
theorem odd_weight_surj_baseChange_of_flat
    {O R' M : Type} [CommRing O] [CommRing R'] [IsNoetherianRing R']
    [Algebra O R'] [Module.Flat O R']
    [AddCommMonoid M] [Module R' M] [Module.Finite R' M]
    {Y Y' : Scheme.{0}} [Y.Over (Spec (.of O))] [Y'.Over (Spec (.of R'))]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g : Y' ⟶ Y)
    (H : IsPullback g (Y' ↘ Spec (.of R')) (Y ↘ Spec (.of O))
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (hO : Function.Bijective (baseTopHom O Y))
    (j : Y' ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' M)) [IsClosedImmersion j]
    (ℒ : InvertibleSheaf Y) {d : ℕ} (hd : 0 < d)
    (hℒ : Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' M) 1)))
    {G : Type*} [Monoid G] [Finite G] (ψ : G →* R'ˣ)
    {m : ℕ} (hm : 0 < m)
    {A B : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module Γ(Y, ⊤) (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module Γ(Y, ⊤) (B k)]
    (ρA : ∀ k, G →* Module.End Γ(Y, ⊤) (A k))
    (ρB : ∀ k, G →* Module.End Γ(Y, ⊤) (B k))
    (res : ∀ k, A k →ₗ[Γ(Y, ⊤)] B k)
    (hres : ∀ k, IsEquivariant (ρA k) (ρB k) (res k))
    (ℰ 𝒬 : Fin m → Y.Modules) [∀ r, (ℰ r).IsQuasicoherent] [∀ r, (ℰ r).IsFiniteType]
    [∀ r, (𝒬 r).IsQuasicoherent] [∀ r, (𝒬 r).IsFiniteType]
    (ρℰ : ∀ r, G →* CategoryTheory.End (ℰ r))
    (ρ𝒬 : ∀ r, G →* CategoryTheory.End (𝒬 r))
    (φ : ∀ r, ℰ r ⟶ 𝒬 r) (hφ : ∀ r, SheafEquivariant (ρℰ r) (ρ𝒬 r) (φ r))
    (hsplit : ∀ (r : Fin m) (y : Y'),
      ConstTerm.HasCompletedStalkSplit (ConstTerm.pullbackAction g (ρℰ r))
        (ConstTerm.pullbackAction g (ρ𝒬 r)) ((Scheme.Modules.pullback g).map (φ r)) y)
    (eA : ∀ (q : ℕ) (r : Fin m),
      A (2 * (m * q + r.1) + 1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ r, ⊤))
    (eB : ∀ (q : ℕ) (r : Fin m),
      B (2 * (m * q + r.1) + 1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ 𝒬 r, ⊤))
    (heA : ∀ (q : ℕ) (r : Fin m),
      IsEquivariant (ρA (2 * (m * q + r.1) + 1)) (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r)))
        (eA q r).toLinearMap)
    (heB : ∀ (q : ℕ) (r : Fin m),
      IsEquivariant (ρB (2 * (m * q + r.1) + 1)) (sectionsAction ⊤ (tensorLeftAction _ (ρ𝒬 r)))
        (eB q r).toLinearMap)
    (hcomm : ∀ (q : ℕ) (r : Fin m),
      (eB q r).toLinearMap ∘ₗ res (2 * (m * q + r.1) + 1) =
        ((Scheme.Modules.sectionsFunctor ⊤).map
            ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom ∘ₗ
          (eA q r).toLinearMap) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, k % 2 = 1 →
      ∀ b' : R' ⊗[O] ResMod (baseTopHom O Y) (B k),
        (∀ a : G, (resModLinearMap (baseTopHom O Y) (ρB k a)).baseChange R' b' = (ψ a : R') • b') →
        ∃ a' : R' ⊗[O] ResMod (baseTopHom O Y) (A k),
          (∀ a : G, (resModLinearMap (baseTopHom O Y) (ρA k a)).baseChange R' a' =
            (ψ a : R') • a') ∧
          (resModLinearMap (baseTopHom O Y) (res k)).baseChange R' a' = b' := by
  let eR : R' ≃+* Γ(Y', ⊤) := RingEquiv.ofBijective (baseTopHom R' Y')
    (bijective_baseTopHom_of_isPullback H hO)
  let A' (k : ℕ) : Type := ResMod eR.symm.toRingHom (R' ⊗[O] ResMod (baseTopHom O Y) (A k))
  let B' (k : ℕ) : Type := ResMod eR.symm.toRingHom (R' ⊗[O] ResMod (baseTopHom O Y) (B k))
  let ρA' (k : ℕ) : G →* Module.End Γ(Y', ⊤) (A' k) :=
    resModAction eR.symm.toRingHom (baseChangeAction (resModAction (baseTopHom O Y) (ρA k)))
  let ρB' (k : ℕ) : G →* Module.End Γ(Y', ⊤) (B' k) :=
    resModAction eR.symm.toRingHom (baseChangeAction (resModAction (baseTopHom O Y) (ρB k)))
  let res' (k : ℕ) : A' k →ₗ[Γ(Y', ⊤)] B' k :=
    resModLinearMap eR.symm.toRingHom ((resModLinearMap (baseTopHom O Y) (res k)).baseChange R')
  have hres' (k : ℕ) : IsEquivariant (ρA' k) (ρB' k) (res' k) := fun a ↦ by
    apply LinearMap.ext; intro x
    change (resModLinearMap (baseTopHom O Y) (res k)).baseChange R'
        ((resModLinearMap (baseTopHom O Y) (ρA k a)).baseChange R' x) =
      (resModLinearMap (baseTopHom O Y) (ρB k a)).baseChange R'
        ((resModLinearMap (baseTopHom O Y) (res k)).baseChange R' x)
    induction x using TensorProduct.inductionOn with
    | tmul r s =>
      simp only [LinearMap.baseChange_tmul]
      exact congrArg (r ⊗ₜ[O] ·) (LinearMap.congr_fun (hres k a) s)
    | add x y ihx ihy => simp only [map_add, ihx, ihy]
  let mkSecEquiv (q : ℕ) (N : Y.Modules) [N.IsQuasicoherent] {X : Type}
      [AddCommGroup X] [Module Γ(Y, ⊤) X]
      (eX : X ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ N, ⊤)) :
      ResMod eR.symm.toRingHom (R' ⊗[O] ResMod (baseTopHom O Y) X) ≃ₗ[Γ(Y', ⊤)]
        Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj ⊗
          (Scheme.Modules.pullback g).obj N, ⊤) :=
    let eR'lin : (R' ⊗[O] ResMod (baseTopHom O Y) X) ≃ₗ[R']
        ResMod (baseTopHom R' Y')
          Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj ⊗
            (Scheme.Modules.pullback g).obj N, ⊤) :=
      (LinearEquiv.baseChange O R' _ _ (resModLinearEquiv (baseTopHom O Y) eX)).trans
        ((flatPullbackGlobalEquiv H ((TauCeti.tensorPow ℒ q).obj ⊗ N)).trans
          (resModLinearEquiv (baseTopHom R' Y')
            (sectionsIsoLinearEquiv (pullbackTensorPowLeftIso g ℒ q N))))
    { toFun := eR'lin
      invFun := eR'lin.symm
      left_inv := eR'lin.left_inv
      right_inv := eR'lin.right_inv
      map_add' := eR'lin.map_add
      map_smul' := fun c (x : R' ⊗[O] ResMod (baseTopHom O Y) X) ↦ by
        rw [RingHom.id_apply]
        let y₀ : Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj ⊗
          (Scheme.Modules.pullback g).obj N, ⊤) := eR'lin x
        have hm : (eR'lin (eR.symm c • x) :
            Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj ⊗
              (Scheme.Modules.pullback g).obj N, ⊤)) =
            baseTopHom R' Y' (eR.symm c) • y₀ := eR'lin.map_smul (eR.symm c) x
        change (eR'lin (eR.symm c • x) :
            Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj ⊗
              (Scheme.Modules.pullback g).obj N, ⊤)) = c • y₀
        rw [hm, show baseTopHom R' Y' (eR.symm c) = eR (eR.symm c) from rfl, eR.apply_symm_apply] }
  have hmk_nat : ∀ (q : ℕ) {N₁ N₂ : Y.Modules} [N₁.IsQuasicoherent] [N₂.IsQuasicoherent]
      {X₁ X₂ : Type} [AddCommGroup X₁] [Module Γ(Y, ⊤) X₁] [AddCommGroup X₂] [Module Γ(Y, ⊤) X₂]
      (e₁ : X₁ ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ N₁, ⊤))
      (e₂ : X₂ ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ N₂, ⊤))
      (u : X₁ →ₗ[Γ(Y, ⊤)] X₂) (f : N₁ ⟶ N₂)
      (hsq : e₂.toLinearMap ∘ₗ u =
        ((Scheme.Modules.sectionsFunctor ⊤).map
            ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map f)).hom ∘ₗ
          e₁.toLinearMap),
      (mkSecEquiv q N₂ e₂).toLinearMap ∘ₗ
          resModLinearMap eR.symm.toRingHom ((resModLinearMap (baseTopHom O Y) u).baseChange R') =
        ((Scheme.Modules.sectionsFunctor ⊤).map
            ((tensorLeft (TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj).map
              ((Scheme.Modules.pullback g).map f))).hom ∘ₗ
          (mkSecEquiv q N₁ e₁).toLinearMap := by
    intro q N₁ N₂ _ _ X₁ X₂ _ _ _ _ e₁ e₂ u f hsq
    apply LinearMap.ext; intro x
    let fL : ((TauCeti.tensorPow ℒ q).obj ⊗ N₁) ⟶ ((TauCeti.tensorPow ℒ q).obj ⊗ N₂) :=
      (tensorLeft (TauCeti.tensorPow ℒ q).obj).map f
    let fL' := (tensorLeft (TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj).map
      ((Scheme.Modules.pullback g).map f)
    let e₁' := LinearEquiv.baseChange O R' _ _ (resModLinearEquiv (baseTopHom O Y) e₁)
    let e₂' := LinearEquiv.baseChange O R' _ _ (resModLinearEquiv (baseTopHom O Y) e₂)
    let u' := (resModLinearMap (baseTopHom O Y) u).baseChange R'
    let fL_bc : (R' ⊗[O] ResMod (baseTopHom O Y) Γ((TauCeti.tensorPow ℒ q).obj ⊗ N₁, ⊤)) →ₗ[R']
        (R' ⊗[O] ResMod (baseTopHom O Y) Γ((TauCeti.tensorPow ℒ q).obj ⊗ N₂, ⊤)) :=
      (resModLinearMap (baseTopHom O Y) ((Scheme.Modules.sectionsFunctor ⊤).map fL).hom).baseChange R'
    have hbc_u : e₂' (u' x) = fL_bc (e₁' x) := by
      let x₀ : R' ⊗[O] ResMod (baseTopHom O Y) X₁ := x
      change e₂' (u' x₀) = fL_bc (e₁' x₀)
      induction x₀ using TensorProduct.inductionOn with
      | tmul r s =>
        have h1 : u' (r ⊗ₜ[O] s) = r ⊗ₜ[O] (resModLinearMap (baseTopHom O Y) u s) :=
          LinearMap.baseChange_tmul _ r s
        have h2 : e₂' (r ⊗ₜ[O] (resModLinearMap (baseTopHom O Y) u s)) =
            r ⊗ₜ[O] (resModLinearEquiv (baseTopHom O Y) e₂
              (resModLinearMap (baseTopHom O Y) u s)) :=
          LinearEquiv.baseChange_tmul O R' _ _ r _
        have h3 : e₁' (r ⊗ₜ[O] s) = r ⊗ₜ[O] (resModLinearEquiv (baseTopHom O Y) e₁ s) :=
          LinearEquiv.baseChange_tmul O R' _ _ r s
        let fLs : ResMod (baseTopHom O Y) Γ((TauCeti.tensorPow ℒ q).obj ⊗ N₁, ⊤) →ₗ[O]
            ResMod (baseTopHom O Y) Γ((TauCeti.tensorPow ℒ q).obj ⊗ N₂, ⊤) :=
          resModLinearMap (baseTopHom O Y) ((Scheme.Modules.sectionsFunctor ⊤).map fL).hom
        have h4 : fL_bc (r ⊗ₜ[O] (resModLinearEquiv (baseTopHom O Y) e₁ s)) =
            r ⊗ₜ[O] fLs (resModLinearEquiv (baseTopHom O Y) e₁ s) :=
          LinearMap.baseChange_tmul fLs r _
        rw [h1, h2, h3, h4]
        exact congrArg (r ⊗ₜ[O] ·) (LinearMap.congr_fun hsq s)
      | add x₁ x₂ ih₁ ih₂ =>
        rw [u'.map_add, e₂'.map_add, e₁'.map_add, fL_bc.map_add, ih₁, ih₂]
    have hnat : (flatPullbackGlobalEquiv H _ (e₂' (u' x)) :
        Γ((Scheme.Modules.pullback g).obj ((TauCeti.tensorPow ℒ q).obj ⊗ N₂), ⊤)) =
        ((Scheme.Modules.pullback g).map fL).app ⊤ (flatPullbackGlobalEquiv H _ (e₁' x)) :=
      (congrArg (flatPullbackGlobalEquiv H _) hbc_u).trans
        (flatPullbackGlobalEquiv_naturality H fL (e₁' x))
    change (pullbackTensorPowLeftIso g ℒ q N₂).hom.app ⊤
        (flatPullbackGlobalEquiv H _ (e₂' (u' x))) =
      fL'.app ⊤ ((pullbackTensorPowLeftIso g ℒ q N₁).hom.app ⊤
        (flatPullbackGlobalEquiv H _ (e₁' x)))
    refine (congrArg ((pullbackTensorPowLeftIso g ℒ q N₂).hom.app ⊤) hnat).trans ?_
    let y : Γ((Scheme.Modules.pullback g).obj ((TauCeti.tensorPow ℒ q).obj ⊗ N₁), ⊤) :=
      flatPullbackGlobalEquiv H _ (e₁' x)
    change (pullbackTensorPowLeftIso g ℒ q N₂).hom.app ⊤
        (((Scheme.Modules.pullback g).map fL).app ⊤ y) =
      fL'.app ⊤ ((pullbackTensorPowLeftIso g ℒ q N₁).hom.app ⊤ y)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      pullbackTensorPowLeftIso_naturality g ℒ q f]
  let eA' (q : ℕ) (r : Fin m) := mkSecEquiv q (ℰ r) (eA q r)
  let eB' (q : ℕ) (r : Fin m) := mkSecEquiv q (𝒬 r) (eB q r)
  have heA' (q : ℕ) (r : Fin m) :
      IsEquivariant (ρA' (2 * (m * q + r.1) + 1))
        (sectionsAction ⊤ (tensorLeftAction _ (ConstTerm.pullbackAction g (ρℰ r))))
        (eA' q r).toLinearMap := fun a ↦
    hmk_nat q (eA q r) (eA q r) (ρA _ a) (ρℰ r a).asHom (heA q r a)
  have heB' (q : ℕ) (r : Fin m) :
      IsEquivariant (ρB' (2 * (m * q + r.1) + 1))
        (sectionsAction ⊤ (tensorLeftAction _ (ConstTerm.pullbackAction g (ρ𝒬 r))))
        (eB' q r).toLinearMap := fun a ↦
    hmk_nat q (eB q r) (eB q r) (ρB _ a) (ρ𝒬 r a).asHom (heB q r a)
  have hcomm' (q : ℕ) (r : Fin m) :
      (eB' q r).toLinearMap ∘ₗ res' (2 * (m * q + r.1) + 1) =
        ((Scheme.Modules.sectionsFunctor ⊤).map
            ((tensorLeft (TauCeti.tensorPow ((InvertibleSheaf.pullback g).obj ℒ) q).obj).map
              ((Scheme.Modules.pullback g).map (φ r)))).hom ∘ₗ
          (eA' q r).toLinearMap :=
    hmk_nat q (eA q r) (eB q r) (res _) (φ r) (hcomm q r)
  let ψY : G →* Γ(Y', ⊤)ˣ := (Units.map eR.toMonoidHom).comp ψ
  obtain ⟨K₀, hK₀⟩ := ConstTerm.odd_weight_coverage_of_restriction_twist j
    ((InvertibleSheaf.pullback g).obj ℒ) hd hℒ ψY hm
    (A := A') (B := B') (ρA := ρA') (ρB := ρB') (res := res') hres'
    (fun r ↦ (Scheme.Modules.pullback g).obj (ℰ r))
    (fun r ↦ (Scheme.Modules.pullback g).obj (𝒬 r))
    (fun r ↦ ConstTerm.pullbackAction g (ρℰ r)) (fun r ↦ ConstTerm.pullbackAction g (ρ𝒬 r))
    (fun r ↦ (Scheme.Modules.pullback g).map (φ r))
    (fun r ↦ ConstTerm.sheafEquivariant_pullback_map g (hφ r))
    hsplit eA' eB' heA' heB' hcomm'
  refine ⟨K₀, fun k hk hkodd b' hb' ↦ ?_⟩
  let b₀ : B' k := b'
  have hb_iso : b₀ ∈ isotypicSubmodule G ψY (ρB' k) :=
    (mem_isotypicSubmodule_iff ψY (ρB' k)).mpr fun a ↦ by
      change (resModLinearMap (baseTopHom O Y) (ρB k a)).baseChange R' b' =
        eR.symm (eR (ψ a : R')) • b'
      rw [eR.symm_apply_apply]
      exact hb' a
  obtain ⟨⟨a', ha_iso⟩, ha_res⟩ := hK₀ k hk hkodd ⟨b₀, hb_iso⟩
  let a₀ : R' ⊗[O] ResMod (baseTopHom O Y) (A k) := a'
  refine ⟨a₀, fun a ↦ ?_, congrArg Subtype.val ha_res⟩
  have h := (mem_isotypicSubmodule_iff ψY (ρA' k)).mp ha_iso a
  change (resModLinearMap (baseTopHom O Y) (ρA k a)).baseChange R' a₀ =
    eR.symm (eR (ψ a : R')) • a₀ at h
  rwa [eR.symm_apply_apply] at h

end AbstractBaseChangeSurj

section YMidInstantiation

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo rLocAlgExt

variable {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m] {hm : 0 < m}
  {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem bijective_baseTopHom_yMid (B : RLocCyclotomicBridge p hm hcop E)
    (hcop_pe : Nat.Coprime m pe) :
    Function.Bijective (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) := by
  have heq : baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)) =
      (yMidGlobalSectionsEquiv B hcop_pe).symm.toRingHom := by
    rw [baseTopHom_eq_appTop]; rfl
  rw [heq]
  exact (yMidGlobalSectionsEquiv B hcop_pe).symm.bijective

theorem bijective_eR'_yMid (B : RLocCyclotomicBridge p hm hcop E) (hcop_pe : Nat.Coprime m pe)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] :
    Function.Bijective (eR' B (dvd_mul_left m pe) R) := by
  have _ : Module.Flat B.RLoc
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
    moduleFlat_rLoc_extRing B R
  have _ : CompactSpace (yMid B (dvd_mul_left m pe)) :=
    (isAmple_ℒ_mid B (dvd_mul_left m pe)).compactSpace
  have _ : QuasiSeparatedSpace (yMid B (dvd_mul_left m pe)) :=
    (isAmple_ℒ_mid B (dvd_mul_left m pe)).quasiSeparatedSpace
  have heq : eR' B (dvd_mul_left m pe) R =
      baseTopHom (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
        (Y' B (dvd_mul_left m pe) R) :=
    (baseTopHom_eq_appTop (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
      (Y' B (dvd_mul_left m pe) R)).symm
  rw [heq]
  exact bijective_baseTopHom_of_isPullback
    (O := B.RLoc)
    (R' := ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
    (IsPullback.of_hasPullback (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc))
      (Spec.map (CommRingCat.ofHom (rLocToExtRing B R))))
    (bijective_baseTopHom_yMid B hcop_pe)

/-- Base-changed odd-weight isotypic surjectivity of `res_loc` over `R' = extRing E R` given
completed-stalk splittings at all points of `Y'`. -/
theorem exists_odd_surj_yMid_baseChange {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (ψ : (ZMod (pe * m))ˣ →*
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)ˣ)
    (hsplit : ∀ (r : Fin (m_per B pe)) (y : Y' B (dvd_mul_left m pe) R),
      ConstTerm.HasCompletedStalkSplit
        (ConstTerm.pullbackAction (p_O B (dvd_mul_left m pe) R) (ρℰ₀ B (W_r B (Or.inl hpe) r)))
        (ConstTerm.pullbackAction (p_O B (dvd_mul_left m pe) R) (ρ𝒬_loc C hcop_pe hpe))
        ((Scheme.Modules.pullback (p_O B (dvd_mul_left m pe) R)).map
          (φ_loc_base C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r))) y) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, k % 2 = 1 →
      ∀ b' : ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R ⊗[B.RLoc]
          ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (B_loc C hcop_pe k),
        (∀ a : (ZMod (pe * m))ˣ,
          (resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
            (ρB_loc C hcop_pe hpe k a)).baseChange _ b' = (ψ a : _) • b') →
        ∃ a' : ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R ⊗[B.RLoc]
            ResMod (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe))) (A_loc B (Or.inl hpe) k),
          (∀ a : (ZMod (pe * m))ˣ,
            (resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
              (ρA_loc B (Or.inl hpe) k a)).baseChange _ a' = (ψ a : _) • a') ∧
          (resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
            (res_loc C hcop_pe hpe k)).baseChange _ a' = b' := by
  have hN3 : 3 ≤ pe * m := three_le_mul_of_hpe m Fact.out hpe
  have _ : Module.Flat B.RLoc
      (ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R) :=
    moduleFlat_rLoc_extRing B R
  have _ : CompactSpace (yMid B (dvd_mul_left m pe)) :=
    (isAmple_ℒ_mid B (dvd_mul_left m pe)).compactSpace
  have _ : QuasiSeparatedSpace (yMid B (dvd_mul_left m pe)) :=
    (isAmple_ℒ_mid B (dvd_mul_left m pe)).quasiSeparatedSpace
  have _ : (𝒬_loc C hcop_pe).IsQuasicoherent := isQuasicoherent_𝒬_loc C hN3 hcop_pe
  have _ : (𝒬_loc C hcop_pe).IsFiniteType := isFiniteType_𝒬_loc C hN3 hcop_pe
  exact odd_weight_surj_baseChange_of_flat
    (O := B.RLoc)
    (R' := ConstTerm.extRing (ConstTerm.UnramifiedPadicExt.ofCyclotomic E) R)
    (p_O B (dvd_mul_left m pe) R)
    (IsPullback.of_hasPullback (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc))
      (Spec.map (CommRingCat.ofHom (rLocToExtRing B R))))
    (bijective_baseTopHom_yMid B hcop_pe)
    (j' B (dvd_mul_left m pe) R)
    (ℒ_mid B (dvd_mul_left m pe)) (hd' B (dvd_mul_left m pe) R) (hℒ' B (dvd_mul_left m pe) R)
    ψ (m_per_pos B pe)
    (ρA_loc B (Or.inl hpe)) (ρB_loc C hcop_pe hpe) (res_loc C hcop_pe hpe)
    (hres_loc C hN3 hcop_pe hpe)
    (fun r ↦ ℰ₀ B (W_r B (Or.inl hpe) r)) (fun _ ↦ 𝒬_loc C hcop_pe)
    (fun r ↦ ρℰ₀ B (W_r B (Or.inl hpe) r)) (fun _ ↦ ρ𝒬_loc C hcop_pe hpe)
    (fun r ↦ φ_loc_base C hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega) (W_r B (Or.inl hpe) r))
    (fun r ↦ φ_loc_equivariant_base C hN3 hcop_pe hpe ⟨r.1 + 6, by ring⟩ (by omega)
      (W_r B (Or.inl hpe) r))
    hsplit
    (eA_loc B (Or.inl hpe))
    (fun q r ↦ eB_loc_twist C hcop_pe q (2 * (m_per B pe * q + r.1) + 1))
    (heA_loc B (Or.inl hpe))
    (fun q r ↦ heB_loc_twist C hcop_pe hpe q (2 * (m_per B pe * q + r.1) + 1))
    (res_loc_twist_comm C hcop_pe hpe)

end YMidInstantiation

end Lib.HilbertModularForms.Silliman.DegreeOne
