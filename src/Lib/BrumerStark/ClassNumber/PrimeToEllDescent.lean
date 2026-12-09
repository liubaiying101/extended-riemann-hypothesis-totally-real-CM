module

public import Lib.BrumerStark.Statement.OddTarget
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.ClassNumber.ArtinFormalism
import Lib.BrumerStark.ClassNumber.RayClassNormTower
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Star.Basic

/-!
# Prime-to-`ℓ` Descent of `χ`-Parts of `Cl^T(H)^∨` (Dasgupta–Kakde Lemma 5.2)

For a CM abelian extension `H / K` (`K` totally real) of degree prime to `ℓ`, an intermediate field
`K ⊆ E ⊆ H`, and a character `β : Gal(E/K) →* Oˣ` with inflation `α = β ∘ res : Gal(H/K) →* Oˣ`,
extension of ideals and `[H : E]⁻¹ N_{H/E}` are mutually inverse on the `β`/`α`-parts
(Dasgupta–Kakde (2023), Lemma 5.2), so
`#(Cl^T(E)^∨ ⊗_{ℤ[Gal(E/K)]} O_β) = #(Cl^T(H)^∨ ⊗_{ℤ[Gal(H/K)]} O_α)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

private theorem isUnit_natCast_padicInt_of_coprime {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
    (hcop : Nat.Coprime n ℓ) : IsUnit (n : ℤ_[ℓ]) := by
  by_contra hnu
  obtain ⟨a, ha⟩ := (PadicInt.norm_lt_one_iff_dvd (n : ℤ_[ℓ])).mp (PadicInt.not_isUnit_iff.mp hnu)
  have hval := congrArg PadicInt.toZMod ha
  have hℓ0 : (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [map_natCast, map_mul, hℓ0, zero_mul] at hval
  exact (Fact.out : ℓ.Prime).not_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff n ℓ).mp hval) dvd_rfl)

private def tensorTopAddEquiv {O G : Type} [CommRing O] [CommGroup G] (χ : G →* Oˣ)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] :
    letI : Algebra (MonoidAlgebra ℤ (⊤ : Subgroup G)) O :=
      (((χ.comp (⊤ : Subgroup G).subtype).charEval.toRingHom).comp
        (MonoidAlgebra.mapRingHom (⊤ : Subgroup G) (algebraMap ℤ O))).toAlgebra
    letI : Module (MonoidAlgebra ℤ (⊤ : Subgroup G)) M :=
      Module.compHom M (MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup G).subtype)
    letI : Algebra (MonoidAlgebra ℤ G) O :=
      ((χ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G (algebraMap ℤ O))).toAlgebra
    (O ⊗[MonoidAlgebra ℤ (⊤ : Subgroup G)] M) ≃+ (O ⊗[MonoidAlgebra ℤ G] M) := by
  let _ : Algebra (MonoidAlgebra ℤ (⊤ : Subgroup G)) O :=
    (((χ.comp (⊤ : Subgroup G).subtype).charEval.toRingHom).comp
      (MonoidAlgebra.mapRingHom (⊤ : Subgroup G) (algebraMap ℤ O))).toAlgebra
  let _ : Module (MonoidAlgebra ℤ (⊤ : Subgroup G)) M :=
    Module.compHom M (MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup G).subtype)
  let _ : Algebra (MonoidAlgebra ℤ G) O :=
    ((χ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G (algebraMap ℤ O))).toAlgebra
  have hsmul_top : ∀ (z : ℤ[(⊤ : Subgroup G)]) (o : O),
      z • o = (MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup G).subtype z) • o := by
    intro z o
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [add_smul, map_add, ha, hb]
    | single g a =>
      change algebraMap ℤ[(⊤ : Subgroup G)] O (MonoidAlgebra.single g a) * o =
        algebraMap ℤ[G] O (MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup G).subtype
          (MonoidAlgebra.single g a)) * o
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      simp [RingHom.algebraMap_toAlgebra, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval]
  let fwd : (O ⊗[ℤ[(⊤ : Subgroup G)]] M) →+ (O ⊗[ℤ[G]] M) := TensorProduct.liftAddHom
    { toFun := fun o : O ↦
        { toFun := fun m : M ↦ o ⊗ₜ[ℤ[G]] m
          map_zero' := TensorProduct.tmul_zero _ _
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _ }
      map_zero' := AddMonoidHom.ext fun _ ↦ TensorProduct.zero_tmul _ _
      map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ TensorProduct.add_tmul _ _ _ }
    fun z o m ↦ by
      change (z • o) ⊗ₜ[ℤ[G]] m =
        o ⊗ₜ[ℤ[G]] (MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup G).subtype z • m)
      rw [hsmul_top z o, TensorProduct.smul_tmul]
  let bwd : (O ⊗[ℤ[G]] M) →+ (O ⊗[ℤ[(⊤ : Subgroup G)]] M) := TensorProduct.liftAddHom
    { toFun := fun o : O ↦
        { toFun := fun m : M ↦ o ⊗ₜ[ℤ[(⊤ : Subgroup G)]] m
          map_zero' := TensorProduct.tmul_zero _ _
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _ }
      map_zero' := AddMonoidHom.ext fun _ ↦ TensorProduct.zero_tmul _ _
      map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ TensorProduct.add_tmul _ _ _ }
    fun z o m ↦ by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ha hb =>
        simp only [add_smul, map_add, AddMonoidHom.add_apply] at ha hb ⊢; rw [ha, hb]
      | single g a =>
        let g' : (⊤ : Subgroup G) := ⟨g, trivial⟩
        have h1 : MonoidAlgebra.single g a =
            MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup G).subtype
              (MonoidAlgebra.single g' a) := by
          rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]; rfl
        change (MonoidAlgebra.single g a • o) ⊗ₜ[ℤ[(⊤ : Subgroup G)]] m =
          o ⊗ₜ[ℤ[(⊤ : Subgroup G)]] (MonoidAlgebra.single g a • m)
        rw [h1, ← hsmul_top, TensorProduct.smul_tmul]; rfl
  refine { toFun := fwd, invFun := bwd, left_inv := fun t ↦ ?_, right_inv := fun t ↦ ?_, map_add' := fwd.map_add }
  · induction t using TensorProduct.inductionOn with
    | tmul o m => rfl
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  · induction t using TensorProduct.inductionOn with
    | tmul o m => rfl
    | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- **Dasgupta–Kakde Lemma 5.2** (`bs-refs/dk.txt` L1708–1718).

Proof sketch: write `N := Gal(H/E) ≤ Gal(H/K)` (`|N|` is a unit in `O` by `hcop`). On `Cl^T`,
`rayClassNormTower K H E T ∘ rayClassExtTower K H E T = (·)^{|N|}` and
`rayClassExtTower ∘ rayClassNormTower = ∏_{σ ∈ N} σ` (`RayClassNormTower`). Dualize (precompose
characters) to get `ℤ`-linear maps between `Cl^T(E)^∨` and `Cl^T(H)^∨` intertwining the
`Gal(H/K)`-actions through `res`; after `⊗ O_α` (on which `N` acts trivially as `α|_N = 1`) both
composites are multiplication by the unit `|N|`, giving an additive equivalence of the two tensor
products (use `card_chiComponent_tensor_eq_subgroup` to replace `O[G]_α ⊗_{ℤ[G]} M` by
`O_α ⊗_{ℤ[⊤]} M` if convenient). -/
theorem card_chiComponent_rayDual_intermediate_eq
    {ℓ : ℕ} [Fact ℓ.Prime]
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra K H] [IsAbelianGalois K H]
    (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (hcop : Nat.Coprime (Nat.card (H ≃ₐ[K] H)) ℓ)
    (E : IntermediateField K H) (β : (E ≃ₐ[K] E) →* Oˣ) :
    letI : NumberField E := NumberField.of_intermediateField E
    letI : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E H
    let α : (H ≃ₐ[K] H) →* Oˣ := β.comp (AlgEquiv.restrictNormalHom (F := K) (K₁ := H) E)
    Nat.card (chiComponent O (E ≃ₐ[K] E) ⊤ (β.comp (⊤ : Subgroup (E ≃ₐ[K] E)).subtype) ⊗[MonoidAlgebra ℤ (E ≃ₐ[K] E)]
        tauCetiRayDualModuleT K E T) =
      Nat.card (chiComponent O (H ≃ₐ[K] H) ⊤ (α.comp (⊤ : Subgroup (H ≃ₐ[K] H)).subtype) ⊗[MonoidAlgebra ℤ (H ≃ₐ[K] H)]
        tauCetiRayDualModuleT K H T) := by
  classical
  have _ := hT_unram
  let : NumberField E := NumberField.of_intermediateField E
  let : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E H
  have : IsGalois E H := IsGalois.tower_top_of_isGalois K E H
  let res : (H ≃ₐ[K] H) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom (F := K) (K₁ := H) E
  let α : (H ≃ₐ[K] H) →* Oˣ := β.comp res
  dsimp only
  rw [card_chiComponent_tensor_eq_subgroup (⊤ : Subgroup (E ≃ₐ[K] E))
      (β.comp (⊤ : Subgroup (E ≃ₐ[K] E)).subtype) (tauCetiRayDualModuleT K E T),
    card_chiComponent_tensor_eq_subgroup (⊤ : Subgroup (H ≃ₐ[K] H))
      (α.comp (⊤ : Subgroup (H ≃ₐ[K] H)).subtype) (tauCetiRayDualModuleT K H T),
    Nat.card_congr (tensorTopAddEquiv β (tauCetiRayDualModuleT K E T)).toEquiv,
    Nat.card_congr (tensorTopAddEquiv α (tauCetiRayDualModuleT K H T)).toEquiv]
  let _ : Algebra (MonoidAlgebra ℤ (E ≃ₐ[K] E)) O :=
    ((β.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom (E ≃ₐ[K] E) (algebraMap ℤ O))).toAlgebra
  let _ : Algebra (MonoidAlgebra ℤ (H ≃ₐ[K] H)) O :=
    ((α.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom (H ≃ₐ[K] H) (algebraMap ℤ O))).toAlgebra
  let d : ℕ := Module.finrank E H
  have hd_dvd : d ∣ Nat.card (H ≃ₐ[K] H) := by
    rw [IsGalois.card_aut_eq_finrank (F := K) (E := H), ← Module.finrank_mul_finrank K E H]
    exact dvd_mul_left d _
  have hd_unit : IsUnit (d : O) := by
    simpa only [map_natCast] using
      (isUnit_natCast_padicInt_of_coprime (hcop.coprime_dvd_left hd_dvd)).map (algebraMap ℤ_[ℓ] O)
  let u : Oˣ := hd_unit.unit
  have hu : (u : O) = d := hd_unit.unit_spec
  let ext := rayClassExtTower K H E T
  let norm := rayClassNormTower K H E T
  let eE := (tauCetiRayDualRepT K E T).asModuleEquiv
  let eH := (tauCetiRayDualRepT K H T).asModuleEquiv
  let extDual : tauCetiRayDualModuleT K H T →+ tauCetiRayDualModuleT K E T :=
    { toFun := fun f ↦ eE.symm ((eH f).comp ext.toAdditive)
      map_zero' := by simp
      map_add' := fun f₁ f₂ ↦ by
        apply eE.injective
        refine AddMonoidHom.ext fun x ↦ ?_
        simp }
  let normDual : tauCetiRayDualModuleT K E T →+ tauCetiRayDualModuleT K H T :=
    { toFun := fun g ↦ eH.symm ((eE g).comp norm.toAdditive)
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by
        apply eH.injective
        refine AddMonoidHom.ext fun x ↦ ?_
        simp }
  have hextDual_eval : ∀ f x, eE (extDual f) x = (eH f) (ext.toAdditive x) := fun f x ↦
    congrArg (fun h ↦ h x) (eE.apply_symm_apply ((eH f).comp ext.toAdditive))
  have hnormDual_eval : ∀ g x, eH (normDual g) x = (eE g) (norm.toAdditive x) := fun g x ↦
    congrArg (fun h ↦ h x) (eH.apply_symm_apply ((eE g).comp norm.toAdditive))
  have hextDual_smul : ∀ (σ : H ≃ₐ[K] H) (f : tauCetiRayDualModuleT K H T),
      extDual (MonoidAlgebra.single σ (1 : ℤ) • f) =
        MonoidAlgebra.single (res σ) (1 : ℤ) • extDual f := fun σ f ↦ by
    apply eE.injective
    refine AddMonoidHom.ext fun x ↦ ?_
    rw [hextDual_eval, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
    change (eH f) (Additive.ofMul (rayClassAutT T σ⁻¹ (ext (Additive.toMul x)))) =
      (eE (extDual f)) (Additive.ofMul (rayClassAutT T (res σ)⁻¹ (Additive.toMul x)))
    rw [hextDual_eval]
    change (eH f) (Additive.ofMul (rayClassAutT T σ⁻¹ (ext (Additive.toMul x)))) =
      (eH f) (Additive.ofMul (ext (rayClassAutT T (res σ)⁻¹ (Additive.toMul x))))
    rw [← map_inv res, rayClassAutT_rayClassExtTower K H E T σ⁻¹ (res σ⁻¹)
      (fun y ↦ AlgEquiv.restrictNormal_commutes σ⁻¹ E y)]
  have hnormDual_smul : ∀ (σ : H ≃ₐ[K] H) (g : tauCetiRayDualModuleT K E T),
      normDual (MonoidAlgebra.single (res σ) (1 : ℤ) • g) =
        MonoidAlgebra.single σ (1 : ℤ) • normDual g := fun σ g ↦ by
    apply eH.injective
    refine AddMonoidHom.ext fun x ↦ ?_
    rw [hnormDual_eval, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
    change (eE g) (Additive.ofMul (rayClassAutT T (res σ)⁻¹ (norm (Additive.toMul x)))) =
      (eH (normDual g)) (Additive.ofMul (rayClassAutT T σ⁻¹ (Additive.toMul x)))
    rw [hnormDual_eval]
    change (eE g) (Additive.ofMul (rayClassAutT T (res σ)⁻¹ (norm (Additive.toMul x)))) =
      (eE g) (Additive.ofMul (norm (rayClassAutT T σ⁻¹ (Additive.toMul x))))
    rw [← map_inv res, rayClassNormTower_rayClassAutT K H E T σ⁻¹]
  have hext_norm : ∀ g : tauCetiRayDualModuleT K E T, extDual (normDual g) = d • g := fun g ↦ by
    apply eE.injective
    refine AddMonoidHom.ext fun x ↦ ?_
    rw [hextDual_eval, hnormDual_eval, map_nsmul]
    change (eE g) (Additive.ofMul (norm (ext (Additive.toMul x)))) = d • (eE g x)
    rw [rayClassNormTower_rayClassExtTower K H E T]
    change (eE g) (d • x) = d • (eE g x)
    exact map_nsmul (eE g) d x
  have hnorm_ext : ∀ f : tauCetiRayDualModuleT K H T,
      normDual (extDual f) =
        ∑ σ : H ≃ₐ[E] H, MonoidAlgebra.single (σ.restrictScalars K) (1 : ℤ) • f := fun f ↦ by
    apply eH.injective
    refine AddMonoidHom.ext fun x ↦ ?_
    rw [hnormDual_eval, hextDual_eval]
    have hrhs : (eH (∑ σ : H ≃ₐ[E] H, MonoidAlgebra.single (σ.restrictScalars K) (1 : ℤ) • f)) x =
        ∑ σ : H ≃ₐ[E] H,
          (eH f) (Additive.ofMul (rayClassAutT T (σ.restrictScalars K)⁻¹ (Additive.toMul x))) := by
      rw [map_sum, show (∑ σ : H ≃ₐ[E] H, eH (MonoidAlgebra.single (σ.restrictScalars K) (1 : ℤ) • f)) x =
        ∑ σ : H ≃ₐ[E] H, (eH (MonoidAlgebra.single (σ.restrictScalars K) (1 : ℤ) • f)) x from
          map_sum (AddMonoidHom.eval x) _ _]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
      rfl
    rw [hrhs]
    change (eH f) (Additive.ofMul (ext (norm (Additive.toMul x)))) = _
    rw [rayClassExtTower_rayClassNormTower K H E T]
    change (eH f) (∑ σ : H ≃ₐ[E] H, Additive.ofMul (rayClassAutT T (σ.restrictScalars K) (Additive.toMul x))) = _
    rw [map_sum]
    refine (Fintype.sum_equiv (Equiv.inv (H ≃ₐ[E] H)) _ _ fun σ ↦ ?_).symm
    rw [show (σ.restrictScalars K)⁻¹ = (σ⁻¹).restrictScalars K from AlgEquiv.ext fun _ ↦ rfl]; rfl
  have hsmul_res : ∀ (σ : H ≃ₐ[K] H) (o : O),
      (MonoidAlgebra.single σ (1 : ℤ) : ℤ[H ≃ₐ[K] H]) • o =
        (MonoidAlgebra.single (res σ) (1 : ℤ) : ℤ[E ≃ₐ[K] E]) • o := fun σ o ↦ by
    change algebraMap ℤ[H ≃ₐ[K] H] O (MonoidAlgebra.single σ 1) * o =
      algebraMap ℤ[E ≃ₐ[K] E] O (MonoidAlgebra.single (res σ) 1) * o
    simp [RingHom.algebraMap_toAlgebra, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, α]
  have hres_gal : ∀ σ : H ≃ₐ[E] H, res (σ.restrictScalars K) = 1 := fun σ ↦
    AlgEquiv.ext fun y ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) E y).trans (σ.commutes y)
  have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective H
  let fwd : (O ⊗[ℤ[E ≃ₐ[K] E]] tauCetiRayDualModuleT K E T) →+
      (O ⊗[ℤ[H ≃ₐ[K] H]] tauCetiRayDualModuleT K H T) := TensorProduct.liftAddHom
    { toFun := fun o : O ↦
        { toFun := fun g : tauCetiRayDualModuleT K E T ↦
            (((u⁻¹ : Oˣ) : O) * o) ⊗ₜ[ℤ[H ≃ₐ[K] H]] normDual g
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun _ ↦ by dsimp; rw [mul_zero, TensorProduct.zero_tmul]
      map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ by dsimp; rw [mul_add, TensorProduct.add_tmul] }
    fun z o g ↦ by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ha hb =>
        simp only [add_smul, map_add, AddMonoidHom.add_apply] at ha hb ⊢; rw [ha, hb]
      | single τ a =>
        obtain ⟨σ, rfl⟩ := hsurj τ
        have ha1 : MonoidAlgebra.single (res σ) a = a • MonoidAlgebra.single (res σ) (1 : ℤ) := by
          simp [MonoidAlgebra.smul_single]
        change (((u⁻¹ : Oˣ) : O) * (MonoidAlgebra.single (res σ) a • o)) ⊗ₜ[ℤ[H ≃ₐ[K] H]] normDual g =
          (((u⁻¹ : Oˣ) : O) * o) ⊗ₜ[ℤ[H ≃ₐ[K] H]] normDual (MonoidAlgebra.single (res σ) a • g)
        rw [ha1, smul_assoc, smul_assoc, map_zsmul, hnormDual_smul,
          ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
        congr 1
        rw [zsmul_eq_mul, zsmul_eq_mul, ← hsmul_res]
        change ((u⁻¹ : Oˣ) : O) * ((a : O) * (algebraMap ℤ[H ≃ₐ[K] H] O (MonoidAlgebra.single σ 1) * o)) =
          algebraMap ℤ[H ≃ₐ[K] H] O (MonoidAlgebra.single σ 1) * ((a : O) * (((u⁻¹ : Oˣ) : O) * o))
        ring
  let bwd : (O ⊗[ℤ[H ≃ₐ[K] H]] tauCetiRayDualModuleT K H T) →+
      (O ⊗[ℤ[E ≃ₐ[K] E]] tauCetiRayDualModuleT K E T) := TensorProduct.liftAddHom
    { toFun := fun o : O ↦
        { toFun := fun f : tauCetiRayDualModuleT K H T ↦ o ⊗ₜ[ℤ[E ≃ₐ[K] E]] extDual f
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun _ ↦ TensorProduct.zero_tmul _ _
      map_add' := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ TensorProduct.add_tmul _ _ _ }
    fun z o f ↦ by
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ha hb =>
        simp only [add_smul, map_add, AddMonoidHom.add_apply] at ha hb ⊢; rw [ha, hb]
      | single σ a =>
        have ha1 : MonoidAlgebra.single σ a = a • MonoidAlgebra.single σ (1 : ℤ) := by
          simp [MonoidAlgebra.smul_single]
        change (MonoidAlgebra.single σ a • o) ⊗ₜ[ℤ[E ≃ₐ[K] E]] extDual f =
          o ⊗ₜ[ℤ[E ≃ₐ[K] E]] extDual (MonoidAlgebra.single σ a • f)
        rw [ha1, smul_assoc, smul_assoc, map_zsmul, hextDual_smul,
          ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
        congr 1
        rw [hsmul_res, zsmul_eq_mul, zsmul_eq_mul]
        change (a : O) * (algebraMap ℤ[E ≃ₐ[K] E] O (MonoidAlgebra.single (res σ) 1) * o) =
          algebraMap ℤ[E ≃ₐ[K] E] O (MonoidAlgebra.single (res σ) 1) * ((a : O) * o)
        ring
  refine Nat.card_congr ({ toFun := fwd, invFun := bwd, left_inv := fun t ↦ ?_, right_inv := fun t ↦ ?_, map_add' := fwd.map_add } :
      (O ⊗[ℤ[E ≃ₐ[K] E]] tauCetiRayDualModuleT K E T) ≃+
        (O ⊗[ℤ[H ≃ₐ[K] H]] tauCetiRayDualModuleT K H T)).toEquiv
  · induction t using TensorProduct.inductionOn with
    | tmul o g =>
      change (((u⁻¹ : Oˣ) : O) * o) ⊗ₜ[ℤ[E ≃ₐ[K] E]] extDual (normDual g) = o ⊗ₜ[ℤ[E ≃ₐ[K] E]] g
      rw [hext_norm, ← Nat.cast_smul_eq_nsmul ℤ d g, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      congr 1
      change (d : ℤ) • (((u⁻¹ : Oˣ) : O) * o) = o
      rw [zsmul_eq_mul, Int.cast_natCast, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  · induction t using TensorProduct.inductionOn with
    | tmul o f =>
      change (((u⁻¹ : Oˣ) : O) * o) ⊗ₜ[ℤ[H ≃ₐ[K] H]] normDual (extDual f) = o ⊗ₜ[ℤ[H ≃ₐ[K] H]] f
      rw [hnorm_ext, TensorProduct.tmul_sum]
      have hterm : ∀ σ : H ≃ₐ[E] H,
          (((u⁻¹ : Oˣ) : O) * o) ⊗ₜ[ℤ[H ≃ₐ[K] H]]
            (MonoidAlgebra.single (σ.restrictScalars K) (1 : ℤ) • f) =
          (((u⁻¹ : Oˣ) : O) * o) ⊗ₜ[ℤ[H ≃ₐ[K] H]] f := fun σ ↦ by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        congr 1
        rw [hsmul_res, hres_gal]
        change algebraMap ℤ[E ≃ₐ[K] E] O (MonoidAlgebra.single 1 1) * _ = _
        simp [RingHom.algebraMap_toAlgebra, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank (F := E) (E := H),
        ← Nat.cast_smul_eq_nsmul ℤ (Module.finrank E H), TensorProduct.smul_tmul']
      congr 1
      change (d : ℤ) • (((u⁻¹ : Oˣ) : O) * o) = o
      rw [zsmul_eq_mul, Int.cast_natCast, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    | add _ _ h₁ h₂ => simp [h₁, h₂]

end Lib.BrumerStark.ClassNumber
