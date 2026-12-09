module

public import Lib.HilbertModularForms.Geometry.Engine.Sil24GeomBuilder
import Lib.HilbertModularForms.Geometry.Engine.CuspSkyscraperSheaf
import Lib.HilbertModularForms.Silliman.AbstractEquivSurj
import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedStalkSplitO
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite

/-!
# Odd-Weight Equivariant Surjectivity and `RouteCppOddLiftData` Lifting

Applies `AbstractEquivSurj.exists_surjective_isotypic_restriction_twist` directly to odd-weight
constant-term lifting without requiring `AlgHMFData` or `GeometricHMFEngine`:
1. `odd_weight_coverage_of_restriction_twist`: given even-weight step `2 * m` (`m > 0`) on
   `Y ↪ Proj (Sym_R M)`, covers all odd `k = 2 * (m * q + r) + 1 ≥ K₀`.
2. `RouteCppOddLiftData`: geometric and analytic lifting package over any Noetherian ring `R'`
   and character `ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ` (with completed-stalk splittings only at
   cusp points `y ∈ Set.range iBdry.base`, off-cusp points automatic).
3. `exists_odd_constTermLift_of_oddLiftData`: produces the uniform `K₀` lifting every
   `v ∈ C_pkChar p k 𝔫 R' ψ'` (`k ≥ K₀`, `k % 2 = 1`) to `G_k ∈ formsOverChar P k 𝔫 R' ψ'`
   matching `constTermMap` at every `ℂ`-specialization `φ' : R' →+* ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section OddWeightParity

/-- **Odd-weight parity coverage:** given step `m > 0` (from even-weight ample `ℒ` of weight
`2 * m`), every odd `k ≥ 2 * k₀ + 1` writes as `k = 2 * (m * q + r) + 1`, so
`exists_surjective_isotypic_restriction_twist` yields surjectivity for ALL odd `k ≥ K₀`. -/
theorem odd_weight_coverage_of_restriction_twist
    {R M : Type} [CommRing R] [IsNoetherianRing R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] {Y : Scheme.{0}}
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) [IsClosedImmersion j]
    (ℒ : InvertibleSheaf Y) {d : ℕ} (hd : 0 < d)
    (hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
      (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1)))
    {G : Type*} [Monoid G] [Finite G] (ψ : G →* Γ(Y, ⊤)ˣ)
    {m : ℕ} (hm : 0 < m)
    {A B : ℕ → Type*} [∀ k, AddCommGroup (A k)] [∀ k, Module Γ(Y, ⊤) (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module Γ(Y, ⊤) (B k)]
    {ρA : ∀ k, G →* Module.End Γ(Y, ⊤) (A k)} {ρB : ∀ k, G →* Module.End Γ(Y, ⊤) (B k)}
    {res : ∀ k, A k →ₗ[Γ(Y, ⊤)] B k} (hres : ∀ k, IsEquivariant (ρA k) (ρB k) (res k))
    (ℰ 𝒬 : Fin m → Y.Modules) [∀ r, (ℰ r).IsQuasicoherent] [∀ r, (ℰ r).IsFiniteType]
    [∀ r, (𝒬 r).IsQuasicoherent] [∀ r, (𝒬 r).IsFiniteType]
    (ρℰ : ∀ r, G →* End (ℰ r)) (ρ𝒬 : ∀ r, G →* End (𝒬 r))
    (φ : ∀ r, ℰ r ⟶ 𝒬 r) (hφ : ∀ r, SheafEquivariant (ρℰ r) (ρ𝒬 r) (φ r))
    (hsplit : ∀ (r : Fin m) (y : Y), ∃ s :
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((𝒬 r).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((ℰ r).presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (ρ𝒬 r)) g x) =
        adicCompletionAction _ (stalkAction y (ρℰ r)) g (s x)) ∧
      ∀ x, AdicCompletion.map _ ((φ r).stalkₗ y) (s x) = x)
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
        ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom ∘ₗ
          (eA q r).toLinearMap) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, k % 2 = 1 → Function.Surjective (isotypicMap ψ (hres k)) := by
  obtain ⟨k₀, hk₀⟩ := exists_surjective_isotypic_restriction_twist j ℒ hd hℒ ψ hm
    (A := fun n ↦ A (2 * n + 1)) (B := fun n ↦ B (2 * n + 1))
    (ρA := fun n ↦ ρA (2 * n + 1)) (ρB := fun n ↦ ρB (2 * n + 1))
    (res := fun n ↦ res (2 * n + 1)) (fun n ↦ hres (2 * n + 1))
    ℰ 𝒬 ρℰ ρ𝒬 φ hφ hsplit eA eB heA heB hcomm
  refine ⟨2 * k₀ + 1, fun k hk hkodd ↦ ?_⟩
  have hkeq : 2 * (k / 2) + 1 = k := by omega
  have hge : k₀ ≤ k / 2 := by omega
  exact hkeq ▸ hk₀ (k / 2) hge

end OddWeightParity

section RouteCppOddLift

/-- Direct Route C++ odd-weight geometric lifting bundle over a Noetherian ring `R'`
(ZERO `AlgHMFData` / `GeometricHMFEngine` dependency). -/
structure RouteCppOddLiftData (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (R' : Type) [CommRing R'] [IsNoetherianRing R']
    (ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ) : Type 1 where
  M : Type
  [instAddM : AddCommMonoid M]
  [instModM : Module R' M]
  [instFinM : Module.Finite R' M]
  Y : Scheme.{0}
  j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' M)
  [instClosedJ : IsClosedImmersion j]
  eR' : R' →+* Γ(Y, ⊤)
  ℒ : InvertibleSheaf Y
  d : ℕ
  hd : 0 < d
  hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅
    (Scheme.Modules.pullback j).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R' M) 1))
  Z : Scheme.{0}
  iBdry : Z ⟶ Y
  [instClosedZ : IsClosedImmersion iBdry]
  m : ℕ
  hm : 0 < m
  A : ℕ → Type
  B : ℕ → Type
  [instAddA : ∀ k, AddCommGroup (A k)]
  [instModA : ∀ k, Module Γ(Y, ⊤) (A k)]
  [instAddB : ∀ k, AddCommGroup (B k)]
  [instModB : ∀ k, Module Γ(Y, ⊤) (B k)]
  ρA : ∀ k, NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (A k)
  ρB : ∀ k, NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (B k)
  res : ∀ k, A k →ₗ[Γ(Y, ⊤)] B k
  hres : ∀ k, IsEquivariant (ρA k) (ρB k) (res k)
  ℰ : Fin m → Y.Modules
  MBdry : Fin m → Z.Modules
  [instQcohℰ : ∀ r, (ℰ r).IsQuasicoherent]
  [instFTℰ : ∀ r, (ℰ r).IsFiniteType]
  [instQcohMBdry : ∀ r, (MBdry r).IsQuasicoherent]
  [instFTMBdry : ∀ r, (MBdry r).IsFiniteType]
  ρℰ : ∀ r, NarrowRayClassGroup 𝔫 →* CategoryTheory.End (ℰ r)
  ρMBdry : ∀ r, NarrowRayClassGroup 𝔫 →* CategoryTheory.End (MBdry r)
  φ : ∀ r, ℰ r ⟶ (pushforward iBdry).obj (MBdry r)
  hφ : ∀ r, SheafEquivariant (ρℰ r) (pushforwardAction iBdry (ρMBdry r)) (φ r)
  hsplit_cusp : ∀ (r : Fin m) (y : Y), y ∈ Set.range iBdry.base →
    ∃ s : AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (((pushforward iBdry).obj (MBdry r)).presheaf.stalk y) →+
      AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((ℰ r).presheaf.stalk y),
      (∀ (a : Γ(Y, ⊤)) x, s (globalToCompletedStalk Y y a • x) =
        globalToCompletedStalk Y y a • s x) ∧
      (∀ g x, s (adicCompletionAction _ (stalkAction y (pushforwardAction iBdry (ρMBdry r))) g x) =
        adicCompletionAction _ (stalkAction y (ρℰ r)) g (s x)) ∧
      ∀ x, AdicCompletion.map _ ((φ r).stalkₗ y) (s x) = x
  eA : ∀ (q : ℕ) (r : Fin m),
    A (2 * (m * q + r.1) + 1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ r, ⊤)
  eB : ∀ (q : ℕ) (r : Fin m),
    B (2 * (m * q + r.1) + 1) ≃ₗ[Γ(Y, ⊤)]
      Γ((TauCeti.tensorPow ℒ q).obj ⊗ (pushforward iBdry).obj (MBdry r), ⊤)
  heA : ∀ (q : ℕ) (r : Fin m),
    IsEquivariant (ρA (2 * (m * q + r.1) + 1)) (sectionsAction ⊤ (tensorLeftAction _ (ρℰ r)))
      (eA q r).toLinearMap
  heB : ∀ (q : ℕ) (r : Fin m),
    IsEquivariant (ρB (2 * (m * q + r.1) + 1))
      (sectionsAction ⊤ (tensorLeftAction _ (pushforwardAction iBdry (ρMBdry r))))
      (eB q r).toLinearMap
  hcomm : ∀ (q : ℕ) (r : Fin m),
    (eB q r).toLinearMap ∘ₗ res (2 * (m * q + r.1) + 1) =
      ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom ∘ₗ
        (eA q r).toLinearMap
  qExpA : ∀ k, A k → QExpansion F R'
  hqExpA_mem : ∀ (k : ℕ) (a : A k), 2 ≤ k → k % 2 = 1 →
    (∀ g : NarrowRayClassGroup 𝔫, ρA k g a = eR' (ψ' g : R') • a) →
    qExpA k a ∈ formsOverChar P k 𝔫 R' ψ'
  eB_cusp : ∀ k, B k ≃ C_pkSpace p k 𝔫 R'
  eB_smul : ∀ k (c : R') (b : B k), eB_cusp k (eR' c • b) = c • eB_cusp k b
  eB_diamond : ∀ k (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (b : B k),
    (eB_cusp k (ρB k (rayClassMk (narrowRayModulus 𝔫) 𝔞) b)).1 =
      diamondCusp 𝔫 𝔞 R' (eB_cusp k b).1
  hcompat : ∀ (k : ℕ) (a : A k), 2 ≤ k → k % 2 = 1 →
    (∀ g : NarrowRayClassGroup 𝔫, ρA k g a = eR' (ψ' g : R') • a) →
    ∀ (φ' : R' →+* ℂ) (f : AdelicFn F),
      f ∈ ModularFormsChar k 𝔫 ((Units.map φ'.toMonoidHom).comp ψ') →
      qExp P k f = QExpansion.map φ' (qExpA k a) →
      constTermMap P p k 𝔫 f = φ' ∘ (eB_cusp k (res k a)).1

attribute [instance] RouteCppOddLiftData.instAddM RouteCppOddLiftData.instModM
  RouteCppOddLiftData.instFinM RouteCppOddLiftData.instClosedJ RouteCppOddLiftData.instClosedZ
  RouteCppOddLiftData.instAddA RouteCppOddLiftData.instModA RouteCppOddLiftData.instAddB
  RouteCppOddLiftData.instModB RouteCppOddLiftData.instQcohℰ RouteCppOddLiftData.instFTℰ
  RouteCppOddLiftData.instQcohMBdry RouteCppOddLiftData.instFTMBdry

/-- **Odd-weight constant-term lifting over `R'` from `RouteCppOddLiftData`:**
produces `K₀` such that for every odd `k ≥ K₀`, every `v ∈ C_pkChar p k 𝔫 R' ψ'` lifts to
`G_k ∈ formsOverChar P k 𝔫 R' ψ'` matching `constTermMap` at every `φ' : R' →+* ℂ`. -/
theorem exists_odd_constTermLift_of_oddLiftData
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R']
    {ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ}
    (D : RouteCppOddLiftData p P 𝔫 R' ψ') :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'), v ∈ C_pkChar p k 𝔫 R' ψ' →
        ∃ G_k ∈ formsOverChar P k 𝔫 R' ψ',
          ∀ (φ' : R' →+* ℂ) (f : AdelicFn F),
            f ∈ ModularFormsChar k 𝔫 ((Units.map φ'.toMonoidHom).comp ψ') →
            qExp P k f = QExpansion.map φ' G_k →
            constTermMap P p k 𝔫 f = φ' ∘ v := by
  have : IsLocallyNoetherian D.Y := LocallyOfFiniteType.isLocallyNoetherian D.j
  have : ∀ r, ((pushforward D.iBdry).obj (D.MBdry r)).IsQuasicoherent :=
    fun r ↦ (isQuasicoherent_and_isFiniteType_closedPushforward D.iBdry (D.MBdry r)).1
  have : ∀ r, ((pushforward D.iBdry).obj (D.MBdry r)).IsFiniteType :=
    fun r ↦ (isQuasicoherent_and_isFiniteType_closedPushforward D.iBdry (D.MBdry r)).2
  let ψY : NarrowRayClassGroup 𝔫 →* Γ(D.Y, ⊤)ˣ := (Units.map D.eR'.toMonoidHom).comp ψ'
  obtain ⟨K₀, hK₀⟩ := odd_weight_coverage_of_restriction_twist D.j D.ℒ D.hd D.hℒ ψY D.hm
    D.hres D.ℰ (fun r ↦ (pushforward D.iBdry).obj (D.MBdry r)) D.ρℰ
    (fun r ↦ pushforwardAction D.iBdry (D.ρMBdry r)) D.φ D.hφ
    (fun r y ↦ exists_hsplit_all_of_cusp_split D.iBdry (D.ρℰ r) (D.ρMBdry r) (D.φ r)
      (D.hsplit_cusp r) y)
    D.eA D.eB D.heA D.heB D.hcomm
  refine ⟨max K₀ 3, fun k hk hkodd v hv ↦ ?_⟩
  have hk_ge : K₀ ≤ k := (le_max_left K₀ 3).trans hk
  have hk2 : 2 ≤ k := by have := (le_max_right K₀ 3).trans hk; omega
  let b : D.B k := (D.eB_cusp k).symm ⟨v, hv.1⟩
  have hb_iso : b ∈ isotypicSubmodule (NarrowRayClassGroup 𝔫) ψY (D.ρB k) := by
    rw [mem_isotypicSubmodule_iff]
    intro g
    obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
    apply (D.eB_cusp k).injective
    apply Subtype.ext
    rw [D.eB_diamond k 𝔞 b]
    change diamondCusp 𝔫 𝔞 R' (D.eB_cusp k b).1 =
      (D.eB_cusp k (D.eR' (ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R') • b)).1
    rw [D.eB_smul k (ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R') b,
      (D.eB_cusp k).apply_symm_apply]
    have hv_eig : diamondCusp 𝔫 𝔞 R' v = (ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R') • v := by
      have hmem := (Submodule.mem_iInf _).mp hv.2 𝔞
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hmem
      exact hmem
    exact hv_eig
  obtain ⟨⟨a, ha_iso⟩, ha_res⟩ := hK₀ k hk_ge hkodd ⟨b, hb_iso⟩
  have ha_eig : ∀ g : NarrowRayClassGroup 𝔫, D.ρA k g a = D.eR' (ψ' g : R') • a :=
    (mem_isotypicSubmodule_iff ψY (D.ρA k)).mp ha_iso
  refine ⟨D.qExpA k a, D.hqExpA_mem k a hk2 hkodd ha_eig, fun φ' f hf hq ↦ ?_⟩
  rw [D.hcompat k a hk2 hkodd ha_eig φ' f hf hq]
  have hres_eq : D.res k a = b := congrArg Subtype.val ha_res
  rw [hres_eq, (D.eB_cusp k).apply_symm_apply]

end RouteCppOddLift

end Lib.HilbertModularForms.Silliman.ConstTerm
