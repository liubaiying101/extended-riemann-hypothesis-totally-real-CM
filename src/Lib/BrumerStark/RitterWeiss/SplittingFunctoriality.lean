module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree

/-!
# Functoriality and Connecting-Map Normalization of `Rep.splittingModule`

Given a group homomorphism `f : H →* G`, representations `A : Rep k H`, `B : Rep k G`, a
morphism `φ : A ⟶ Rep.res f B`, and classes `uA ∈ H²(H, A)`, `uB ∈ H²(G, B)` satisfying
`φ_*(uA) = res_f(uB)`, this module constructs the induced morphism of splitting modules

`splittingModuleMap : Rep.splittingModule A uA ⟶ Rep.res f (Rep.splittingModule B uB)`

from an explicit 1-cochain `β : H → B` cobounding `φ ∘ c_A - c_B ∘ (f × f)`. It also records the
exact connecting-homomorphism normalization `δ(δ(1)) = u` for the spliced augmentation and
splitting-module sequences.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace Lib.BrumerStark.RitterWeiss

section Functoriality

variable {k H G : Type u} [CommRing k] [Group H] [Group G]

/-- The `H`-equivariant morphism `k[H] ⟶ Res_f(k[G])` induced by `f : H →* G`. -/
def leftRegularMap (f : H →* G) :
    Rep.leftRegular k H ⟶ Rep.res f (Rep.leftRegular k G) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (MonoidAlgebra.mapDomainAlgHom k k f).toLinearMap
    fun h x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | single g r =>
        simp [Representation.ofMulAction_single, MonoidAlgebra.mapDomain_single]

/-- The `H`-equivariant morphism `I_H ⟶ Res_f(I_G)` induced by `f : H →* G`. -/
def augIdealMap (f : H →* G) :
    Rep.augmentationIdeal k H ⟶ Rep.res f (Rep.augmentationIdeal k G) :=
  have hS : ((ShortComplex.mk (Rep.augmentationι k G) (Rep.augmentation k G)
      (Rep.augmentationι_comp_augmentation k G)).map (Rep.resFunctor f)).ShortExact := by
    simpa [Rep.augmentationSES_def] using Rep.augmentationSES_res_shortExact k G f
  haveI : Mono ((ShortComplex.mk (Rep.augmentationι k G) (Rep.augmentation k G)
      (Rep.augmentationι_comp_augmentation k G)).map (Rep.resFunctor f)).f := hS.mono_f
  hS.exact.lift (Rep.augmentationι k H ≫ leftRegularMap (k := k) f) (by
    ext x
    change (Rep.augmentation k G).hom
      (MonoidAlgebra.mapDomain f ((Rep.augmentationι k H).hom x)) = 0
    have haug (y : MonoidAlgebra k H) :
        MonoidAlgebra.augmentation k G (MonoidAlgebra.mapDomain f y) =
          MonoidAlgebra.augmentation k H y := by
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, ha, hb]
      | single g r => simp [MonoidAlgebra.mapDomain_single]
    rw [Rep.augmentation_hom_apply, haug, ← Rep.augmentation_hom_apply]
    exact Rep.augmentationι_comp_augmentation_apply k H x)

@[reassoc (attr := simp)]
theorem augIdealMap_comp_augmentationι (f : H →* G) :
    augIdealMap (k := k) f ≫ (Rep.resFunctor f).map (Rep.augmentationι k G) =
      Rep.augmentationι k H ≫ leftRegularMap (k := k) f := by
  have hS : ((ShortComplex.mk (Rep.augmentationι k G) (Rep.augmentation k G)
      (Rep.augmentationι_comp_augmentation k G)).map (Rep.resFunctor f)).ShortExact := by
    simpa [Rep.augmentationSES_def] using Rep.augmentationSES_res_shortExact k G f
  have : Mono ((ShortComplex.mk (Rep.augmentationι k G) (Rep.augmentation k G)
      (Rep.augmentationι_comp_augmentation k G)).map (Rep.resFunctor f)).f := hS.mono_f
  exact hS.exact.lift_f _ _

@[simp]
theorem augIdealMap_singleSub (f : H →* G) (a : k) (h : H) :
    (augIdealMap (k := k) f).hom (TauCeti.AugmentationIdeal.singleSub k H a h) =
      TauCeti.AugmentationIdeal.singleSub k G a (f h) := by
  apply TauCeti.AugmentationIdeal.augmentationι_injective k G
  have hcomp := congrArg (fun m ↦ m.hom (TauCeti.AugmentationIdeal.singleSub k H a h))
    (augIdealMap_comp_augmentationι (k := k) f)
  change (Rep.augmentationι k G).hom ((augIdealMap (k := k) f).hom _) =
    (leftRegularMap (k := k) f).hom ((Rep.augmentationι k H).hom _) at hcomp
  rw [hcomp, TauCeti.AugmentationIdeal.ι_singleSub, TauCeti.AugmentationIdeal.ι_singleSub]
  change (MonoidAlgebra.mapDomainAlgHom k k f)
      (MonoidAlgebra.single h a - MonoidAlgebra.single 1 a) = _
  rw [map_sub, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]

/-- Witness that a 1-cochain `β : H → B` cobounds the difference between `φ ∘ c_A` and
`c_B ∘ (f × f)` for the chosen 2-cocycle representatives of `uA` and `uB`. -/
def SplittingCochainWitness (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (β : H → B) : Prop :=
  ∀ g h : H,
    φ.hom (Rep.h2Representative A uA (g, h)) - Rep.h2Representative B uB (f g, f h) =
      B.ρ (f g) (β h) - β (g * h) + β g

/-- Compatible degree-two classes admit a 1-cochain coboundary witness. -/
theorem exists_splittingCochainWitness (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (hu : groupCohomology.map (MonoidHom.id H) φ 2 uA =
      groupCohomology.map f (𝟙 (Rep.res f B)) 2 uB) :
    ∃ β : H → B, SplittingCochainWitness f φ uA uB β := by
  rw [← Rep.H2π_h2Representative A uA, ← Rep.H2π_h2Representative B uB,
    groupCohomology.H2π_comp_map_apply, groupCohomology.H2π_comp_map_apply,
    groupCohomology.H2π_eq_iff] at hu
  rcases hu with ⟨β, hβ⟩
  exact ⟨β, fun g h ↦ (congr_fun hβ (g, h)).symm⟩

/-- Linear correction `I_H →ₗ[k] B` pairing coefficients with a 1-cochain `β : H → B`. -/
def cochainPairing {B : Rep k G} (β : H → B) :
    (Rep.augmentationIdeal k H).V →ₗ[k] B.V :=
  let L : (H →₀ k) →ₗ[k] B.V :=
    Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k B.V (β h)
  let coeffs : (Rep.augmentationIdeal k H).V →ₗ[k] (H →₀ k) :=
    { toFun := fun x ↦ ((Rep.augmentationι k H).hom x).coeff
      map_add' := by simp
      map_smul' := by simp }
  L.comp coeffs

/-- The underlying `k`-linear map `A(uA) →ₗ[k] B(uB)` built from `(f, φ, β)`. -/
def splittingModuleMapLinear (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (β : H → B) :
    (Rep.splittingModule A uA).V →ₗ[k] (Rep.res f (Rep.splittingModule B uB)).V :=
  (Rep.splittingModuleEquiv B uB).symm.toLinearMap ∘ₗ
    LinearMap.prod
      ((augIdealMap (k := k) f).hom.toLinearMap ∘ₗ LinearMap.fst k _ _)
      (φ.hom.toLinearMap ∘ₗ LinearMap.snd k _ _ +
        cochainPairing (k := k) (H := H) (G := G) (B := B) β ∘ₗ LinearMap.fst k _ _) ∘ₗ
    (Rep.splittingModuleEquiv A uA).toLinearMap

private theorem coeff_augIdealMap {f : H →* G} (y : Rep.augmentationIdeal k H) :
    ((Rep.augmentationι k G).hom ((augIdealMap (k := k) f).hom y)).coeff =
      Finsupp.mapDomain f ((Rep.augmentationι k H).hom y).coeff := by
  have hcomp := congrArg (fun m ↦ m.hom y) (augIdealMap_comp_augmentationι (k := k) f)
  exact congrArg MonoidAlgebra.coeff hcomp

/-- Equivariance of `splittingModuleMapLinear` under `SplittingCochainWitness`. -/
theorem splittingModuleMapLinear_comm (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (β : H → B) (hβ : SplittingCochainWitness f φ uA uB β) (g : H)
    (x : Rep.splittingModule A uA) :
    splittingModuleMapLinear f φ uA uB β ((Rep.splittingModule A uA).ρ g x) =
      (Rep.res f (Rep.splittingModule B uB)).ρ g (splittingModuleMapLinear f φ uA uB β x) := by
  apply (Rep.splittingModuleEquiv B uB).injective
  change Rep.splittingModuleEquiv B uB (splittingModuleMapLinear f φ uA uB β _) =
    Rep.splittingModuleEquiv B uB ((Rep.splittingModule B uB).ρ (f g) _)
  rw [Rep.splittingModuleEquiv_ρ_apply]
  simp only [splittingModuleMapLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.add_apply, Rep.splittingModuleEquiv_ρ_apply, Function.prod,
    Representation.IntertwiningMap.coe_toLinearMap]
  set y := (Rep.splittingModuleEquiv A uA x).1
  set a := (Rep.splittingModuleEquiv A uA x).2
  apply Prod.ext
  · exact Rep.hom_comm_apply (augIdealMap (k := k) f) g y
  · dsimp only
    rw [map_add, Rep.hom_comm_apply φ g a]
    have htwist :
        φ.hom (Rep.splittingTwist A uA g y) -
          Rep.splittingTwist B uB (f g) ((augIdealMap (k := k) f).hom y) =
          B.ρ (f g) (cochainPairing (k := k) (H := H) (G := G) (B := B) β y) -
            cochainPairing (k := k) (H := H) (G := G) (B := B) β
              ((Rep.augmentationIdeal k H).ρ g y) := by
      have hcoeff : ((Rep.augmentationι k H).hom ((Rep.augmentationIdeal k H).ρ g y)).coeff =
          Finsupp.equivMapDomain (Equiv.mulLeft g) ((Rep.augmentationι k H).hom y).coeff := by
        ext h; rw [Rep.hom_comm_apply]; simp [Finsupp.equivMapDomain_apply, Representation.coeff_ofMulAction]
      rw [Rep.splittingTwist_apply, Rep.splittingTwist_apply, coeff_augIdealMap,
        Finsupp.sum_mapDomain_index (by intro; simp) (by intro _ _ _; rw [add_smul])]
      change _ = B.ρ (f g) (((Rep.augmentationι k H).hom y).coeff.sum fun h a ↦ a • β h) -
        ((Rep.augmentationι k H).hom ((Rep.augmentationIdeal k H).ρ g y)).coeff.sum fun h a ↦ a • β h
      rw [hcoeff, Finsupp.sum_equivMapDomain, map_finsuppSum, ← Finsupp.sum_sub]
      trans ((Rep.augmentationι k H).hom y).coeff.sum fun h r ↦
          r • (B.ρ (f g) (β h) - β (g * h) + β g)
      · exact Finsupp.sum_congr fun h _ ↦ by rw [map_smul, ← smul_sub, hβ g h]
      · simp only [smul_add, smul_sub, Finsupp.sum_add, Finsupp.sum_sub, map_finsuppSum, map_smul]
        have hconst : ((Rep.augmentationι k H).hom y).coeff.sum (fun _ r ↦ r • β g) = 0 := by
          rw [Finsupp.sum, ← Finset.sum_smul]
          have hc := TauCeti.AugmentationIdeal.sum_coeff_augmentationι k H y
          rw [Finsupp.sum] at hc; rw [hc, zero_smul]
        rw [hconst, add_zero]; rfl
    have htwist' := sub_eq_sub_iff_add_eq_add.1 htwist
    have hres_φ : (Rep.res f B).ρ g (φ.hom a) = B.ρ (f g) (φ.hom a) := rfl
    rw [hres_φ, add_assoc, htwist', ← add_assoc, ← map_add]

/-- The `H`-equivariant morphism of splitting modules `A(uA) ⟶ Res_f(B(uB))` determined by a
1-cochain coboundary witness `hβ`. -/
def splittingModuleMap (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (β : H → B) (hβ : SplittingCochainWitness f φ uA uB β) :
    Rep.splittingModule A uA ⟶ Rep.res f (Rep.splittingModule B uB) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (splittingModuleMapLinear f φ uA uB β)
    (splittingModuleMapLinear_comm f φ uA uB β hβ)

@[reassoc (attr := simp)]
theorem splittingModuleIncl_comp_splittingModuleMap (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (β : H → B) (hβ : SplittingCochainWitness f φ uA uB β) :
    Rep.splittingModuleIncl A uA ≫ splittingModuleMap f φ uA uB β hβ =
      φ ≫ (Rep.resFunctor f).map (Rep.splittingModuleIncl B uB) := by
  ext a
  apply (Rep.splittingModuleEquiv B uB).injective
  simp [splittingModuleMap, splittingModuleMapLinear]

@[reassoc (attr := simp)]
theorem splittingModuleMap_comp_splittingModuleProj (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (β : H → B) (hβ : SplittingCochainWitness f φ uA uB β) :
    splittingModuleMap f φ uA uB β hβ ≫ (Rep.resFunctor f).map (Rep.splittingModuleProj B uB) =
      Rep.splittingModuleProj A uA ≫ augIdealMap (k := k) f := by
  ext x
  simp [splittingModuleMap, splittingModuleMapLinear]

/-- Existence of a commuting morphism `A(uA) ⟶ Res_f(B(uB))` whenever `φ_*(uA) = res_f(uB)`. -/
theorem exists_splittingModuleMap (f : H →* G) {A : Rep k H} {B : Rep k G}
    (φ : A ⟶ Rep.res f B) (uA : groupCohomology A 2) (uB : groupCohomology B 2)
    (hu : groupCohomology.map (MonoidHom.id H) φ 2 uA =
      groupCohomology.map f (𝟙 (Rep.res f B)) 2 uB) :
    ∃ ψ : Rep.splittingModule A uA ⟶ Rep.res f (Rep.splittingModule B uB),
      Rep.splittingModuleIncl A uA ≫ ψ =
        φ ≫ (Rep.resFunctor f).map (Rep.splittingModuleIncl B uB) ∧
      ψ ≫ (Rep.resFunctor f).map (Rep.splittingModuleProj B uB) =
        Rep.splittingModuleProj A uA ≫ augIdealMap (k := k) f := by
  obtain ⟨β, hβ⟩ := exists_splittingCochainWitness f φ uA uB hu
  exact ⟨splittingModuleMap f φ uA uB β hβ,
    splittingModuleIncl_comp_splittingModuleMap f φ uA uB β hβ,
    splittingModuleMap_comp_splittingModuleProj f φ uA uB β hβ⟩

end Functoriality

section ConnectingMap

variable {G : Type} [Group G] [Fintype G]

private def splittingCochain {k G : Type} [CommRing k] [Group G] (A : Rep k G)
    (u : groupCohomology A 2) (g : G) : Rep.splittingModule A u :=
  Rep.splittingModuleMk A u (TauCeti.AugmentationIdeal.singleSub k G 1 g)
    (A.ρ g (Rep.h2Representative A u (1, 1)))

private theorem splittingCochain_coboundary {k G : Type} [CommRing k] [Group G] (A : Rep k G)
    (u : groupCohomology A 2) (g h : G) :
    (Rep.splittingModule A u).ρ g (splittingCochain A u h) -
        splittingCochain A u (g * h) + splittingCochain A u g =
      Rep.splittingModuleIncl A u (Rep.h2Representative A u (g, h)) := by
  apply (Rep.splittingModuleEquiv A u).injective
  simp only [map_add, map_sub, Rep.splittingModuleEquiv_ρ_apply, splittingCochain,
    Rep.splittingModuleEquiv_mk, Rep.splittingModuleEquiv_incl_apply]
  apply Prod.ext
  · rw [Prod.fst_add, Prod.fst_sub, TauCeti.AugmentationIdeal.ρ_singleSub]; abel_nf; simp
  · simp only [Prod.snd_sub, Prod.snd_add, map_mul, mul_apply_eq_comp,
      add_sub_cancel_left, Rep.splittingTwist_apply]
    rw [TauCeti.AugmentationIdeal.ι_singleSub]
    simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _),
      Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp
    have hone : Rep.h2Representative A u (g, 1) = A.ρ g (Rep.h2Representative A u (1, 1)) := by
      simpa [add_comm] using (groupCohomology.mem_cocycles₂_iff (Rep.h2Representative A u)).mp
        (Rep.h2Representative A u).property g 1 1
    simp [hone]

private theorem tateComplex_d01_inv {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (v : M) :
    (groupCohomology.cochainsIso₁ M).hom ((tateComplex M).d 0 1 ((groupCohomology.cochainsIso₀ M).inv v)) =
      groupCohomology.d₀₁ M v := by
  rw [show (tateComplex M).d 0 1 ((groupCohomology.cochainsIso₀ M).inv v) =
      (groupCohomology.cochainsIso₁ M).inv (groupCohomology.d₀₁ M v) from
      ConcreteCategory.congr_hom (groupCohomology.eq_d₀₁_comp_inv M) v,
    (groupCohomology.cochainsIso₁ M).inv_hom_id_apply]

private theorem tateComplex_map1_inv {G : Type} [Group G] [Fintype G] {A B : Rep ℤ G}
    (φ : A ⟶ B) (v : G → A) :
    (groupCohomology.cochainsIso₁ B).hom (((tateComplex.map φ).f 1) ((groupCohomology.cochainsIso₁ A).inv v)) =
      fun g ↦ φ.hom (v g) := by
  rw [show (groupCohomology.cochainsIso₁ B).hom (((tateComplex.map φ).f 1) ((groupCohomology.cochainsIso₁ A).inv v)) =
    groupCohomology.cochainsMap₁ (MonoidHom.id G) φ ((groupCohomology.cochainsIso₁ A).hom _) from
    ConcreteCategory.congr_hom (groupCohomology.cochainsMap_f_1_comp_cochainsIso₁ (MonoidHom.id G) φ) _,
    (groupCohomology.cochainsIso₁ A).inv_hom_id_apply]; rfl

/-- **Exact connecting-map normalization `δ(δ(1)) = u`** for the spliced augmentation sequence
`0 → I_G → ℤ[G] → ℤ → 0` and splitting-module sequence `0 → A → A(u) → I_G → 0`. -/
theorem splittingModule_δ_δ_one (A : Rep ℤ G) (u : groupCohomology A 2) :
    let hSpl : (ShortComplex.mk (Rep.splittingModuleIncl A u) (Rep.splittingModuleProj A u)
      (Rep.splittingModuleIncl_comp_splittingModuleProj A u)).ShortExact := by
      simpa [Rep.splittingModuleSES_def] using Rep.splittingModuleSES_shortExact A u
    let hAug : (ShortComplex.mk (Rep.augmentationι ℤ G) (Rep.augmentation ℤ G)
      (Rep.augmentationι_comp_augmentation ℤ G)).ShortExact := by
      simpa [Rep.augmentationSES_def] using Rep.augmentationSES_shortExact ℤ G
    _root_.TateCohomology.δ hSpl 1
      (_root_.TateCohomology.δ hAug 0
        (TauCeti.TateCohomology.H0π (Rep.trivial ℤ G ℤ) ⟨(1 : ℤ), fun _ ↦ rfl⟩)) =
      ((_root_.TateCohomology.isoGroupCohomology 2).app A).inv u := by
  intro hSpl hAug
  let one : (Rep.trivial ℤ G ℤ).ρ.invariants := ⟨(1 : ℤ), fun _ ↦ rfl⟩
  let x₃ : (tateComplex (Rep.trivial ℤ G ℤ)).X 0 := (groupCohomology.cochainsIso₀ _).inv (1 : ℤ)
  have hx₃ : (tateComplex (Rep.trivial ℤ G ℤ)).d 0 1 x₃ = 0 := by
    change ((groupCohomology.cochainsIso₀ (Rep.trivial ℤ G ℤ)).inv ≫ (groupCohomology.inhomogeneousCochains _).d 0 1) (1 : ℤ) = 0
    rw [groupCohomology.eq_d₀₁_comp_inv]; simp
  let x₂ : (tateComplex (Rep.leftRegular ℤ G)).X 0 := (groupCohomology.cochainsIso₀ _).inv (MonoidAlgebra.single (1 : G) (1 : ℤ))
  have hx₂ : ((tateComplex.map (Rep.augmentation ℤ G)).f 0) x₂ = x₃ := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.cochainsIso₀ _).hom).1 inferInstance
    rw [show (groupCohomology.cochainsIso₀ (Rep.trivial ℤ G ℤ)).hom (((tateComplex.map (Rep.augmentation ℤ G)).f 0) x₂) =
        (Rep.augmentation ℤ G).hom ((groupCohomology.cochainsIso₀ (Rep.leftRegular ℤ G)).hom x₂) from
        ConcreteCategory.congr_hom (groupCohomology.cochainsMap_f_0_comp_cochainsIso₀ (MonoidHom.id G) (Rep.augmentation ℤ G)) x₂]
    simp [x₂, x₃]
  let z₁ : G → Rep.augmentationIdeal ℤ G := fun g ↦ TauCeti.AugmentationIdeal.singleSub ℤ G 1 g
  let x₁ : (tateComplex (Rep.augmentationIdeal ℤ G)).X 1 := (groupCohomology.cochainsIso₁ _).inv z₁
  have hx₁ : ((tateComplex.map (Rep.augmentationι ℤ G)).f 1) x₁ = (tateComplex (Rep.leftRegular ℤ G)).d 0 1 x₂ := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.cochainsIso₁ _).hom).1 inferInstance
    rw [tateComplex_map1_inv, tateComplex_d01_inv]
    funext g; dsimp only [z₁]; rw [TauCeti.AugmentationIdeal.ι_singleSub, groupCohomology.d₀₁_hom_apply]
    simp [Representation.ofMulAction_single]
  have hcyc0 : (tateComplex (Rep.trivial ℤ G ℤ)).cyclesMk x₃ 1 (by simp) hx₃ =
      (TauCeti.TateCohomology.H0CyclesIso (Rep.trivial ℤ G ℤ)).inv one := by
    apply_fun (forget₂ (ModuleCat ℤ) Ab).map ((tateComplex (Rep.trivial ℤ G ℤ)).iCycles 0) using
      (AddCommGrpCat.mono_iff_injective _).1 <| (forget₂ _ _).map_mono _
    erw [HomologicalComplex.i_cyclesMk]
    exact (ConcreteCategory.congr_hom (TauCeti.TateCohomology.H0CyclesIso_inv_comp_iCycles (Rep.trivial ℤ G ℤ)) one).symm
  have hx₁' : (tateComplex (Rep.augmentationIdeal ℤ G)).d 1 2 x₁ = 0 :=
    (_root_.TateCohomology.map_tateComplexFunctor_shortExact hAug).d_eq_zero_of_f_eq_d_apply 0 1 x₂ x₁ hx₁ 2
  have hδ1' : _root_.TateCohomology.δ hAug 0 (TauCeti.TateCohomology.H0π (Rep.trivial ℤ G ℤ) one) =
      (tateComplex (Rep.augmentationIdeal ℤ G)).homologyπ 1 ((tateComplex (Rep.augmentationIdeal ℤ G)).cyclesMk x₁ 2 (by simp) hx₁') := by
    rw [show TauCeti.TateCohomology.H0π (Rep.trivial ℤ G ℤ) one =
        (tateComplex (Rep.trivial ℤ G ℤ)).homologyπ 0 ((tateComplex (Rep.trivial ℤ G ℤ)).cyclesMk x₃ 1 (by simp) hx₃) from by
      rw [hcyc0]; exact ConcreteCategory.congr_hom (TauCeti.TateCohomology.H0π_eq_H0CyclesIso_inv_comp_homologyπ (Rep.trivial ℤ G ℤ)) one]
    exact (_root_.TateCohomology.map_tateComplexFunctor_shortExact hAug).δ_apply 0 1 (by simp) x₃ hx₃ x₂ hx₂ x₁ hx₁ 2 (by simp)
  let y₂ : (tateComplex (Rep.splittingModule A u)).X 1 := (groupCohomology.cochainsIso₁ _).inv (splittingCochain A u)
  have hy₂ : ((tateComplex.map (Rep.splittingModuleProj A u)).f 1) y₂ = x₁ := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.cochainsIso₁ _).hom).1 inferInstance
    rw [tateComplex_map1_inv]; simp only [x₁, (groupCohomology.cochainsIso₁ _).inv_hom_id_apply]
    funext g; simp [z₁, splittingCochain]
  let c := Rep.h2Representative A u
  let y₁ : (tateComplex A).X 2 := (groupCohomology.cochainsIso₂ A).inv c
  have hy₁ : ((tateComplex.map (Rep.splittingModuleIncl A u)).f 2) y₁ = (tateComplex (Rep.splittingModule A u)).d 1 2 y₂ := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.cochainsIso₂ _).hom).1 inferInstance
    rw [show (groupCohomology.cochainsIso₂ (Rep.splittingModule A u)).hom (((tateComplex.map (Rep.splittingModuleIncl A u)).f 2) y₁) =
        groupCohomology.cochainsMap₂ (MonoidHom.id G) (Rep.splittingModuleIncl A u) ((groupCohomology.cochainsIso₂ A).hom y₁) from
        ConcreteCategory.congr_hom (groupCohomology.cochainsMap_f_2_comp_cochainsIso₂ (MonoidHom.id G) _) y₁,
      show (tateComplex (Rep.splittingModule A u)).d 1 2 y₂ = (groupCohomology.cochainsIso₂ (Rep.splittingModule A u)).inv
        (groupCohomology.d₁₂ (Rep.splittingModule A u) (splittingCochain A u)) from
        ConcreteCategory.congr_hom (groupCohomology.eq_d₁₂_comp_inv _) (splittingCochain A u),
      (groupCohomology.cochainsIso₂ A).inv_hom_id_apply, (groupCohomology.cochainsIso₂ _).inv_hom_id_apply]
    funext g; exact (splittingCochain_coboundary A u g.1 g.2).symm
  have hδ2 := (_root_.TateCohomology.map_tateComplexFunctor_shortExact hSpl).δ_apply 1 2 (by simp) x₁ hx₁' y₂ hy₂ y₁ hy₁ 3 (by simp)
  rw [hδ1']; refine hδ2.trans ?_
  conv_rhs => rw [← Rep.H2π_h2Representative A u]
  change (tateComplex A).homologyπ 2 ((tateComplex A).cyclesMk y₁ 3 (by simp) _) =
    ((tateComplexConnectData A).homologyIsoPos 2 2 rfl).inv (groupCohomology.H2π A c)
  rw [groupCohomology.H2π, ModuleCat.comp_apply, ← groupCohomology.cocyclesMk₂_eq A c]
  have hy₁' : (groupCohomology.inhomogeneousCochains A).d 2 3 y₁ = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, groupCohomology.eq_d₂₃_comp_inv,
      ModuleCat.hom_comp, LinearMap.comp_apply, groupCohomology.cocycles₂.d₂₃_apply c, map_zero]
  let cyc := (groupCohomology.inhomogeneousCochains A).cyclesMk y₁ 3 (by simp) hy₁'
  let rIso := (tateComplex A).restrictionCyclesIso (ComplexShape.embeddingUpIntGE 0) 2 3 (by simp)
    (j' := (2 : ℤ)) (k' := (2 : ℤ) + 1) (by simp) (by simp) (by simp)
  have hπ_app := ConcreteCategory.congr_hom (show (groupCohomology.inhomogeneousCochains A).homologyπ 2 ≫
      ((tateComplexConnectData A).homologyIsoPos 2 2 rfl).inv =
    HomologicalComplex.cyclesMap (tateComplexConnectData A).restrictionGEIso.inv 2 ≫ rIso.hom ≫ (tateComplex A).homologyπ 2 by
      dsimp only [CochainComplex.ConnectData.homologyIsoPos]
      rw [Iso.trans_inv, Iso.symm_inv, HomologicalComplex.homologyMapIso_inv,
        HomologicalComplex.homologyπ_naturality_assoc, HomologicalComplex.homologyπ_restrictionHomologyIso_hom]) cyc
  simp only [ModuleCat.comp_apply] at hπ_app
  refine Eq.trans ?_ hπ_app.symm; congr 1
  apply (ModuleCat.mono_iff_injective ((tateComplex A).iCycles 2)).1 inferInstance
  have hi_app := ConcreteCategory.congr_hom (show HomologicalComplex.cyclesMap (tateComplexConnectData A).restrictionGEIso.inv 2 ≫
      rIso.hom ≫ (tateComplex A).iCycles 2 = (groupCohomology.inhomogeneousCochains A).iCycles 2 by
      rw [HomologicalComplex.restrictionCyclesIso_hom_iCycles, HomologicalComplex.cyclesMap_i_assoc,
        CochainComplex.ConnectData.restrictionGEIso_inv_f, Iso.inv_hom_id, Category.comp_id]) cyc
  simp only [ModuleCat.comp_apply] at hi_app
  exact (HomologicalComplex.i_cyclesMk (C := ModuleCat ℤ) (tateComplex A) (i := (2 : ℤ)) y₁ 3 (by simp) _).trans
    ((HomologicalComplex.i_cyclesMk (C := ModuleCat ℤ) (groupCohomology.inhomogeneousCochains A) (i := 2) y₁ 3 (by simp) hy₁').symm.trans hi_app.symm)

end ConnectingMap

end Lib.BrumerStark.RitterWeiss
