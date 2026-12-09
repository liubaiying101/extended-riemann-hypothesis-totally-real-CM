module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-! # Complete-DVR Formal Functions for `H^0` and Unconditional Special-Fiber Connectedness -/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory ComplexShape IsLocalRing
  Limits MonoidalCategory Opposite Over TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.CategoryTheory
open scoped ChangeOfRings TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

private lemma appTop_res {X₁ X₂ : Scheme.{0}} (f : X₁ ⟶ X₂) (U₂ : X₂.Opens) (U₁ : X₁.Opens) (h : U₁ ≤ f ⁻¹ᵁ U₂) (s : Γ(X₂, ⊤)) :
    X₁.presheaf.map U₁.leTop.op (f.appTop s) = f.appLE U₂ U₁ h (X₂.presheaf.map U₂.leTop.op s) := by
  rw [Scheme.Hom.appLE, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, f.naturality_assoc U₂.leTop.op, ← Functor.map_comp]; rfl

abbrev IsBaseChangeSq {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y Y' : Scheme.{0}} [Y.Over (Spec (.of O))] [Y'.Over (Spec (.of R'))] (g : Y' ⟶ Y) : Prop :=
  IsPullback g (Y' ↘ Spec (.of R')) (Y ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom (algebraMap O R')))

/-! ### 1. Clopen idempotent tower on nilpotent thickenings `Y_k = Y ×_O Spec (O / 𝔪^k)` -/
section IdempotentTower
variable (O : Type) [CommRing O] [IsLocalRing O] {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O))

abbrev thickRing (k : ℕ) := O ⧸ maximalIdeal O ^ k
abbrev thickProj (k : ℕ) : O →+* thickRing O k := Ideal.Quotient.mk (maximalIdeal O ^ k)
abbrev thickTrans (k : ℕ) : thickRing O (k + 1) →+* thickRing O k := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal O) (Nat.le_succ k))
abbrev thickToRes (k : ℕ) (hk : 1 ≤ k) : thickRing O k →+* ResidueField O := Ideal.Quotient.factor (by simpa only [pow_one] using Ideal.pow_le_pow_right (I := maximalIdeal O) hk)
abbrev thickScheme (k : ℕ) : Scheme.{0} := pullback toBase (Spec.map (CommRingCat.ofHom (thickProj O k)))
abbrev thickToY (k : ℕ) : thickScheme O toBase k ⟶ Y := pullback.fst _ _
abbrev thickToSpec (k : ℕ) : thickScheme O toBase k ⟶ Spec (.of (thickRing O k)) := pullback.snd _ _
def thickStep (k : ℕ) : thickScheme O toBase k ⟶ thickScheme O toBase (k + 1) :=
  pullback.lift (thickToY O toBase k) (thickToSpec O toBase k ≫ Spec.map (CommRingCat.ofHom (thickTrans O k))) <| by rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact pullback.condition
def sfToThick (k : ℕ) (hk : 1 ≤ k) : (specialFiber O toBase).left ⟶ thickScheme O toBase k :=
  pullback.lift (specialFiberι O toBase) ((specialFiber O toBase).hom ≫ Spec.map (CommRingCat.ofHom (thickToRes O k hk))) <| by rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; exact specialFiberι_toBase O toBase
private lemma isClosedImmersion_thickToY (k : ℕ) : IsClosedImmersion (thickToY O toBase k) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)

private lemma bijective_and_isOpenMap_sfToThick (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (sfToThick O toBase k hk).base ∧ IsOpenMap (sfToThick O toBase k hk).base := by
  have := isClosedImmersion_thickToY O toBase k; have := isClosedImmersion_specialFiberι O toBase
  have hcl : IsClosedImmersion (sfToThick O toBase k hk) := by
    have : IsClosedImmersion (sfToThick O toBase k hk ≫ thickToY O toBase k) := by rw [show sfToThick O toBase k hk ≫ thickToY O toBase k = specialFiberι O toBase from pullback.lift_fst _ _ _]; infer_instance
    exact .of_comp_isClosedImmersion _ (thickToY O toBase k)
  have hsurj : Function.Surjective (sfToThick O toBase k hk).base := fun y ↦ by
    have hy : toBase (thickToY O toBase k y) = closedPoint O := by
      have hc := congrArg (fun f : thickScheme O toBase k ⟶ Spec (.of O) ↦ f y) pullback.condition; simp only [Scheme.Hom.comp_apply] at hc; rw [hc]; refine PrimeSpectrum.ext ?_
      have hle : maximalIdeal O ^ k ≤ (Spec.map (CommRingCat.ofHom (thickProj O k)) (thickToSpec O toBase k y)).asIdeal := fun r hr ↦ by
        change thickProj O k r ∈ (thickToSpec O toBase k y).asIdeal; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]; exact zero_mem _
      exact ((maximalIdeal.isMaximal O).eq_of_le (PrimeSpectrum.isPrime _).ne_top (@Ideal.IsPrime.le_of_pow_le _ _ _ _ (PrimeSpectrum.isPrime _) _ hle)).symm
    obtain ⟨x, hx⟩ := show thickToY O toBase k y ∈ Set.range (specialFiberι O toBase) by rw [range_specialFiberι]; exact hy
    exact ⟨x, (thickToY O toBase k).isClosedEmbedding.injective <| by rw [← Scheme.Hom.comp_apply, show sfToThick O toBase k hk ≫ thickToY O toBase k = specialFiberι O toBase from pullback.lift_fst _ _ _, hx]⟩
  have hbij : Function.Bijective (sfToThick O toBase k hk).base := ⟨hcl.isClosedEmbedding.injective, hsurj⟩
  refine ⟨hbij, fun U hU ↦ ?_⟩
  rw [show (sfToThick O toBase k hk).base '' U = ((sfToThick O toBase k hk).base '' Uᶜ)ᶜ by rw [Set.image_compl_eq hbij, compl_compl]]
  exact (hcl.isClosedEmbedding.isClosedMap _ hU.isClosed_compl).isOpen_compl

theorem exists_idempotent_tower (e₀ : Γ((specialFiber O toBase).left, ⊤)) (he₀ : e₀ * e₀ = e₀) :
    ∃ e : ∀ k : ℕ, Γ(thickScheme O toBase k, ⊤), (∀ k, e k * e k = e k) ∧
      (∀ k, (thickStep O toBase k).appTop (e (k + 1)) = e k) ∧ (sfToThick O toBase 1 le_rfl).appTop (e 1) = e₀ := by
  let S := (specialFiber O toBase).left; let V := S.basicOpen e₀; let W := S.basicOpen (1 - e₀)
  have he_prod : e₀ * (1 - e₀) = 0 := by rw [mul_sub, mul_one, he₀, sub_self]
  have hVW_disj : Disjoint V W := by rw [disjoint_iff]; change S.basicOpen e₀ ⊓ S.basicOpen (1 - e₀) = ⊥; rw [← Scheme.basicOpen_mul, he_prod, Scheme.basicOpen_zero]
  have hVW_sup : V ⊔ W = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    by_contra h; simp only [Opens.mem_sup, not_or] at h
    have h1 : S.presheaf.germ ⊤ x trivial e₀ ∈ maximalIdeal (S.presheaf.stalk x) := (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ h.1 ((Scheme.mem_basicOpen_top S e₀ x).mpr hu))
    have h2 : S.presheaf.germ ⊤ x trivial (1 - e₀) ∈ maximalIdeal (S.presheaf.stalk x) := (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ h.2 ((Scheme.mem_basicOpen_top S (1 - e₀) x).mpr hu))
    have hsum := add_mem h1 h2; rw [← map_add, add_sub_cancel, map_one] at hsum; exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr hsum)
  have he₀V : S.presheaf.map V.leTop.op e₀ = 1 := by
    have hu : IsUnit (S.presheaf.map V.leTop.op e₀) := S.toRingedSpace.isUnit_res_basicOpen e₀
    exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp (by simpa only [map_mul, map_sub, map_one, map_zero] using congrArg (S.presheaf.map V.leTop.op) he_prod))).symm
  have he₀W : S.presheaf.map W.leTop.op e₀ = 0 := by
    have hu : IsUnit (S.presheaf.map W.leTop.op (1 - e₀)) := S.toRingedSpace.isUnit_res_basicOpen (1 - e₀)
    exact hu.mul_left_eq_zero.mp (by simpa only [map_mul, map_zero] using congrArg (S.presheaf.map W.leTop.op) he_prod)
  let img (k : ℕ) (hk : 1 ≤ k) (U : S.Opens) : (thickScheme O toBase k).Opens := ⟨(sfToThick O toBase k hk).base '' U, (bijective_and_isOpenMap_sfToThick O toBase k hk).2 _ U.isOpen⟩
  have hpre (k : ℕ) (hk : 1 ≤ k) (U : S.Opens) : sfToThick O toBase k hk ⁻¹ᵁ img k hk U = U := by
    ext x; exact ⟨fun ⟨_, hx', h⟩ ↦ (bijective_and_isOpenMap_sfToThick O toBase k hk).1.1 h ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hdisj (k : ℕ) (hk : 1 ≤ k) : Disjoint (img k hk V) (img k hk W) := by
    rw [disjoint_iff]; ext y; simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hEq⟩⟩; rw [(bijective_and_isOpenMap_sfToThick O toBase k hk).1.1 hEq] at hx₂; exact (hVW_disj.eq_bot ▸ (⟨hx₁, hx₂⟩ : x₁ ∈ V ⊓ W) : x₁ ∈ (⊥ : S.Opens))
  have hsup (k : ℕ) (hk : 1 ≤ k) : img k hk V ⊔ img k hk W = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := (bijective_and_isOpenMap_sfToThick O toBase k hk).1.2 y
    rcases Opens.mem_sup.mp (hVW_sup.symm ▸ trivial : x ∈ V ⊔ W) with hx | hx
    · exact Opens.mem_sup.mpr (Or.inl ⟨x, hx, rfl⟩)
    · exact Opens.mem_sup.mpr (Or.inr ⟨x, hx, rfl⟩)
  have huniq {Z : Scheme.{0}} (U₁ U₂ : Z.Opens) (hs : U₁ ⊔ U₂ = ⊤) (a b : Γ(Z, ⊤))
      (h1 : Z.presheaf.map U₁.leTop.op a = Z.presheaf.map U₁.leTop.op b) (h2 : Z.presheaf.map U₂.leTop.op a = Z.presheaf.map U₂.leTop.op b) : a = b :=
    Z.sheaf.eq_of_locally_eq' (fun i : Bool ↦ if i then U₁ else U₂) ⊤ (fun _ ↦ homOfLE le_top)
      (hs ▸ sup_le (le_iSup (fun i : Bool ↦ if i then U₁ else U₂) true) (le_iSup (fun i : Bool ↦ if i then U₁ else U₂) false)) a b fun i ↦ by cases i <;> assumption
  have hex_τ (k : ℕ) (hk : 1 ≤ k) := (thickScheme O toBase k).sheaf.exists_section_sup_of_disjoint (hdisj k hk) 1 0
  let e (k : ℕ) : Γ(thickScheme O toBase k, ⊤) := if hk : 1 ≤ k then (thickScheme O toBase k).presheaf.map (homOfLE (hsup k hk).ge).op (hex_τ k hk).choose else 0
  have heV (k : ℕ) (hk : 1 ≤ k) : (thickScheme O toBase k).presheaf.map (img k hk V).leTop.op (e k) = 1 := by simp only [e, hk, ↓reduceDIte, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; exact (hex_τ k hk).choose_spec.1
  have heW (k : ℕ) (hk : 1 ≤ k) : (thickScheme O toBase k).presheaf.map (img k hk W).leTop.op (e k) = 0 := by simp only [e, hk, ↓reduceDIte, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; exact (hex_τ k hk).choose_spec.2
  have hsub0 : Subsingleton Γ(thickScheme O toBase 0, ⊤) := by
    have : Subsingleton (thickRing O 0) := by rw [thickRing, pow_zero, Ideal.one_eq_top]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    have hempty : IsEmpty (thickScheme O toBase 0) := ⟨fun y ↦ (thickToSpec O toBase 0 y).isPrime.ne_top (Subsingleton.elim _ _)⟩
    exact ⟨fun a b ↦ (thickScheme O toBase 0).sheaf.eq_of_locally_eq' (fun i : Empty ↦ i.elim) ⊤ (fun i ↦ i.elim) (fun x _ ↦ (hempty.false x).elim) a b fun i ↦ i.elim⟩
  refine ⟨e, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · by_cases hk : 1 ≤ k
    · exact huniq _ _ (hsup k hk) _ _ (by rw [map_mul, heV k hk, mul_one]) (by rw [map_mul, heW k hk, mul_zero])
    · have : k = 0 := by omega
      subst this; exact Subsingleton.elim _ _
  · by_cases hk : 1 ≤ k
    · have hk1 : 1 ≤ k + 1 := by omega
      have hcomm : sfToThick O toBase k hk ≫ thickStep O toBase k = sfToThick O toBase (k + 1) hk1 := by
        have := isClosedImmersion_thickToY O toBase (k + 1)
        rw [← cancel_mono (thickToY O toBase (k + 1)), Category.assoc, show thickStep O toBase k ≫ thickToY O toBase (k + 1) = thickToY O toBase k from pullback.lift_fst _ _ _,
          show sfToThick O toBase k hk ≫ thickToY O toBase k = specialFiberι O toBase from pullback.lift_fst _ _ _, show sfToThick O toBase (k + 1) hk1 ≫ thickToY O toBase (k + 1) = specialFiberι O toBase from pullback.lift_fst _ _ _]
      have hst (U : S.Opens) : thickStep O toBase k ⁻¹ᵁ img (k + 1) hk1 U = img k hk U := by
        ext y; obtain ⟨x, rfl⟩ := (bijective_and_isOpenMap_sfToThick O toBase k hk).1.2 y
        exact (show x ∈ sfToThick O toBase k hk ⁻¹ᵁ (thickStep O toBase k ⁻¹ᵁ img (k + 1) hk1 U) ↔ x ∈ U by rw [← Scheme.Hom.comp_preimage, hcomm, hpre]).trans (show x ∈ U ↔ x ∈ sfToThick O toBase k hk ⁻¹ᵁ img k hk U by rw [hpre])
      exact huniq _ _ (hsup k hk) _ _ (by rw [heV k hk, appTop_res _ _ _ (hst V).ge, heV _ hk1, map_one]) (by rw [heW k hk, appTop_res _ _ _ (hst W).ge, heW _ hk1, map_zero])
    · have : k = 0 := by omega
      subst this; exact Subsingleton.elim _ _
  · exact huniq V W hVW_sup _ _ (by rw [he₀V, appTop_res _ _ V (hpre 1 le_rfl V).ge, heV 1 le_rfl, map_one]) (by rw [he₀W, appTop_res _ _ W (hpre 1 le_rfl W).ge, heW 1 le_rfl, map_zero])
end IdempotentTower

/-! ### 2. Functorial degree-0 cohomology comparison via a finite free presentation -/
section H0Comparison

private def subAddEquiv {A B σ τ : Type} [AddCommGroup A] [AddCommGroup B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] (e : A ≃+ B) {S : σ} {T : τ} (h : ∀ a, a ∈ S ↔ e a ∈ T) : S ≃+ T where
  toFun x := ⟨e x.1, (h x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (h _).mpr (by simp [e.apply_symm_apply])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add e _ _)

private lemma bijective_ker_of_quasiIsoAt_zero {R : Type} [CommRing R] {A B : CochainComplex (ModuleCat.{0} R) ℤ}
    [A.IsStrictlyGE 0] [B.IsStrictlyGE 0] (φ : A ⟶ B) [QuasiIsoAt φ 0] :
    Function.Bijective (LinearMap.restrict (φ.f 0).hom (p := LinearMap.ker (A.d 0 1).hom) (q := LinearMap.ker (B.d 0 1).hom)
      fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; have hc := ConcreteCategory.congr_hom (φ.comm 0 1) x; simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc; rw [hc, hx, map_zero]) := by
  let S₁ := A.sc' (-1) 0 1; let S₂ := B.sc' (-1) 0 1; let Φ : S₁ ⟶ S₂ := ShortComplex.homMk (φ.f (-1)) (φ.f 0) (φ.f 1) (φ.comm (-1) 0) (φ.comm 0 1)
  have : IsIso S₁.moduleCatLeftHomologyData.π := S₁.moduleCatLeftHomologyData.isIso_π ((A.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _)
  have : IsIso S₂.moduleCatLeftHomologyData.π := S₂.moduleCatLeftHomologyData.isIso_π ((B.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _)
  have : IsIso (ShortComplex.homologyMap Φ) := (ShortComplex.quasiIso_iff Φ).mp ((quasiIsoAt_iff' φ (-1) 0 1 (by simp) (by simp)).mp inferInstance)
  let hMap : S₁.moduleCatLeftHomologyData.K ⟶ S₂.moduleCatLeftHomologyData.K := S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap Φ ≫ S₂.moduleCatCyclesIso.hom
  have hcomm : hMap ≫ S₂.moduleCatLeftHomologyData.π = S₁.moduleCatLeftHomologyData.π ≫ S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap Φ ≫ S₂.moduleCatHomologyIso.hom := by
    have hπ₁ : S₁.moduleCatCyclesIso.inv ≫ S₁.homologyπ ≫ S₁.moduleCatHomologyIso.hom = S₁.moduleCatLeftHomologyData.π := by simp [ShortComplex.moduleCatCyclesIso, ShortComplex.moduleCatHomologyIso]
    have hπ₂ : S₂.moduleCatCyclesIso.hom ≫ S₂.moduleCatLeftHomologyData.π = S₂.homologyπ ≫ S₂.moduleCatHomologyIso.hom := by simp [ShortComplex.moduleCatCyclesIso, ShortComplex.moduleCatHomologyIso]
    dsimp only [hMap]; rw [Category.assoc, Category.assoc, hπ₂, ← ShortComplex.homologyπ_naturality_assoc Φ, ← hπ₁]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have : IsIso (hMap ≫ S₂.moduleCatLeftHomologyData.π) := by rw [hcomm]; infer_instance
  have : IsIso hMap := IsIso.of_isIso_comp_right hMap S₂.moduleCatLeftHomologyData.π
  have hbi : Function.Bijective hMap.hom := (ConcreteCategory.isIso_iff_bijective hMap).mp inferInstance
  have hEq (y : S₁.moduleCatLeftHomologyData.K) : (hMap.hom y).1 = (φ.f 0).hom y.1 := by
    have hi : hMap ≫ S₂.moduleCatLeftHomologyData.i = S₁.moduleCatLeftHomologyData.i ≫ Φ.τ₂ := by simp [hMap, ShortComplex.cyclesMap_i]
    simpa [ModuleCat.hom_comp, Φ] using ConcreteCategory.congr_hom hi y
  exact ⟨fun x y h ↦ hbi.1 (Subtype.ext (by rw [hEq, hEq]; exact congrArg Subtype.val h)),
    fun y ↦ let ⟨x, hx⟩ := hbi.2 y; ⟨x, Subtype.ext (by change (φ.f 0).hom x.1 = y.1; rw [← hEq]; exact congrArg Subtype.val hx)⟩⟩

def baseChangeLin {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R'] {m n : ℕ} (d : (Fin m → O) →ₗ[O] (Fin n → O)) : (Fin m → R') →ₗ[R'] (Fin n → R') where
  toFun v j := ∑ i : Fin m, v i * algebraMap O R' (d (Pi.single i 1) j)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem baseChangeLin_comp_map {O R₁ R₂ : Type} [CommRing O] [CommRing R₁] [CommRing R₂] [Algebra O R₁] [Algebra O R₂]
    {m n : ℕ} (d : (Fin m → O) →ₗ[O] (Fin n → O)) (h : R₁ →+* R₂) (hh : h.comp (algebraMap O R₁) = algebraMap O R₂) (v : Fin m → R₁) :
    baseChangeLin (R' := R₂) d (fun i ↦ h (v i)) = fun j ↦ h (baseChangeLin (R' := R₁) d v j) := by
  ext j; simp only [baseChangeLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← RingHom.comp_apply, hh]

private lemma exists_free_equiv_fin {O : Type} [CommRing O] [IsLocalRing O] (M : ModuleCat.{0} O) [Module.Finite O M] [Module.Projective O M] :
    ∃ m : ℕ, Nonempty (M ≃ₗ[O] (Fin m → O)) := by
  have : Module.Free O M := Module.free_of_flat_of_isLocalRing; let b := Module.Free.chooseBasis O M; have : Finite (Module.Free.ChooseBasisIndex O M) := Module.Finite.finite_basis b
  exact ⟨Nat.card _, ⟨b.repr.trans ((Finsupp.linearEquivFunOnFinite O O _).trans (LinearEquiv.funCongrLeft O O (Finite.equivFin _).symm))⟩⟩

private lemma flat_unit_stalk_of_flat_stalk {O : Type} [CommRing O] {Y : Scheme.{0}} [Y.Over (Spec (.of O))]
    (hflat : ∀ x : Y, Module.Flat O (Y.presheaf.stalk x)) (x : Y) : Module.Flat O ((𝟙_ Y.Modules).presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (Opens.mem_top x)
  have haux (xu : U) (h : Module.Flat O (Y.presheaf.stalk xu)) : Module.Flat O ((𝟙_ Y.Modules).presheaf.stalk xu) := by
    let : Algebra O Γ(Y, U) := ((Y.baseRingToStructurePresheaf O).app (op U)).hom.toAlgebra
    have := Y.isScalarTower_base_section_stalk O xu; have := (𝟙_ Y.Modules).isScalarTower_base_section_moduleStalk O xu
    exact Module.Flat.of_linearEquiv (((TensorProduct.AlgebraTensorModule.rid Γ(Y, U) (Y.presheaf.stalk xu) (Y.presheaf.stalk xu)).symm.trans ((𝟙_ Y.Modules).isBaseChange_germₗ xu hU).equiv).restrictScalars O).symm
  exact haux ⟨x, hxU⟩ (hflat x)

theorem exists_functorial_h0_presentation {O : Type} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    {Y : Scheme.{0}} [CompactSpace Y] [IsAffineHom (pullback.diagonal (terminal.from Y))] [Y.Over (Spec (.of O))]
    (hflat : ∀ x : Y, Module.Flat O (Y.presheaf.stalk x)) (hfin : ∀ n : ℕ, Module.Finite O (Cohomology (𝟙_ Y.Modules) n)) :
    ∃ (m n : ℕ) (d : (Fin m → O) →ₗ[O] (Fin n → O))
      (Φ : ∀ (R' : Type) [CommRing R'] [Algebra O R'] (Y' : Scheme.{0}) [Y'.Over (Spec (.of R'))] (g : Y' ⟶ Y),
        IsBaseChangeSq (O := O) (R' := R') g → LinearMap.ker (baseChangeLin (R' := R') d) ≃+ Γ(Y', ⊤)),
      ∀ (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂] [Algebra O R₁] [Algebra O R₂] (h : R₁ →+* R₂) (hh : h.comp (algebraMap O R₁) = algebraMap O R₂)
        (Y₁ Y₂ : Scheme.{0}) [Y₁.Over (Spec (.of R₁))] [Y₂.Over (Spec (.of R₂))] (g₁ : Y₁ ⟶ Y) (g₂ : Y₂ ⟶ Y) (p : Y₂ ⟶ Y₁)
        (H₁ : IsBaseChangeSq (O := O) (R' := R₁) g₁) (H₂ : IsBaseChangeSq (O := O) (R' := R₂) g₂) (_ : p ≫ g₁ = g₂)
        (_ : p ≫ (Y₁ ↘ Spec (.of R₁)) = (Y₂ ↘ Spec (.of R₂)) ≫ Spec.map (CommRingCat.ofHom h)) (w),
        p.appTop (Φ R₁ Y₁ g₁ H₁ w) = Φ R₂ Y₂ g₂ H₂ ⟨fun i ↦ h (w.1 i), by rw [LinearMap.mem_ker, baseChangeLin_comp_map d h hh, LinearMap.mem_ker.mp w.2]; ext; exact map_zero h⟩ := by
  let 𝒰 := Y.affineCover.finiteSubcover; let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective; let U (i : 𝒰.I₀) := (𝒰.f i).opensRange
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  obtain ⟨P, ψ, hP₀, -, hP, -, hψ, -⟩ := exists_finite_projective_complex_cohomology_pullback (R := O) U (𝟙_ Y.Modules) hU 𝒰.iSup_opensRange (flat_unit_stalk_of_flat_stalk hflat) hfin
  have := (hP 0).1; have := (hP 0).2; have := (hP 1).1; have := (hP 1).2
  obtain ⟨m, ⟨b₀⟩⟩ := exists_free_equiv_fin (P.X 0); obtain ⟨n, ⟨b₁⟩⟩ := exists_free_equiv_fin (P.X 1)
  let d : (Fin m → O) →ₗ[O] (Fin n → O) := b₁.toLinearMap ∘ₗ (P.d 0 1).hom ∘ₗ b₀.symm.toLinearMap
  let I₀ := {a : Fin 1 → 𝒰.I₀ // StrictMono a}; let I₁ := {a : Fin 2 → 𝒰.I₀ // StrictMono a}
  let W₀ (a : I₀) : Y.Opens := ∏ᶜ fun j : Fin 1 ↦ U (a.1 j); let W₁ (k : I₁) : Y.Opens := ∏ᶜ fun j : Fin 2 ↦ U (k.1 j)
  have hW₀ (a : I₀) : IsAffineOpen (W₀ a) := CompleteLattice.finite_product_of_forall_finset_inf U hU a.1; have hW₁ (k : I₁) : IsAffineOpen (W₁ k) := CompleteLattice.finite_product_of_forall_finset_inf U hU k.1
  let Q := (sectionsBasePresheafFunctor O).obj (𝟙_ Y.Modules); let K := orderedCechComplex O U (𝟙_ Y.Modules)
  let eK₀ : K.X 0 ≅ ((strictMonoCechComplexFunctor U).obj Q).X 0 := HomologicalComplex.extendXIso _ embeddingUpNat (embeddingUpNat_f 0)
  let eK₁ : K.X 1 ≅ ((strictMonoCechComplexFunctor U).obj Q).X 1 := HomologicalComplex.extendXIso _ embeddingUpNat (embeddingUpNat_f 1)
  let π₀ (a : I₀) := eK₀.hom ≫ strictMonoCechComplexπ U Q a; let π₁ (k : I₁) := eK₁.hom ≫ strictMonoCechComplexπ U Q k
  let c (a : I₀) (i : Fin m) : Γ(Y, W₀ a) := (π₀ a).hom ((ψ.f 0).hom (b₀.symm (Pi.single i 1)))
  have hcov_pre {Y' : Scheme.{0}} (g : Y' ⟶ Y) : ⨆ a : I₀, g ⁻¹ᵁ W₀ a = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (𝒰.iSup_opensRange.symm ▸ trivial : g y ∈ ⨆ i, U i)
    let a : I₀ := ⟨fun _ ↦ i, fun x y h ↦ absurd (Subsingleton.elim x y) h.ne⟩
    exact Opens.mem_iSup.mpr ⟨a, by change g y ∈ ∏ᶜ fun _ : Fin 1 ↦ U i; rw [le_antisymm (leOfHom (Pi.π (fun _ : Fin 1 ↦ U i) 0)) (leOfHom (Pi.lift fun _ ↦ 𝟙 (U i)))]; exact hi⟩
  have hΦ : ∀ (R' : Type) [CommRing R'] [Algebra O R'] (Y' : Scheme.{0}) [Y'.Over (Spec (.of R'))] (g : Y' ⟶ Y),
      IsBaseChangeSq (O := O) (R' := R') g → ∃ e : LinearMap.ker (baseChangeLin (R' := R') d) ≃+ Γ(Y', ⊤), ∀ w a,
        Y'.presheaf.map (g ⁻¹ᵁ W₀ a).leTop.op (e w) = ∑ i : Fin m, (Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W₀ a)) (w.1 i) * g.app (W₀ a) (c a i) := by
    intro R' _ _ Y' _ g H; let F := ModuleCat.extendScalars.{0, 0, 0} (algebraMap O R'); have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map ψ) := hψ R' (algebraMap O R')
    let tmul (M : ModuleCat.{0} O) (r : R') (x : M) : F.obj M := (ModuleCat.extendScalarsAlgebraMapIso (R := O) (S := R') M).inv (r ⊗ₜ[O] x)
    have htmul_inv (M : ModuleCat.{0} O) (s : R') (x : M) : (ModuleCat.extendScalarsAlgebraMapIso (R := O) (S := R') M).toLinearEquiv (tmul M s x) = s ⊗ₜ[O] x :=
      ConcreteCategory.congr_hom (ModuleCat.extendScalarsAlgebraMapIso (R := O) (S := R') M).inv_hom_id (s ⊗ₜ[O] x)
    have hF_tmul {M N : ModuleCat.{0} O} (f : M ⟶ N) (r : R') (x : M) : (F.map f).hom (tmul M r x) = tmul N r (f.hom x) := by
      simpa [tmul, LinearMap.baseChange_tmul] using (ConcreteCategory.congr_hom (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (R := O) (S := R') f) (r ⊗ₜ[O] x)).symm
    let eP (r : ℕ) {M : ModuleCat.{0} O} (b : M ≃ₗ[O] (Fin r → O)) : F.obj M ≃ₗ[R'] (Fin r → R') :=
      (ModuleCat.extendScalarsAlgebraMapIso M).toLinearEquiv ≪≫ₗ (b.baseChange O R' M (Fin r → O)) ≪≫ₗ
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R' R') (Finsupp.linearEquivFunOnFinite O O (Fin r)).symm) ≪≫ₗ
        (TensorProduct.finsuppScalarRight O R' R' (Fin r)) ≪≫ₗ (Finsupp.linearEquivFunOnFinite R' R' (Fin r))
    let eP₀ := eP m b₀; let eP₁ := eP n b₁
    have heP_tmul (r : ℕ) {M : ModuleCat.{0} O} (b : M ≃ₗ[O] (Fin r → O)) (s : R') (x : M) (j : Fin r) : eP r b (tmul M s x) j = s * algebraMap O R' (b x j) := by
      simp only [eP, LinearEquiv.trans_apply, htmul_inv, LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
      change (TensorProduct.finsuppScalarRight O R' R' (Fin r) (s ⊗ₜ[O] (Finsupp.linearEquivFunOnFinite O O (Fin r)).symm (b x))) j = _
      rw [TensorProduct.finsuppScalarRight_apply_tmul_apply]; simp [Finsupp.linearEquivFunOnFinite, Algebra.smul_def, mul_comm]
    have heP₀_symm (w : Fin m → R') : eP₀.symm w = ∑ i : Fin m, tmul (P.X 0) (w i) (b₀.symm (Pi.single i 1)) := by
      apply eP₀.injective; rw [eP₀.apply_symm_apply, map_sum]; ext; simp only [Finset.sum_apply, eP₀, heP_tmul, LinearEquiv.apply_symm_apply, Pi.single_apply]; simp
    have heP_comm (x : F.obj (P.X 0)) : eP₁ ((F.map (P.d 0 1)).hom x) = baseChangeLin (R' := R') d (eP₀ x) := by
      have h1 (w : Fin m → R') : eP₁ ((F.map (P.d 0 1)).hom (eP₀.symm w)) = baseChangeLin (R' := R') d w := by
        rw [heP₀_symm, map_sum, map_sum]; ext j; simp only [Finset.sum_apply, baseChangeLin, LinearMap.coe_mk, AddHom.coe_mk]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hF_tmul, heP_tmul]; rfl
      simpa [eP₀.symm_apply_apply] using h1 (eP₀ x)
    have hbc (W : Y.Opens) (hW : IsAffineOpen W) : ∃ e : F.obj (Q.obj (op W)) ≃+ Γ(Y', g ⁻¹ᵁ W),
        ∀ (r : R') (s : Q.obj (op W)), e (tmul _ r s) = (Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W)) r * g.app W (s : Γ(Y, W)) := by
      let : Algebra O Γ(Y, W) := ((Y.baseRingToStructurePresheaf O).app (op W)).hom.toAlgebra; let : Algebra R' Γ(Y', g ⁻¹ᵁ W) := ((Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W))).hom.toAlgebra
      let : Algebra Γ(Y, W) Γ(Y', g ⁻¹ᵁ W) := (g.app W).hom.toAlgebra; let : Algebra O Γ(Y', g ⁻¹ᵁ W) := ((g.app W).hom.comp (algebraMap O Γ(Y, W))).toAlgebra
      have : IsScalarTower O Γ(Y, W) Γ(Y', g ⁻¹ᵁ W) := .of_algebraMap_eq' rfl; have : IsScalarTower O R' Γ(Y', g ⁻¹ᵁ W) := isScalarTower_baseRingToStructurePresheaf_app g W H.toCommSq
      refine ⟨((ModuleCat.extendScalarsAlgebraMapIso _).toLinearEquiv ≪≫ₗ (Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW).out.equiv).toAddEquiv, fun r s ↦ ?_⟩
      change (Scheme.algebraIsPushout_baseRingToStructurePresheaf_of_isAffineOpen H hW).out.equiv ((ModuleCat.extendScalarsAlgebraMapIso _).toLinearEquiv (tmul _ r s)) = _; rw [htmul_inv]; erw [IsBaseChange.equiv_tmul]; rfl
    have hPiIso {ι' : Type} [Finite ι'] (W : ι' → Y.Opens) (hW : ∀ i, IsAffineOpen (W i)) (M : ModuleCat.{0} O) (pr : ∀ i, M ⟶ Q.obj (op (W i))) (hlim : IsLimit (Fan.mk M pr)) :
        ∃ β : F.obj M ≃+ (∀ i, Γ(Y', g ⁻¹ᵁ W i)), ∀ x i, β x i = (hbc (W i) (hW i)).choose ((F.map (pr i)).hom x) := by
      classical
      let : Fintype ι' := Fintype.ofFinite ι'; let inc (i : ι') := hlim.lift (Fan.mk _ fun j ↦ if h : i = j then eqToHom (by subst h; rfl) else 0)
      have hinc_pr (i j : ι') : inc i ≫ pr j = if h : i = j then eqToHom (by subst h; rfl) else 0 := hlim.fac _ ⟨j⟩
      have hsum_id : ∑ i : ι', pr i ≫ inc i = 𝟙 M := hlim.hom_ext fun ⟨j⟩ ↦ by
        rw [Category.id_comp, Preadditive.sum_comp, Finset.sum_eq_single j (fun i _ hij ↦ by simp only [Fan.mk_π_app, Category.assoc, hinc_pr i j, hij, ↓reduceDIte, comp_zero]) (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [Category.assoc, hinc_pr j j]
      refine ⟨{ toFun := fun x i ↦ (hbc (W i) (hW i)).choose ((F.map (pr i)).hom x), invFun := fun f ↦ ∑ i : ι', (F.map (inc i)).hom ((hbc (W i) (hW i)).choose.symm (f i)),
                map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [map_add, Pi.add_apply],
                left_inv := fun x ↦ by
                  simp only [AddEquiv.symm_apply_apply]
                  have : (∑ i : ι', F.map (pr i) ≫ F.map (inc i)).hom x = x := by rw [show ∑ i : ι', F.map (pr i) ≫ F.map (inc i) = 𝟙 (F.obj M) by simp_rw [← F.map_comp]; rw [← F.map_sum, hsum_id, F.map_id]]; rfl
                  simpa [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply] using this,
                right_inv := fun f ↦ funext fun j ↦ by
                  dsimp only; rw [map_sum, map_sum, Finset.sum_eq_single j (fun i _ hij ↦ by
                      have h0 : F.map (inc i) ≫ F.map (pr j) = 0 := by rw [← F.map_comp, hinc_pr i j]; simp only [hij, ↓reduceDIte, F.map_zero]
                      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] using congrArg (hbc (W j) (hW j)).choose (ConcreteCategory.congr_hom h0 ((hbc (W i) (hW i)).choose.symm (f i)))) (fun h ↦ absurd (Finset.mem_univ j) h)]
                  have h1 : F.map (inc j) ≫ F.map (pr j) = 𝟙 _ := by rw [← F.map_comp, hinc_pr j j]; simp only [↓reduceDIte, eqToHom_refl, F.map_id]
                  have := ConcreteCategory.congr_hom h1 ((hbc (W j) (hW j)).choose.symm (f j)); simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at this; rw [this, AddEquiv.apply_symm_apply] }, fun _ _ ↦ rfl⟩
    obtain ⟨β₀, hβ₀⟩ := hPiIso W₀ hW₀ (K.X 0) π₀ ((isLimitStrictMonoCechComplexFan U Q 0).ofIsoLimit (Fan.ext eK₀.symm fun _ ↦ by simp [π₀]))
    obtain ⟨β₁, hβ₁⟩ := hPiIso W₁ hW₁ (K.X 1) π₁ ((isLimitStrictMonoCechComplexFan U Q 1).ofIsoLimit (Fan.ext eK₁.symm fun _ ↦ by simp [π₁]))
    let face (k : I₁) (j : Fin 2) : I₀ := ⟨k.1 ∘ j.succAbove, k.2.comp (Fin.strictMono_succAbove j)⟩
    let faceLE (k : I₁) (j : Fin 2) : W₁ k ≤ W₀ (face k j) := leOfHom (Pi.lift fun l ↦ Pi.π (fun i ↦ U (k.1 i)) (j.succAbove l))
    let dCech : (∀ a : I₀, Γ(Y', g ⁻¹ᵁ W₀ a)) →+ (∀ k : I₁, Γ(Y', g ⁻¹ᵁ W₁ k)) :=
      AddMonoidHom.mk ⟨fun s k ↦ Y'.presheaf.map (homOfLE (g.preimage_mono (faceLE k 0))).op (s (face k 0)) - Y'.presheaf.map (homOfLE (g.preimage_mono (faceLE k 1))).op (s (face k 1)), funext fun _ ↦ by simp⟩
        fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, map_add]; abel
    have hβ_comm (z : F.obj (K.X 0)) : β₁ ((F.map (K.d 0 1)).hom z) = dCech (β₀ z) := by
      have hbase (r : R') (x : K.X 0) : β₁ ((F.map (K.d 0 1)).hom (tmul (K.X 0) r x)) = dCech (β₀ (tmul (K.X 0) r x)) := by
        ext k; rw [hβ₁, hF_tmul, hF_tmul]
        have hd : (π₁ k).hom ((K.d 0 1).hom x) = (Q.map (Pi.lift fun j ↦ Pi.π (fun l ↦ U (k.1 l)) ((0 : Fin 2).succAbove j)).op).hom ((π₀ (face k 0)).hom x) -
            (Q.map (Pi.lift fun j ↦ Pi.π (fun l ↦ U (k.1 l)) ((1 : Fin 2).succAbove j)).op).hom ((π₀ (face k 1)).hom x) := by
          have h1 : K.d 0 1 ≫ eK₁.hom = eK₀.hom ≫ ((strictMonoCechComplexFunctor U).obj Q).d 0 1 := by simpa [eK₀, eK₁, K, orderedCechComplex] using congrArg (· ≫ eK₁.hom) (HomologicalComplex.extend_d_eq ((strictMonoCechComplexFunctor U).obj Q) embeddingUpNat (embeddingUpNat_f 0) (embeddingUpNat_f 1))
          have h2 := congrArg (fun f ↦ f.hom x) (show K.d 0 1 ≫ π₁ k = eK₀.hom ≫ ((strictMonoCechComplexFunctor U).obj Q).d 0 1 ≫ strictMonoCechComplexπ U Q k by change K.d 0 1 ≫ eK₁.hom ≫ strictMonoCechComplexπ U Q k = _; rw [← Category.assoc, h1, Category.assoc])
          rw [strictMonoCechComplexFunctor_obj_d_comp_π, Fin.sum_univ_two] at h2; simp [π₀, face, sub_eq_add_neg] at h2 ⊢; exact h2
        rw [(hbc (W₁ k) (hW₁ k)).choose_spec, hd]
        have hsub : g.app (W₁ k) ((Q.map (Pi.lift fun j ↦ Pi.π (fun l ↦ U (k.1 l)) ((0 : Fin 2).succAbove j)).op).hom ((π₀ (face k 0)).hom x) -
            (Q.map (Pi.lift fun j ↦ Pi.π (fun l ↦ U (k.1 l)) ((1 : Fin 2).succAbove j)).op).hom ((π₀ (face k 1)).hom x) : Γ(Y, W₁ k)) =
            g.app (W₁ k) (Y.presheaf.map (homOfLE (faceLE k 0)).op ((π₀ (face k 0)).hom x : Γ(Y, W₀ (face k 0)))) - g.app (W₁ k) (Y.presheaf.map (homOfLE (faceLE k 1)).op ((π₀ (face k 1)).hom x : Γ(Y, W₀ (face k 1)))) := map_sub (g.app (W₁ k)).hom _ _
        rw [hsub, mul_sub]
        have hnat (j : Fin 2) : (Y'.baseRingToStructurePresheaf R').app (op (g ⁻¹ᵁ W₁ k)) r * g.app (W₁ k) (Y.presheaf.map (homOfLE (faceLE k j)).op ((π₀ (face k j)).hom x : Γ(Y, W₀ (face k j)))) =
            Y'.presheaf.map (homOfLE (g.preimage_mono (faceLE k j))).op (β₀ (tmul (K.X 0) r x) (face k j)) := by
          rw [hβ₀, hF_tmul, (hbc (W₀ (face k j)) (hW₀ (face k j))).choose_spec, map_mul]; congr 1
          · exact ConcreteCategory.congr_hom ((Y'.baseRingToStructurePresheaf R').naturality (homOfLE (g.preimage_mono (faceLE k j))).op) r
          · exact (ConcreteCategory.congr_hom (g.naturality (homOfLE (faceLE k j)).op).symm _).symm
        rw [hnat 0, hnat 1]; rfl
      obtain ⟨z', rfl⟩ := (ModuleCat.extendScalarsAlgebraMapIso (R := O) (S := R') (K.X 0)).toLinearEquiv.symm.surjective z
      induction z' using TensorProduct.inductionOn with | tmul r x => exact hbase r x | add _ _ hx hy => simp only [map_add, hx, hy]
    let resKer : Γ(Y', ⊤) →+ AddMonoidHom.ker dCech := AddMonoidHom.mk ⟨fun s ↦ ⟨fun a ↦ Y'.presheaf.map (g ⁻¹ᵁ W₀ a).leTop.op s, by
      rw [AddMonoidHom.mem_ker]; ext k; simp only [dCech, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, sub_eq_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl⟩,
      Subtype.ext (funext fun _ ↦ map_zero _)⟩ fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
    have hres_bij : Function.Bijective resKer := by
      refine ⟨fun s₁ s₂ h ↦ Y'.sheaf.eq_of_locally_eq' (fun a : I₀ ↦ g ⁻¹ᵁ W₀ a) ⊤ (fun _ ↦ homOfLE le_top) (hcov_pre g).ge s₁ s₂ fun a ↦ congrFun (congrArg Subtype.val h) a, fun ⟨s, hs⟩ ↦ ?_⟩
      rw [AddMonoidHom.mem_ker] at hs
      have hcomp : TopCat.Presheaf.IsCompatible Y'.presheaf (fun a : I₀ ↦ g ⁻¹ᵁ W₀ a) s := fun a b ↦ by
        have hW_eq (c : I₀) : W₀ c = U (c.1 0) := le_antisymm (leOfHom (Pi.π (fun j ↦ U (c.1 j)) 0)) (leOfHom (Pi.lift fun j ↦ eqToHom (by rw [Subsingleton.elim j 0])))
        have hlt_case {a' b' : I₀} (hlt : a'.1 0 < b'.1 0) : Y'.presheaf.map (Opens.infLELeft (g ⁻¹ᵁ W₀ a') (g ⁻¹ᵁ W₀ b')).op (s a') = Y'.presheaf.map (Opens.infLERight (g ⁻¹ᵁ W₀ a') (g ⁻¹ᵁ W₀ b')).op (s b') := by
          let k : I₁ := ⟨![a'.1 0, b'.1 0], Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hlt⟩
          have ha : face k 1 = a' := by ext j; fin_cases j; rfl
          have hb : face k 0 = b' := by ext j; fin_cases j; rfl
          have hW_inf : g ⁻¹ᵁ W₀ a' ⊓ g ⁻¹ᵁ W₀ b' ≤ g ⁻¹ᵁ W₁ k := by
            rw [← Scheme.Hom.preimage_inf]; exact g.preimage_mono (leOfHom (Pi.lift fun j : Fin 2 ↦ match j with | ⟨0, _⟩ => homOfLE (inf_le_left.trans (hW_eq a').le) | ⟨1, _⟩ => homOfLE (inf_le_right.trans (hW_eq b').le)))
          have hk0' := congrArg (Y'.presheaf.map (homOfLE hW_inf).op) (sub_eq_zero.mp (congrFun hs k)); simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hk0'
          have hre {u v : I₀} (huv : u = v) {V : Y'.Opens} (h₁ : V ≤ g ⁻¹ᵁ W₀ u) (h₂ : V ≤ g ⁻¹ᵁ W₀ v) : Y'.presheaf.map (homOfLE h₁).op (s u) = Y'.presheaf.map (homOfLE h₂).op (s v) := by subst huv; rfl
          exact (hre ha.symm _ _).trans (hk0'.symm.trans (hre hb _ _))
        rcases lt_trichotomy (a.1 0) (b.1 0) with hlt | heq | hgt
        · exact hlt_case hlt
        · have hab : a = b := by ext j; rw [Subsingleton.elim j 0]; exact heq
          subst hab; rfl
        · have h := congrArg (Y'.presheaf.map (homOfLE (le_inf inf_le_right inf_le_left)).op) (hlt_case hgt); simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h; exact h.symm
      obtain ⟨t, ht, -⟩ := Y'.sheaf.existsUnique_gluing' (fun a : I₀ ↦ g ⁻¹ᵁ W₀ a) ⊤ (fun _ ↦ homOfLE le_top) (hcov_pre g).ge s hcomp; exact ⟨t, Subtype.ext (funext ht)⟩
    have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj P) 0 := by rw [CochainComplex.isStrictlyGE_iff]; exact fun i hi ↦ F.map_isZero (P.isZero_of_isStrictlyGE 0 i hi)
    have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj K) 0 := by rw [CochainComplex.isStrictlyGE_iff]; exact fun i hi ↦ F.map_isZero (K.isZero_of_isStrictlyGE 0 i hi)
    let eKerP := (subAddEquiv eP₀.toAddEquiv (S := LinearMap.ker (((F.mapHomologicalComplex (.up ℤ)).obj P).d 0 1).hom) (T := LinearMap.ker (baseChangeLin (R' := R') d)) fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.mem_ker]; change (F.map (P.d 0 1)).hom x = 0 ↔ baseChangeLin (R' := R') d (eP₀ x) = 0; rw [← heP_comm, map_eq_zero_iff _ eP₁.injective]).symm
    let eKerΨ := (LinearEquiv.ofBijective _ (bijective_ker_of_quasiIsoAt_zero ((F.mapHomologicalComplex (.up ℤ)).map ψ))).toAddEquiv
    let eKerK := subAddEquiv β₀ (S := LinearMap.ker (((F.mapHomologicalComplex (.up ℤ)).obj K).d 0 1).hom) (T := AddMonoidHom.ker dCech) fun z ↦ by
      rw [LinearMap.mem_ker, AddMonoidHom.mem_ker]; change (F.map (K.d 0 1)).hom z = 0 ↔ _; rw [← hβ_comm, map_eq_zero_iff _ β₁.injective]
    let eRes := AddEquiv.ofBijective resKer hres_bij
    refine ⟨eKerP.trans (eKerΨ.trans (eKerK.trans eRes.symm)), fun w a ↦ ?_⟩
    have hval := congrFun (congrArg Subtype.val (eRes.apply_symm_apply (eKerK (eKerΨ (eKerP w))))) a
    rw [show Y'.presheaf.map (g ⁻¹ᵁ W₀ a).leTop.op ((eKerP.trans (eKerΨ.trans (eKerK.trans eRes.symm))) w) = (eRes (eRes.symm (eKerK (eKerΨ (eKerP w))))).1 a from rfl, hval]
    change β₀ ((F.map (ψ.f 0)).hom (eP₀.symm w.1)) a = _; rw [heP₀_symm, hβ₀, map_sum, map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hF_tmul, hF_tmul, (hbc (W₀ a) (hW₀ a)).choose_spec]
  refine ⟨m, n, d, fun R' _ _ Y' _ g H ↦ (hΦ R' Y' g H).choose, fun R₁ R₂ _ _ _ _ h hh Y₁ Y₂ _ _ g₁ g₂ p H₁ H₂ hp hpSpec w ↦ ?_⟩
  refine Y₂.sheaf.eq_of_locally_eq' (fun a : I₀ ↦ g₂ ⁻¹ᵁ W₀ a) ⊤ (fun _ ↦ homOfLE le_top) (hcov_pre g₂).ge _ _ fun a ↦ ?_
  have hpre : g₂ ⁻¹ᵁ W₀ a = p ⁻¹ᵁ (g₁ ⁻¹ᵁ W₀ a) := by rw [← hp, Scheme.Hom.comp_preimage]
  change Y₂.presheaf.map (g₂ ⁻¹ᵁ W₀ a).leTop.op (p.appTop ((hΦ R₁ Y₁ g₁ H₁).choose w)) = Y₂.presheaf.map (g₂ ⁻¹ᵁ W₀ a).leTop.op ((hΦ R₂ Y₂ g₂ H₂).choose ⟨fun i ↦ h (w.1 i), _⟩)
  rw [(hΦ R₂ Y₂ g₂ H₂).choose_spec ⟨fun i ↦ h (w.1 i), _⟩ a, appTop_res p _ _ hpre.le, (hΦ R₁ Y₁ g₁ H₁).choose_spec w a, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_mul]; congr 1
  · have hbr : CommRingCat.ofHom h ≫ (Y₂.baseRingToStructurePresheaf R₂).app (op (g₂ ⁻¹ᵁ W₀ a)) = (Y₁.baseRingToStructurePresheaf R₁).app (op (g₁ ⁻¹ᵁ W₀ a)) ≫ p.appLE (g₁ ⁻¹ᵁ W₀ a) (g₂ ⁻¹ᵁ W₀ a) hpre.le := by
      have h1 : (Y₂.baseRingToStructurePresheaf R₂).app (op (g₂ ⁻¹ᵁ W₀ a)) = (Scheme.ΓSpecIso (.of R₂)).inv ≫ (Y₂ ↘ Spec (.of R₂)).appTop ≫ Y₂.presheaf.map (g₂ ⁻¹ᵁ W₀ a).leTop.op := (Scheme.baseRingToStructurePresheaf_app_eq_appLE _ _ _).trans rfl
      have h2 : (Y₁.baseRingToStructurePresheaf R₁).app (op (g₁ ⁻¹ᵁ W₀ a)) = (Scheme.ΓSpecIso (.of R₁)).inv ≫ (Y₁ ↘ Spec (.of R₁)).appTop ≫ Y₁.presheaf.map (g₁ ⁻¹ᵁ W₀ a).leTop.op := (Scheme.baseRingToStructurePresheaf_app_eq_appLE _ _ _).trans rfl
      rw [h1, h2, Scheme.ΓSpecIso_inv_naturality_assoc, Category.assoc]; congr 1; rw [Scheme.Hom.appLE, Category.assoc, p.naturality_assoc, ← Functor.map_comp, ← Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc]
      have htop : (Y₁ ↘ Spec (.of R₁)).appTop ≫ p.app ⊤ = (p ≫ Y₁ ↘ Spec (.of R₁)).appTop := (Scheme.Hom.comp_appTop _ _).symm
      exact congrArg (· ≫ Y₂.presheaf.map (g₂ ⁻¹ᵁ W₀ a).leTop.op) (by rw [← hpSpec]; exact htop.symm)
    exact (ConcreteCategory.congr_hom hbr (w.1 i)).symm
  · have hg : g₁.app (W₀ a) ≫ p.appLE (g₁ ⁻¹ᵁ W₀ a) (g₂ ⁻¹ᵁ W₀ a) hpre.le = g₂.app (W₀ a) := by rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]; exact Scheme.Hom.congr_appLE _ hp _ _ _ _
    exact ConcreteCategory.congr_hom hg (c a i)
end H0Comparison

end Lib.HilbertModularForms.Geometry.Engine
