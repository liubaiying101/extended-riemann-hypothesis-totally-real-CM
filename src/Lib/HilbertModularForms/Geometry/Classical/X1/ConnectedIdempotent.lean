module

public import TauCeti.AlgebraicGeometry.Fibers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.Topology.Sheaves.DisjointGluing

/-!
# Clopen Idempotent Tower on Nilpotent Thickenings

Lifts any global idempotent on the special fiber `Y_k` compatibly along the nilpotent
thickenings `Y_n = Y ×_{Spec O} Spec (O / 𝔪^n)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits Opposite TopologicalSpace TauCeti
  TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma appTop_res {X₁ X₂ : Scheme.{0}} (f : X₁ ⟶ X₂) (U₂ : X₂.Opens) (U₁ : X₁.Opens)
    (h : U₁ ≤ f ⁻¹ᵁ U₂) (s : Γ(X₂, ⊤)) :
    X₁.presheaf.map U₁.leTop.op (f.appTop s) = f.appLE U₂ U₁ h (X₂.presheaf.map U₂.leTop.op s) := by
  rw [Scheme.Hom.appLE, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    f.naturality_assoc U₂.leTop.op, ← Functor.map_comp]
  rfl

/-- Base-change pullback square over `Spec O → Spec R'`. -/
abbrev IsBaseChangeSq {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y Y' : Scheme.{0}} [Y.Over (Spec (.of O))] [Y'.Over (Spec (.of R'))] (g : Y' ⟶ Y) : Prop :=
  IsPullback g (Y' ↘ Spec (.of R')) (Y ↘ Spec (.of O)) (Spec.map (CommRingCat.ofHom (algebraMap O R')))

section IdempotentTower

variable (O : Type) [CommRing O] [IsLocalRing O] {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O))

abbrev thickRing (k : ℕ) := O ⧸ maximalIdeal O ^ k
abbrev thickProj (k : ℕ) : O →+* thickRing O k := Ideal.Quotient.mk (maximalIdeal O ^ k)
abbrev thickTrans (k : ℕ) : thickRing O (k + 1) →+* thickRing O k :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal O) (Nat.le_succ k))
abbrev thickToRes (k : ℕ) (hk : 1 ≤ k) : thickRing O k →+* ResidueField O :=
  Ideal.Quotient.factor (by simpa only [pow_one] using Ideal.pow_le_pow_right (I := maximalIdeal O) hk)
abbrev thickScheme (k : ℕ) : Scheme.{0} := pullback toBase (Spec.map (CommRingCat.ofHom (thickProj O k)))
abbrev thickToY (k : ℕ) : thickScheme O toBase k ⟶ Y := pullback.fst _ _
abbrev thickToSpec (k : ℕ) : thickScheme O toBase k ⟶ Spec (.of (thickRing O k)) := pullback.snd _ _

def thickStep (k : ℕ) : thickScheme O toBase k ⟶ thickScheme O toBase (k + 1) :=
  pullback.lift (thickToY O toBase k)
      (thickToSpec O toBase k ≫ Spec.map (CommRingCat.ofHom (thickTrans O k))) <| by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact pullback.condition

def sfToThick (k : ℕ) (hk : 1 ≤ k) : (specialFiber O toBase).left ⟶ thickScheme O toBase k :=
  pullback.lift (specialFiberι O toBase)
      ((specialFiber O toBase).hom ≫ Spec.map (CommRingCat.ofHom (thickToRes O k hk))) <| by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact specialFiberι_toBase O toBase

private lemma isClosedImmersion_thickToY (k : ℕ) : IsClosedImmersion (thickToY O toBase k) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)

private lemma bijective_and_isOpenMap_sfToThick (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (sfToThick O toBase k hk).base ∧ IsOpenMap (sfToThick O toBase k hk).base := by
  have := isClosedImmersion_thickToY O toBase k
  have := isClosedImmersion_specialFiberι O toBase
  have hcl : IsClosedImmersion (sfToThick O toBase k hk) := by
    have : IsClosedImmersion (sfToThick O toBase k hk ≫ thickToY O toBase k) := by
      rw [show sfToThick O toBase k hk ≫ thickToY O toBase k = specialFiberι O toBase from pullback.lift_fst _ _ _]
      infer_instance
    exact .of_comp_isClosedImmersion _ (thickToY O toBase k)
  have hsurj : Function.Surjective (sfToThick O toBase k hk).base := fun y ↦ by
    have hy : toBase (thickToY O toBase k y) = closedPoint O := by
      have hc := congrArg (fun f : thickScheme O toBase k ⟶ Spec (.of O) ↦ f y) pullback.condition
      simp only [Scheme.Hom.comp_apply] at hc
      rw [hc]
      refine PrimeSpectrum.ext ?_
      have hle : maximalIdeal O ^ k ≤ (Spec.map (CommRingCat.ofHom (thickProj O k)) (thickToSpec O toBase k y)).asIdeal := fun r hr ↦ by
        change thickProj O k r ∈ (thickToSpec O toBase k y).asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
        exact zero_mem _
      exact ((maximalIdeal.isMaximal O).eq_of_le (PrimeSpectrum.isPrime _).ne_top
        (@Ideal.IsPrime.le_of_pow_le _ _ _ _ (PrimeSpectrum.isPrime _) _ hle)).symm
    obtain ⟨x, hx⟩ := show thickToY O toBase k y ∈ Set.range (specialFiberι O toBase) by rw [range_specialFiberι]; exact hy
    exact ⟨x, (thickToY O toBase k).isClosedEmbedding.injective <| by
      rw [← Scheme.Hom.comp_apply, show sfToThick O toBase k hk ≫ thickToY O toBase k = specialFiberι O toBase from pullback.lift_fst _ _ _, hx]⟩
  have hbij : Function.Bijective (sfToThick O toBase k hk).base := ⟨hcl.isClosedEmbedding.injective, hsurj⟩
  refine ⟨hbij, fun U hU ↦ ?_⟩
  rw [show (sfToThick O toBase k hk).base '' U = ((sfToThick O toBase k hk).base '' Uᶜ)ᶜ by rw [Set.image_compl_eq hbij, compl_compl]]
  exact (hcl.isClosedEmbedding.isClosedMap _ hU.isClosed_compl).isOpen_compl

/-- Any idempotent on `specialFiber O toBase` lifts compatibly along the nilpotent thickenings `Y_k`. -/
theorem exists_idempotent_tower (e₀ : Γ((specialFiber O toBase).left, ⊤)) (he₀ : e₀ * e₀ = e₀) :
    ∃ e : ∀ k : ℕ, Γ(thickScheme O toBase k, ⊤), (∀ k, e k * e k = e k) ∧
      (∀ k, (thickStep O toBase k).appTop (e (k + 1)) = e k) ∧ (sfToThick O toBase 1 le_rfl).appTop (e 1) = e₀ := by
  let S := (specialFiber O toBase).left; let V := S.basicOpen e₀; let W := S.basicOpen (1 - e₀)
  have he_prod : e₀ * (1 - e₀) = 0 := by rw [mul_sub, mul_one, he₀, sub_self]
  have hVW_disj : Disjoint V W := by
    rw [disjoint_iff]; change S.basicOpen e₀ ⊓ S.basicOpen (1 - e₀) = ⊥; rw [← Scheme.basicOpen_mul, he_prod, Scheme.basicOpen_zero]
  have hVW_sup : V ⊔ W = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    by_contra h; simp only [Opens.mem_sup, not_or] at h
    have h1 : S.presheaf.germ ⊤ x trivial e₀ ∈ maximalIdeal (S.presheaf.stalk x) :=
      (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ h.1 ((Scheme.mem_basicOpen_top S e₀ x).mpr hu))
    have h2 : S.presheaf.germ ⊤ x trivial (1 - e₀) ∈ maximalIdeal (S.presheaf.stalk x) :=
      (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ h.2 ((Scheme.mem_basicOpen_top S (1 - e₀) x).mpr hu))
    have hsum := add_mem h1 h2; rw [← map_add, add_sub_cancel, map_one] at hsum
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr hsum)
  have he₀V : S.presheaf.map V.leTop.op e₀ = 1 := by
    have hu : IsUnit (S.presheaf.map V.leTop.op e₀) := S.toRingedSpace.isUnit_res_basicOpen e₀
    exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp (by simpa only [map_mul, map_sub, map_one, map_zero] using congrArg (S.presheaf.map V.leTop.op) he_prod))).symm
  have he₀W : S.presheaf.map W.leTop.op e₀ = 0 := by
    have hu : IsUnit (S.presheaf.map W.leTop.op (1 - e₀)) := S.toRingedSpace.isUnit_res_basicOpen (1 - e₀)
    exact hu.mul_left_eq_zero.mp (by simpa only [map_mul, map_zero] using congrArg (S.presheaf.map W.leTop.op) he_prod)
  let img (k : ℕ) (hk : 1 ≤ k) (U : S.Opens) : (thickScheme O toBase k).Opens :=
    ⟨(sfToThick O toBase k hk).base '' U, (bijective_and_isOpenMap_sfToThick O toBase k hk).2 _ U.isOpen⟩
  have hpre (k : ℕ) (hk : 1 ≤ k) (U : S.Opens) : sfToThick O toBase k hk ⁻¹ᵁ img k hk U = U := by
    ext x; exact ⟨fun ⟨_, hx', h⟩ ↦ (bijective_and_isOpenMap_sfToThick O toBase k hk).1.1 h ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hdisj (k : ℕ) (hk : 1 ≤ k) : Disjoint (img k hk V) (img k hk W) := by
    rw [disjoint_iff]; ext y; simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hEq⟩⟩
    rw [(bijective_and_isOpenMap_sfToThick O toBase k hk).1.1 hEq] at hx₂
    exact (hVW_disj.eq_bot ▸ (⟨hx₁, hx₂⟩ : x₁ ∈ V ⊓ W) : x₁ ∈ (⊥ : S.Opens))
  have hsup (k : ℕ) (hk : 1 ≤ k) : img k hk V ⊔ img k hk W = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := (bijective_and_isOpenMap_sfToThick O toBase k hk).1.2 y
    rcases Opens.mem_sup.mp (hVW_sup.symm ▸ trivial : x ∈ V ⊔ W) with hx | hx
    · exact Opens.mem_sup.mpr (Or.inl ⟨x, hx, rfl⟩)
    · exact Opens.mem_sup.mpr (Or.inr ⟨x, hx, rfl⟩)
  have huniq {Z : Scheme.{0}} (U₁ U₂ : Z.Opens) (hs : U₁ ⊔ U₂ = ⊤) (a b : Γ(Z, ⊤))
      (h1 : Z.presheaf.map U₁.leTop.op a = Z.presheaf.map U₁.leTop.op b)
      (h2 : Z.presheaf.map U₂.leTop.op a = Z.presheaf.map U₂.leTop.op b) : a = b :=
    Z.sheaf.eq_of_locally_eq' (fun i : Bool ↦ if i then U₁ else U₂) ⊤ (fun _ ↦ homOfLE le_top)
      (hs ▸ sup_le (le_iSup (fun i : Bool ↦ if i then U₁ else U₂) true) (le_iSup (fun i : Bool ↦ if i then U₁ else U₂) false)) a b fun i ↦ by cases i <;> assumption
  have hex_τ (k : ℕ) (hk : 1 ≤ k) := (thickScheme O toBase k).sheaf.exists_section_sup_of_disjoint (hdisj k hk) 1 0
  let e (k : ℕ) : Γ(thickScheme O toBase k, ⊤) :=
    if hk : 1 ≤ k then (thickScheme O toBase k).presheaf.map (homOfLE (hsup k hk).ge).op (hex_τ k hk).choose else 0
  have heV (k : ℕ) (hk : 1 ≤ k) : (thickScheme O toBase k).presheaf.map (img k hk V).leTop.op (e k) = 1 := by
    simp only [e, hk, ↓reduceDIte, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; exact (hex_τ k hk).choose_spec.1
  have heW (k : ℕ) (hk : 1 ≤ k) : (thickScheme O toBase k).presheaf.map (img k hk W).leTop.op (e k) = 0 := by
    simp only [e, hk, ↓reduceDIte, ← ConcreteCategory.comp_apply, ← Functor.map_comp]; exact (hex_τ k hk).choose_spec.2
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
          show sfToThick O toBase k hk ≫ thickToY O toBase k = specialFiberι O toBase from pullback.lift_fst _ _ _,
          show sfToThick O toBase (k + 1) hk1 ≫ thickToY O toBase (k + 1) = specialFiberι O toBase from pullback.lift_fst _ _ _]
      have hst (U : S.Opens) : thickStep O toBase k ⁻¹ᵁ img (k + 1) hk1 U = img k hk U := by
        ext y; obtain ⟨x, rfl⟩ := (bijective_and_isOpenMap_sfToThick O toBase k hk).1.2 y
        exact (show x ∈ sfToThick O toBase k hk ⁻¹ᵁ (thickStep O toBase k ⁻¹ᵁ img (k + 1) hk1 U) ↔ x ∈ U by rw [← Scheme.Hom.comp_preimage, hcomm, hpre]).trans
          (show x ∈ U ↔ x ∈ sfToThick O toBase k hk ⁻¹ᵁ img k hk U by rw [hpre])
      exact huniq _ _ (hsup k hk) _ _ (by rw [heV k hk, appTop_res _ _ _ (hst V).ge, heV _ hk1, map_one]) (by rw [heW k hk, appTop_res _ _ _ (hst W).ge, heW _ hk1, map_zero])
    · have : k = 0 := by omega
      subst this; exact Subsingleton.elim _ _
  · exact huniq V W hVW_sup _ _ (by rw [he₀V, appTop_res _ _ V (hpre 1 le_rfl V).ge, heV 1 le_rfl, map_one]) (by rw [he₀W, appTop_res _ _ W (hpre 1 le_rfl W).ge, heW 1 le_rfl, map_zero])

end IdempotentTower

end Lib.HilbertModularForms.Geometry.Classical.X1
