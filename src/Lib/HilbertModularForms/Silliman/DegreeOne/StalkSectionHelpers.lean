module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adic-Completion and Stalk-Section Helpers (`g = 1`)

Helper lemmas for `CompletedSplitOfAffineSectionGOne.lean`:
1. `adicMapOfAddHom` and its scalar/linear-map/left-inverse identities on `AdicCompletion I`.
2. `exists_stalkMap_section`: local ring-hom section `σ : 𝒪_{Spec (κ → Γ0), z} →+* 𝒪_{Y, iBdry(z)}`
   of `iBdry.stalkMap z` fixing germs of `Γ0`.
3. `tilde_germ_toOpen_eq_toStalk`, `tilde_stalk_toStalk_smul`, and `map_maximalIdeal_pow_le`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AdicMapAddHom

private lemma smul_top_le_comap {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (I : Ideal A) (g : M →ₗ[A] N) (n : ℕ) :
    I ^ n • (⊤ : Submodule A M) ≤ (I ^ n • (⊤ : Submodule A N)).comap g := by
  intro x hx
  refine Submodule.smul_induction_on hx (fun a ha m _ ↦ ?_) (fun _ _ ihx ihy ↦ ?_)
  · change g (a • m) ∈ I ^ n • (⊤ : Submodule A N)
    rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top
  · exact Submodule.add_mem _ ihx ihy

private lemma adicCompletion_map_val_mk {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (I : Ideal A) (g : M →ₗ[A] N)
    (x : AdicCompletion I M) (n : ℕ) (m : M) (hm : x.val n = Submodule.Quotient.mk m) :
    (AdicCompletion.map I g x).val n = Submodule.Quotient.mk (g m) := by
  change Submodule.mapQ _ _ g (smul_top_le_comap I g n) (x.val n) = _
  rw [hm]; rfl

/-- Induced additive map on `I`-adic completions from any additive map preserving `I^n • ⊤`. -/
def adicMapOfAddHom {A Q E : Type*} [CommRing A] [AddCommGroup Q] [Module A Q]
    [AddCommGroup E] [Module A E] (I : Ideal A) (f : Q →+ E)
    (hf : ∀ (n : ℕ) (x : Q), x ∈ (I ^ n • (⊤ : Submodule A Q)) →
      f x ∈ (I ^ n • (⊤ : Submodule A E))) :
    AdicCompletion I Q →+ AdicCompletion I E :=
  let qmap (n : ℕ) : Q ⧸ (I ^ n • (⊤ : Submodule A Q)) →+ E ⧸ (I ^ n • (⊤ : Submodule A E)) :=
    QuotientAddGroup.map (I ^ n • (⊤ : Submodule A Q)).toAddSubgroup
      (I ^ n • (⊤ : Submodule A E)).toAddSubgroup f (fun x hx ↦ hf n x hx)
  { toFun := fun x ↦ ⟨fun n ↦ qmap n (x.val n), fun {m n} hmn ↦ by
      have hcompat := x.property hmn
      have hq : ∀ y : Q ⧸ (I ^ n • (⊤ : Submodule A Q)),
          AdicCompletion.transitionMap I E hmn (qmap n y) =
            qmap m (AdicCompletion.transitionMap I Q hmn y) := fun y ↦ by
        induction y using Submodule.Quotient.induction_on with | _ q => rfl
      rw [hq, hcompat]⟩
    map_zero' := Subtype.ext <| funext fun n ↦ map_zero (qmap n)
    map_add' := fun x y ↦ Subtype.ext <| funext fun n ↦ map_add (qmap n) (x.val n) (y.val n) }

lemma adicMapOfAddHom_val_mk {A Q E : Type*} [CommRing A] [AddCommGroup Q] [Module A Q]
    [AddCommGroup E] [Module A E] (I : Ideal A) (f : Q →+ E)
    (hf : ∀ (n : ℕ) (x : Q), x ∈ (I ^ n • (⊤ : Submodule A Q)) →
      f x ∈ (I ^ n • (⊤ : Submodule A E)))
    (x : AdicCompletion I Q) (n : ℕ) (q : Q) (hq : x.val n = Submodule.Quotient.mk q) :
    (adicMapOfAddHom I f hf x).val n = Submodule.Quotient.mk (f q) := by
  change QuotientAddGroup.map _ _ f _ (x.val n) = _
  rw [hq]; rfl

lemma adicMapOfAddHom_smul {A Q E : Type*} [CommRing A] [AddCommGroup Q] [Module A Q]
    [AddCommGroup E] [Module A E] (I : Ideal A) (f : Q →+ E)
    (hf : ∀ (n : ℕ) (x : Q), x ∈ (I ^ n • (⊤ : Submodule A Q)) →
      f x ∈ (I ^ n • (⊤ : Submodule A E)))
    (a : A) (ha : ∀ q : Q, f (a • q) = a • f q) (x : AdicCompletion I Q) :
    adicMapOfAddHom I f hf (a • x) = a • adicMapOfAddHom I f hf x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [adicMapOfAddHom_val_mk I f hf (a • x) n (a • q) (by
    change a • x.val n = Submodule.Quotient.mk (a • q); rw [← hq]; rfl), ha q]
  change Submodule.Quotient.mk (a • f q) = a • (adicMapOfAddHom I f hf x).val n
  rw [adicMapOfAddHom_val_mk I f hf x n q hq.symm]; rfl

lemma adicMapOfAddHom_comp_linear {A Q₁ Q₂ E₁ E₂ : Type*} [CommRing A]
    [AddCommGroup Q₁] [Module A Q₁] [AddCommGroup Q₂] [Module A Q₂]
    [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₂] [Module A E₂]
    (I : Ideal A) (f₁ : Q₁ →+ E₁) (hf₁ : ∀ n x, x ∈ (I ^ n • (⊤ : Submodule A Q₁)) →
      f₁ x ∈ (I ^ n • (⊤ : Submodule A E₁)))
    (f₂ : Q₂ →+ E₂) (hf₂ : ∀ n x, x ∈ (I ^ n • (⊤ : Submodule A Q₂)) →
      f₂ x ∈ (I ^ n • (⊤ : Submodule A E₂)))
    (gQ : Q₁ →ₗ[A] Q₂) (gE : E₁ →ₗ[A] E₂) (hcomm : ∀ q, f₂ (gQ q) = gE (f₁ q))
    (x : AdicCompletion I Q₁) :
    adicMapOfAddHom I f₂ hf₂ (AdicCompletion.map I gQ x) =
      AdicCompletion.map I gE (adicMapOfAddHom I f₁ hf₁ x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [adicMapOfAddHom_val_mk I f₂ hf₂ _ n (gQ q) (adicCompletion_map_val_mk I gQ x n q hq.symm),
    adicCompletion_map_val_mk I gE _ n (f₁ q) (adicMapOfAddHom_val_mk I f₁ hf₁ x n q hq.symm),
    hcomm q]

lemma adicMapOfAddHom_left_inv {A Q E : Type*} [CommRing A]
    [AddCommGroup Q] [Module A Q] [AddCommGroup E] [Module A E]
    (I : Ideal A) (f : Q →+ E)
    (hf : ∀ n x, x ∈ (I ^ n • (⊤ : Submodule A Q)) → f x ∈ (I ^ n • (⊤ : Submodule A E)))
    (φ : E →ₗ[A] Q) (hφ : ∀ q, φ (f q) = q) (x : AdicCompletion I Q) :
    AdicCompletion.map I φ (adicMapOfAddHom I f hf x) = x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [adicCompletion_map_val_mk I φ _ n (f q) (adicMapOfAddHom_val_mk I f hf x n q hq.symm),
    hφ q, hq]

end AdicMapAddHom

section StalkSectionHelpers

private lemma exists_single_notMem_prime {κ Γ0 : Type} [Fintype κ] [DecidableEq κ] [CommRing Γ0]
    (P : Ideal (κ → Γ0)) [P.IsPrime] :
    ∃ c₀ : κ, Pi.single (M := fun _ ↦ Γ0) c₀ (1 : Γ0) ∉ P := by
  by_contra hall
  push Not at hall
  have h1 : (1 : κ → Γ0) = ∑ c : κ, Pi.single (M := fun _ ↦ Γ0) c (1 : Γ0) := by
    funext d; rw [Finset.sum_apply, Finset.sum_eq_single d]
    · simp
    · intro c _ hcd; simp [Pi.single_eq_of_ne hcd.symm]
    · intro hd; exact False.elim (hd (Finset.mem_univ d))
  exact Ideal.IsPrime.ne_top ‹P.IsPrime›
    (Ideal.eq_top_of_isUnit_mem P (h1 ▸ Ideal.sum_mem P fun c _ ↦ hall c) isUnit_one)

private lemma germ_top_stalkMap_apply {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) (s : Γ(Y, ⊤)) :
    (f.stalkMap x).hom (Y.presheaf.germ ⊤ (f.base x) (TopologicalSpace.Opens.mem_top _) s) =
      X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _) (f.appTop s) :=
  Scheme.Hom.germ_stalkMap_apply f ⊤ x (TopologicalSpace.Opens.mem_top (f.base x)) s

private lemma toStalk_eq_germ_ΓSpecIso_inv (R : CommRingCat) (x : Spec R) (r : R) :
    ((StructureSheaf.toStalk R x).hom r : (Spec R).presheaf.stalk x) =
      (Spec R).presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
        ((Scheme.ΓSpecIso R).inv r) := rfl

/-- Local ring-hom section `σ : 𝒪_{Spec (κ → Γ0), z} →+* 𝒪_{Y, iBdry(z)}` of `iBdry.stalkMap z`
fixing germs of `Γ0`. -/
theorem exists_stalkMap_section {Γ0 κ : Type} [Fintype κ] [CommRing Γ0] {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of Γ0)) (iBdry : Spec (.of (κ → Γ0)) ⟶ Y)
    (hiBdry : iBdry ≫ sY = Spec.map (CommRingCat.ofHom (Pi.constRingHom κ Γ0)))
    (z : Spec (.of (κ → Γ0))) :
    ∃ σ : (Spec (.of (κ → Γ0))).presheaf.stalk z →+* Y.presheaf.stalk (iBdry.base z),
      IsLocalHom σ ∧
      (iBdry.stalkMap z).hom.comp σ = RingHom.id _ ∧
      ∀ r : Γ0,
        σ ((iBdry.stalkMap z).hom (Y.presheaf.germ ⊤ (iBdry.base z)
          (TopologicalSpace.Opens.mem_top _) (sY.appTop ((Scheme.ΓSpecIso (.of Γ0)).inv r)))) =
        Y.presheaf.germ ⊤ (iBdry.base z) (TopologicalSpace.Opens.mem_top _)
          (sY.appTop ((Scheme.ΓSpecIso (.of Γ0)).inv r)) := by
  classical
  let R := CommRingCat.of (κ → Γ0)
  let y := iBdry.base z
  let q : PrimeSpectrum Γ0 := sY.base y
  let zp : PrimeSpectrum (κ → Γ0) := z
  have : zp.asIdeal.IsPrime := zp.isPrime
  have : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨c₀, hc₀⟩ := exists_single_notMem_prime zp.asIdeal
  let e₀ : κ → Γ0 := Pi.single (M := fun _ ↦ Γ0) c₀ (1 : Γ0)
  have he₀_mul : ∀ f : κ → Γ0, f * e₀ = Pi.constRingHom κ Γ0 (f c₀) * e₀ := fun f ↦ by
    funext c; by_cases hc : c = c₀
    · subst hc; simp [e₀]
    · simp [e₀, Pi.single_eq_of_ne hc]
  have hq_eq : (sY.base y : Spec (.of Γ0)) =
      (Spec.map (CommRingCat.ofHom (Pi.constRingHom κ Γ0))).base z := by
    change (iBdry ≫ sY).base z = _; rw [hiBdry]
  have hmem_q : ∀ r : Γ0, r ∈ q.asIdeal ↔ Pi.constRingHom κ Γ0 r ∈ zp.asIdeal := fun r ↦ by
    change r ∈ (sY.base y).asIdeal ↔ _; rw [hq_eq]; rfl
  let g₀ : (κ → Γ0) →+* Y.presheaf.stalk y :=
    (sY.stalkMap y).hom.comp ((StructureSheaf.toStalk Γ0 q).hom.comp
      (Pi.evalRingHom (fun _ : κ ↦ Γ0) c₀))
  have hg₀_units : ∀ s : zp.asIdeal.primeCompl, IsUnit (g₀ s.1) := fun s ↦ by
    have hsc : s.1 c₀ ∈ q.asIdeal.primeCompl := by
      intro hmem
      have h1 : Pi.constRingHom κ Γ0 (s.1 c₀) ∈ zp.asIdeal := (hmem_q _).mp hmem
      have h2 : s.1 * e₀ ∈ zp.asIdeal := (he₀_mul s.1).symm ▸ Ideal.mul_mem_right e₀ _ h1
      rcases zp.isPrime.mem_or_mem h2 with hs | he
      · exact s.2 hs
      · exact hc₀ he
    exact (IsLocalization.map_units
      ((structurePresheafInCommRingCat Γ0).stalk q) ⟨s.1 c₀, hsc⟩).map (sY.stalkMap y).hom
  let σ : (structurePresheafInCommRingCat (κ → Γ0)).stalk zp →+* Y.presheaf.stalk y :=
    IsLocalization.lift hg₀_units
  have hσ_toStalk : ∀ f : κ → Γ0, σ ((StructureSheaf.toStalk (κ → Γ0) zp).hom f) = g₀ f :=
    IsLocalization.lift_eq hg₀_units
  have hsY_germ : ∀ r : Γ0,
      (sY.stalkMap y).hom ((StructureSheaf.toStalk Γ0 q).hom r) =
        Y.presheaf.germ ⊤ y (TopologicalSpace.Opens.mem_top y)
          (sY.appTop ((Scheme.ΓSpecIso (.of Γ0)).inv r)) := fun r ↦ by
    rw [show (StructureSheaf.toStalk Γ0 q).hom r =
          (Spec (.of Γ0)).presheaf.germ ⊤ (sY.base y) (TopologicalSpace.Opens.mem_top _)
            ((Scheme.ΓSpecIso (.of Γ0)).inv r) from rfl,
      germ_top_stalkMap_apply]
  have hπ_sY : ∀ r : Γ0,
      (iBdry.stalkMap z).hom ((sY.stalkMap y).hom ((StructureSheaf.toStalk Γ0 q).hom r)) =
        (StructureSheaf.toStalk (κ → Γ0) zp).hom (Pi.constRingHom κ Γ0 r) := fun r ↦ by
    rw [hsY_germ r, germ_top_stalkMap_apply iBdry z]
    change (Spec R).presheaf.germ ⊤ z (TopologicalSpace.Opens.mem_top z)
          ((sY.appTop ≫ iBdry.appTop) ((Scheme.ΓSpecIso (.of Γ0)).inv r)) =
        (Spec R).presheaf.germ ⊤ z (TopologicalSpace.Opens.mem_top z)
          ((Scheme.ΓSpecIso R).inv (Pi.constRingHom κ Γ0 r))
    congr 1
    rw [← Scheme.Hom.comp_appTop, hiBdry]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Pi.constRingHom κ Γ0))).symm r
  have hsec : (iBdry.stalkMap z).hom.comp σ = RingHom.id _ := by
    apply IsLocalization.ringHom_ext zp.asIdeal.primeCompl
    refine RingHom.ext fun f ↦ ?_
    change (iBdry.stalkMap z).hom (σ ((StructureSheaf.toStalk (κ → Γ0) zp).hom f)) =
      (StructureSheaf.toStalk (κ → Γ0) zp).hom f
    rw [hσ_toStalk f]
    change (iBdry.stalkMap z).hom ((sY.stalkMap y).hom
        ((StructureSheaf.toStalk Γ0 q).hom (f c₀))) =
      (StructureSheaf.toStalk (κ → Γ0) zp).hom f
    rw [hπ_sY (f c₀)]
    have hmul : (StructureSheaf.toStalk (κ → Γ0) zp).hom (Pi.constRingHom κ Γ0 (f c₀)) *
          (StructureSheaf.toStalk (κ → Γ0) zp).hom e₀ =
        (StructureSheaf.toStalk (κ → Γ0) zp).hom f *
          (StructureSheaf.toStalk (κ → Γ0) zp).hom e₀ := by
      rw [← map_mul, ← map_mul, ← he₀_mul f]
    exact (IsLocalization.map_units (M := zp.asIdeal.primeCompl)
      ((structurePresheafInCommRingCat (κ → Γ0)).stalk zp) ⟨e₀, hc₀⟩).mul_left_injective hmul
  have hloc : IsLocalHom σ :=
    ⟨fun {β} hβ ↦ by
      have := hβ.map (iBdry.stalkMap z).hom
      rwa [show (iBdry.stalkMap z).hom (σ β) = β from RingHom.congr_fun hsec β] at this⟩
  refine ⟨σ, hloc, hsec, fun r ↦ ?_⟩
  rw [← hsY_germ r, hπ_sY r]
  exact hσ_toStalk (Pi.constRingHom κ Γ0 r)

lemma tilde_germ_toOpen_eq_toStalk {R : CommRingCat} (M : ModuleCat R)
    (U : (Spec R).Opens) (x : Spec R) (hx : x ∈ U) (m : M) :
    (tilde M).presheaf.germ U x hx ((tilde.toOpen M U).hom m) = (tilde.toStalk M x).hom m :=
  TopCat.Presheaf.germ_res_apply (tilde M).presheaf (homOfLE (le_top : U ≤ ⊤)) x hx
    ((tilde.toOpen M ⊤).hom m)

/-- Base-ring-to-stalk ring homomorphism `R →+* (Spec R).presheaf.stalk x`. -/
def specToStalk (R : CommRingCat) (x : Spec R) : R →+* (Spec R).presheaf.stalk x :=
  (StructureSheaf.toStalk R x).hom

lemma tilde_stalk_toStalk_smul {R : CommRingCat} (M : ModuleCat R) (x : Spec R)
    (a : R) (s : (tilde M).presheaf.stalk x) :
    specToStalk R x a • s = a • s := by
  change (Spec R).presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)
      ((Scheme.ΓSpecIso R).inv a) • s = (Spec R).baseRingToStalk R x a • s
  congr 1
  simp [Scheme.baseRingToStalk_apply]
  congr 1
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R R))) a

lemma map_maximalIdeal_pow_le {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] (n : ℕ)
    {a : A} (ha : a ∈ (IsLocalRing.maximalIdeal A) ^ n) :
    f a ∈ (IsLocalRing.maximalIdeal B) ^ n := by
  have h1 : f a ∈ ((IsLocalRing.maximalIdeal A) ^ n).map f := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le f) n h1

end StalkSectionHelpers

end Lib.HilbertModularForms.Silliman.DegreeOne
