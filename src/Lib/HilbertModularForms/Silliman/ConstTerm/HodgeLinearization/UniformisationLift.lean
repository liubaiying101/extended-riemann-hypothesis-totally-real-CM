module

public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma

/-!
# Analytic Lifts of Additive Morphisms Between Uniformised Complex Group Schemes

1. `uniformisation_lift_exists`: every additive morphism `j : A₁ ⟶ A₂` over `Spec ℂ` between
   uniformised complex group schemes lifts to a continuous `ℂ`-linear map `Φ : V₁ →L[ℂ] V₂` with
   `u₂.expMap (Φ z) = u₁.expMap z ≫ j` and `Φ(u₁.lattice) ⊆ u₂.lattice`.
2. `uniformisation_lift_unique`: such a `ℂ`-linear lift is unique.
3. `uniformisation_hom_ext` & `uniformisation_eq_id_of_lift_eq_id`: if `j : A ⟶ A` acts trivially
   on `u.expMap z` for all `z : V`, then `j = 𝟙 A`.
4. `isAdditive_iso_inv` & `isAdditive_comp`: closure of `IsAdditive` under inverses and composition.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  Over Topology Filter
open New New.Variety

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section AdditiveHelpers

variable {S : Scheme.{0}}

/-- The inverse of an additive isomorphism of commutative group objects is additive. -/
lemma isAdditive_iso_inv {A B : Over S} [AddObj A] [AddObj B]
    (f : A ≅ B) [IsAdditive f.hom] : IsAdditive f.inv :=
  isAdditive_of_universal <| (cancel_mono f.hom).1 <| by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, add_comp,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.comp_id]

/-- The composition of two additive morphisms of commutative group objects is additive. -/
lemma isAdditive_comp {A B C : Over S} [AddObj A] [AddObj B] [AddObj C]
    (f : A ⟶ B) (g : B ⟶ C) [IsAdditive f] [IsAdditive g] : IsAdditive (f ≫ g) :=
  isAdditive_of_universal <| by
    rw [← Category.assoc, add_comp, add_comp, Category.assoc, Category.assoc]

end AdditiveHelpers

section UniformisationLift

variable {A A₁ A₂ : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [AddObj A₁] [AddObj A₂]
  {V V₁ V₂ : Type} [FinComplexSpace V] [FinComplexSpace V₁] [FinComplexSpace V₂]

/-- Every additive morphism `j : A₁ ⟶ A₂` over `Spec ℂ` between uniformised complex group schemes
lifts to a continuous `ℂ`-linear map `Φ : V₁ →L[ℂ] V₂` with `u₂.expMap (Φ z) = u₁.expMap z ≫ j`
and `Φ(u₁.lattice) ⊆ u₂.lattice`. -/
theorem uniformisation_lift_exists (u₁ : Uniformisation A₁ V₁) (u₂ : Uniformisation A₂ V₂)
    (j : A₁ ⟶ A₂) [IsAdditive j] :
    ∃ Φ : V₁ →L[ℂ] V₂,
      (∀ z : V₁, u₂.expMap (Φ z) = u₁.expMap z ≫ j) ∧
      (∀ l ∈ u₁.lattice, Φ l ∈ u₂.lattice) := by
  let γ : V₁ →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A₂) :=
    AddMonoidHom.mk' (fun z ↦ u₁.expMap z ≫ j) fun x y ↦ by rw [map_add, add_comp]
  have h_atGen : atGeneric γ = fun z : V₁ ↦ atGeneric u₁.expMap z ≫ j.left := by
    funext z
    rfl
  have h_hol : HolomorphicAt (atGeneric γ) 0 := by
    rw [h_atGen]
    exact (u₁.holomorphicAt 0).comp_hom j.left
  obtain ⟨Φ, hΦ⟩ := u₂.universal γ h_hol
  refine ⟨Φ, hΦ, fun l hl ↦ ?_⟩
  rw [u₂.eq_zero_iff, hΦ l]
  change u₁.expMap l ≫ j = 0
  rw [(u₁.eq_zero_iff l).mp hl]
  exact AddMonObj.zero_comp j

/-- Two continuous `ℂ`-linear lifts of the same map into a uniformised complex group scheme are
equal. -/
theorem uniformisation_lift_unique (u₂ : Uniformisation A₂ V₂) {Φ₁ Φ₂ : V₁ →L[ℂ] V₂}
    (h : ∀ z : V₁, u₂.expMap (Φ₁ z) = u₂.expMap (Φ₂ z)) : Φ₁ = Φ₂ := by
  ext z
  set w : V₂ := Φ₁ z - Φ₂ z
  suffices hw : w = 0 from sub_eq_zero.mp hw
  have hmem : ∀ t : ℝ, t • w ∈ u₂.lattice := fun t ↦ by
    rw [u₂.eq_zero_iff]
    have ht : t • w = Φ₁ (t • z) - Φ₂ (t • z) := by
      simp only [w, smul_sub, ← Complex.coe_smul, map_smul]
    rw [ht, map_sub, h (t • z), sub_self]
  have hopen : IsOpen ({(0 : u₂.lattice)} : Set u₂.lattice) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU_open, hU_pre⟩ := hopen
  have h0U : (0 : V₂) ∈ U := by
    have h0 : (0 : u₂.lattice) ∈ (Subtype.val ⁻¹' U : Set u₂.lattice) := by
      rw [hU_pre]; exact Set.mem_singleton 0
    exact h0
  have hcont : Continuous fun t : ℝ ↦ t • w := continuous_id.smul continuous_const
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • w ∈ U :=
    hcont.continuousAt.eventually (by simpa using hU_open.mem_nhds h0U)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  have hhalf : (δ / 2 : ℝ) • w ∈ U := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have hsub_mem : (⟨(δ / 2 : ℝ) • w, hmem (δ / 2)⟩ : u₂.lattice) ∈
      (Subtype.val ⁻¹' U : Set u₂.lattice) := hhalf
  rw [hU_pre, Set.mem_singleton_iff] at hsub_mem
  have hsmul0 : (δ / 2 : ℝ) • w = 0 := congrArg Subtype.val hsub_mem
  exact (smul_eq_zero.mp hsmul0).resolve_left (half_pos hδ_pos).ne'

/-- Two `Over (Spec ℂ)` morphisms out of a smooth proper uniformised complex group scheme into a
separated target that agree on all `u.expMap z` are equal. -/
theorem uniformisation_hom_ext [Smooth A.hom] [IsProper A.hom] (u : Uniformisation A V)
    {G : Over (Spec (CommRingCat.of ℂ))} [IsSeparated G.hom] {f g : A ⟶ G}
    (h : ∀ z : V, u.expMap z ≫ f = u.expMap z ≫ g) : f = g := by
  have hunit (x : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x :=
    OverMorphism.ext (by simp [ValuativeArc.genericPt])
  refine (isSeparatingFamily_atGeneric_of_surjective u.surjective).hom_ext fun z ↦ ?_
  simpa only [hunit] using h z

/-- If an endomorphism `j : A ⟶ A` of a smooth proper uniformised complex group scheme fixes every
point `u.expMap z`, then `j = 𝟙 A`. -/
theorem uniformisation_eq_id_of_lift_eq_id [Smooth A.hom] [IsProper A.hom]
    (u : Uniformisation A V) {j : A ⟶ A} (h : ∀ z : V, u.expMap z ≫ j = u.expMap z) :
    j = 𝟙 A :=
  uniformisation_hom_ext u fun z ↦ by rw [Category.comp_id]; exact h z

end UniformisationLift

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
