module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicCoverBase
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.RingTheory.Affinoid.SupSeminorm
public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicLaurentLimit
import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Cover.Open

/-!
# Affinoid Cover and Local Analytic-to-Algebraic Charts on `T_1`

Constructs a finite affine open cover `{W α}_{α : Fin M}` of the smooth group scheme `𝒜` around
the special-fiber split torus `j : T_k ⟶ 𝒜_k`, indexed by integral poly-torus elements
`h α ∈ UnitTorusInt V E g` whose reductions mod `ϖ` generate the unit ideal, and lifts the
formal Laurent maps to `K`-algebra / scheme morphisms:
* `TorusAffineCoverData`, `exists_torusAffineCover`
* `TorusAffineCoverData.h_span_poly`, `TorusAffineCoverData.exists_one_le_pointNorm`
* `TorusAffineCoverData.chartTruncHom`, `TorusAffineCoverData.chartBallHom`
* `TorusAffineCoverData.chartMorph`, `TorusAffineCoverData.chartMorph_over`
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section NormedUnit

private lemma isUnit_one_sub_of_norm_lt_one {A : Type*} [NormedCommRing A] [NormOneClass A]
    [CompleteSpace A] {x : A} (hx : ‖x‖ < 1) : IsUnit (1 - x) := by
  have hsum : Summable (fun n : ℕ ↦ x ^ n) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx) fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact norm_pow_le' x (Nat.pos_of_ne_zero hn)
  have hmul : (1 - x) * (∑' n : ℕ, x ^ n) = 1 := by
    rw [sub_mul, _root_.one_mul, ← hsum.tsum_mul_left]
    have hshift : (∑' n : ℕ, x * x ^ n) = ∑' n : ℕ, x ^ (n + 1) := by
      congr 1; ext n; rw [pow_succ']
    rw [hshift, sub_eq_iff_eq_add', eq_comm, add_comm]
    simpa [pow_zero] using hsum.tsum_eq_zero_add.symm
  exact IsUnit.of_mul_eq_one (∑' n : ℕ, x ^ n) hmul

end NormedUnit

section Cover

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
  (E : Type) [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ}
  (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] [Smooth 𝒜.hom]
  (ϖ : V) (hϖ : Irreducible ϖ)
  (j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜)
  [IsOpenImmersion j.left] [IsMonHom j]

/-- Finite affine cover of the special-fiber split torus `j : T_k ⟶ 𝒜_k` by affine opens
`W α ⊆ 𝒜.left` corresponding to `D(h α mod ϖ)` on `T_k`. -/
structure TorusAffineCoverData where
  M : ℕ
  M_pos : 0 < M
  W : Fin M → 𝒜.left.Opens
  W_affine : ∀ α, IsAffineOpen (W α)
  h : Fin M → UnitTorusInt V E g
  h_span_trunc : Ideal.span (Set.range fun α ↦ unitTorusIntToTrunc hϖ 0 (h α)) = ⊤
  h_range0 : ∀ α,
    Set.range (torusAwayMap 𝒜 ϖ hϖ j 0 (h α) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j 0) ⊆ W α

/-- Existence of a `TorusAffineCoverData` covering the special-fiber split torus. -/
theorem exists_torusAffineCover : Nonempty (TorusAffineCoverData E 𝒜 ϖ hϖ j) := by
  classical
  let incl0 : Spec Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) ⟶ 𝒜.left :=
    (torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.inv ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j 0
  have hcov := Scheme.Hom.span_basicOpen_range_subset_affine_eq_top incl0
  change Ideal.span {a : Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) | ∃ U : 𝒜.left.Opens,
    IsAffineOpen U ∧ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) (Localization.Away a))) ≫ incl0) ⊆ U} = ⊤ at hcov
  have h1 : (1 : Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤)) ∈ _ := hcov.symm ▸ Submodule.mem_top
  obtain ⟨n, c, fsub, hsum⟩ := Submodule.mem_span_set'.mp h1
  let f : Fin n → Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) := fun α ↦ (fsub α).1
  have hf_prop : ∀ α, ∃ W : 𝒜.left.Opens, IsAffineOpen W ∧
      Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) (Localization.Away (f α)))) ≫ incl0) ⊆ W :=
    fun α ↦ (fsub α).2
  have hs_span : Ideal.span (Set.range f) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.sum_mem _ fun α _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α, rfl⟩)
  have hR0_nt : Nontrivial (TruncRing ϖ 0) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have hmem : (1 : V) ∈ Ideal.span ({ϖ ^ 1} : Set V) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one, ← map_zero (Ideal.Quotient.mk _)]
      exact h01.symm
    rw [Ideal.mem_span_singleton, pow_one] at hmem
    exact hϖ.not_isUnit (isUnit_of_dvd_one hmem)
  have hM0_nt : Nontrivial (MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ))) :=
    ⟨⟨0, 1, fun h ↦ by
      have := congrArg (fun p : MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ)) ↦ p.coeff 1) h
      simp at this⟩⟩
  have hΓ_nt : Nontrivial Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) :=
    ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm.injective.nontrivial
  have hn_pos : 0 < n := by
    by_contra! h0
    have : IsEmpty (Fin n) := ⟨fun α ↦ by have := α.isLt; omega⟩
    rw [Set.range_eq_empty, Ideal.span_empty] at hs_span
    have h1mem : (1 : Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤)) ∈ (⊥ : Ideal _) :=
      hs_span ▸ Submodule.mem_top
    exact zero_ne_one (Ideal.mem_bot.mp h1mem).symm
  choose W hW_aff hW_sub using hf_prop
  have hf_lift : ∀ α, ∃ hα : UnitTorusInt V E g,
      ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm (unitTorusIntToTrunc hϖ 0 hα) = f α := by
    intro α
    obtain ⟨hα, hhα⟩ := unitTorusIntToTrunc_surjective (V := V) (E := E) hϖ (g := g) 0
      ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0 (f α))
    exact ⟨hα, by rw [hhα, AlgEquiv.symm_apply_apply]⟩
  choose h hh using hf_lift
  refine ⟨⟨n, hn_pos, W, hW_aff, h, ?_, ?_⟩⟩
  · have h1_f : (1 : Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤)) ∈ Ideal.span (Set.range f) :=
      hs_span ▸ Submodule.mem_top
    obtain ⟨d, hd⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1_f
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
    let eqv := ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).toRingEquiv
    refine ⟨fun α ↦ eqv (d α), ?_⟩
    have := congrArg eqv hd
    rw [map_sum, map_one] at this
    refine Eq.trans (Finset.sum_congr rfl fun α _ ↦ ?_) this
    rw [map_mul]
    have hα_eq : eqv (f α) = unitTorusIntToTrunc hϖ 0 (h α) := by
      dsimp [eqv]; rw [← hh α]; exact ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).apply_symm_apply _
    rw [hα_eq]
  · intro α
    let eqv := ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).toRingEquiv
    have hfx : eqv (f α) = unitTorusIntToTrunc hϖ 0 (h α) := by
      dsimp [eqv]; rw [← hh α]; exact ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).apply_symm_apply _
    let φ : Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) →+*
        Localization.Away (unitTorusIntToTrunc hϖ 0 (h α)) :=
      (algebraMap _ (Localization.Away (unitTorusIntToTrunc hϖ 0 (h α)))).comp eqv.toRingHom
    have hu : IsUnit (φ (f α)) := by
      dsimp [φ]; rw [hfx]; exact IsLocalization.Away.algebraMap_isUnit _
    let ψ : Localization.Away (f α) →+* Localization.Away (unitTorusIntToTrunc hϖ 0 (h α)) :=
      IsLocalization.Away.lift (f α) hu
    have hfac_ring : φ = ψ.comp (algebraMap Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤)
        (Localization.Away (f α))) := by
      ext z
      change (algebraMap _ (Localization.Away (unitTorusIntToTrunc hϖ 0 (h α)))) (eqv z) =
        ψ (algebraMap _ (Localization.Away (f α)) z)
      rw [IsLocalization.Away.lift_eq]; rfl
    have hmap : torusAwayMap 𝒜 ϖ hϖ j 0 (h α) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j 0 =
        Spec.map (CommRingCat.ofHom ψ) ≫
          (Spec.map (CommRingCat.ofHom
            (algebraMap Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) (Localization.Away (f α)))) ≫ incl0) := by
      change (Spec.map (CommRingCat.ofHom φ) ≫
          (torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.inv) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j 0 = _
      rw [hfac_ring, CommRingCat.ofHom_comp, Spec.map_comp]
      simp [incl0, Category.assoc]
    rintro _ ⟨x, rfl⟩
    rw [hmap, Scheme.Hom.comp_apply]
    exact hW_sub α ⟨Spec.map (CommRingCat.ofHom ψ) x, rfl⟩

end Cover
section CoverProps

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
  [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ}
  {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] [Smooth 𝒜.hom]
  {ϖ : V} {hϖ : Irreducible ϖ}
  {j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜}
  [IsOpenImmersion j.left] [IsMonHom j]

namespace TorusAffineCoverData

/-- Lift of the mod-`ϖ` Bezout relation to `UnitTorusInt V E g` with norm `≤ 1/2` error. -/
theorem exists_unitTorusInt_bezout_approx (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) :
    ∃ u : Fin C.M → UnitTorusInt V E g,
      ‖(∑ α : Fin C.M, (u α).1 * (C.h α).1) - 1‖ ≤ (1 / 2 : ℝ) := by
  classical
  have h1 : (1 : MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ))) ∈
      Ideal.span (Set.range fun α ↦ unitTorusIntToTrunc hϖ 0 (C.h α)) :=
    C.h_span_trunc ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have hsum_trunc : ∑ α : Fin C.M, c α * unitTorusIntToTrunc hϖ 0 (C.h α) = 1 := hc
  have hlift : ∀ α, ∃ uα : UnitTorusInt V E g, unitTorusIntToTrunc hϖ 0 uα = c α :=
    fun α ↦ unitTorusIntToTrunc_surjective (V := V) (E := E) hϖ (g := g) 0 (c α)
  choose u hu using hlift
  refine ⟨u, ?_⟩
  have hzero : unitTorusIntToTrunc hϖ 0 (∑ α : Fin C.M, u α * C.h α - 1) = 0 := by
    rw [map_sub, map_sum, map_one]
    have hsum_eq : ∑ α : Fin C.M, unitTorusIntToTrunc hϖ 0 (u α * C.h α) =
        ∑ α : Fin C.M, c α * unitTorusIntToTrunc hϖ 0 (C.h α) :=
      Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, hu α]
    rw [hsum_eq, hsum_trunc, sub_self]
  have hle := (unitTorusIntToTrunc_eq_zero_iff hϖ 0 (∑ α : Fin C.M, u α * C.h α - 1)).mp hzero
  have hval : (∑ α : Fin C.M, u α * C.h α - 1 : UnitTorusInt V E g).1 =
      ∑ α : Fin C.M, (u α).1 * (C.h α).1 - 1 := by
    rw [Subalgebra.coe_sub, Subalgebra.coe_one]
    change (UnitTorusInt V E g).subtype (∑ α : Fin C.M, u α * C.h α) - 1 = _
    rw [map_sum]; rfl
  rw [hval] at hle
  exact hle.trans_eq (by norm_num)

/-- The poly-torus elements `(C.h α).1` generate the unit ideal in `Polyannulus (DVRFrac V E) g (unit g)`. -/
theorem h_span_poly (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) :
    Ideal.span (Set.range fun α ↦ (C.h α).1) = ⊤ := by
  obtain ⟨u, hu⟩ := C.exists_unitTorusInt_bezout_approx
  let s : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) :=
    ∑ α : Fin C.M, (u α).1 * (C.h α).1
  have hunit : IsUnit s := by
    have hlt : ‖(1 : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) - s‖ < 1 := by
      rw [norm_sub_rev]; exact hu.trans_lt (by norm_num)
    simpa [s] using isUnit_one_sub_of_norm_lt_one hlt
  rw [Ideal.eq_top_iff_one]
  have hs_mem : s ∈ Ideal.span (Set.range fun α ↦ (C.h α).1) :=
    Ideal.sum_mem _ fun α _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α, rfl⟩)
  simpa using Ideal.mul_mem_left _ (↑hunit.unit⁻¹ : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) hs_mem

private lemma exists_pointNorm_le_finset_sum {A : Type*} [CommRing A] [Algebra (DVRFrac V E) A]
    (hA : IsAffinoidAlgebra (DVRFrac V E) A) (x : MaximalSpectrum A)
    {I : Type*} (s : Finset I) (hs : s.Nonempty) (f : I → A) :
    ∃ a ∈ s, pointNorm (DVRFrac V E) x (∑ i ∈ s, f i) ≤ pointNorm (DVRFrac V E) x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hbt, hble⟩ := ih ht
      rcases le_total (pointNorm (DVRFrac V E) x (f a)) (pointNorm (DVRFrac V E) x (∑ i ∈ t, f i)) with h | h
      · refine ⟨b, Finset.mem_insert_of_mem hbt, ?_⟩
        rw [Finset.sum_insert ha]; exact (hA.pointNorm_add_le x _ _).trans ((max_eq_right h).le.trans hble)
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        rw [Finset.sum_insert ha]; exact (hA.pointNorm_add_le x _ _).trans (max_le le_rfl h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]; exact ⟨a, Finset.mem_singleton_self a, by simp⟩

/-- At every classical point of `Polyannulus (DVRFrac V E) g (unit g)`, some `(C.h α).1` has
pointwise norm equal to `1`. -/
theorem exists_pointNorm_eq_one (C : TorusAffineCoverData E 𝒜 ϖ hϖ j)
    (x : MaximalSpectrum (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) :
    ∃ α : Fin C.M, pointNorm (DVRFrac V E) x ((C.h α).1 : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) = 1 := by
  have hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  obtain ⟨u, hu⟩ := C.exists_unitTorusInt_bezout_approx
  let s : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) :=
    ∑ α : Fin C.M, (u α).1 * (C.h α).1
  have hs_norm : pointNorm (DVRFrac V E) x s = 1 := by
    have hdiff : pointNorm (DVRFrac V E) x (s - 1) < 1 :=
      (hA.pointNorm_le_norm x _).trans_lt (hu.trans_lt (by norm_num))
    have hle : pointNorm (DVRFrac V E) x s ≤ 1 := by
      rw [show s = 1 + (s - 1) by ring]; exact (hA.pointNorm_add_le x 1 (s - 1)).trans (max_le (by simp) hdiff.le)
    have hge : 1 ≤ pointNorm (DVRFrac V E) x s := by
      have htri : (1 : ℝ) ≤ max (pointNorm (DVRFrac V E) x s) (pointNorm (DVRFrac V E) x (-(s - 1))) :=
        calc (1 : ℝ) = pointNorm (DVRFrac V E) x (1 : _) := (pointNorm_one).symm
          _ = pointNorm (DVRFrac V E) x (s + (-(s - 1))) := by ring_nf
          _ ≤ _ := hA.pointNorm_add_le x s (-(s - 1))
      have hneg : pointNorm (DVRFrac V E) x (-(s - 1)) = pointNorm (DVRFrac V E) x (s - 1) := by
        rw [show -(s - 1) = algebraMap (DVRFrac V E) _ (-1) * (s - 1) by rw [map_neg, map_one, neg_mul, _root_.one_mul],
          hA.pointNorm_mul, pointNorm_algebraMap, norm_neg, norm_one, _root_.one_mul]
      exact (le_max_iff.mp (hneg ▸ htri)).resolve_right (not_le_of_gt hdiff)
    exact le_antisymm hle hge
  obtain ⟨α, _, hα⟩ := exists_pointNorm_le_finset_sum hA x Finset.univ ⟨⟨0, C.M_pos⟩, Finset.mem_univ _⟩
    (fun α ↦ (u α).1 * (C.h α).1)
  refine ⟨α, le_antisymm ((hA.pointNorm_le_norm x _).trans (C.h α).2) ?_⟩
  calc (1 : ℝ) = pointNorm (DVRFrac V E) x s := hs_norm.symm
    _ ≤ pointNorm (DVRFrac V E) x ((u α).1 * (C.h α).1) := hα
    _ = pointNorm (DVRFrac V E) x (u α).1 * pointNorm (DVRFrac V E) x (C.h α).1 := hA.pointNorm_mul x _ _
    _ ≤ 1 * pointNorm (DVRFrac V E) x (C.h α).1 :=
      mul_le_mul_of_nonneg_right ((hA.pointNorm_le_norm x _).trans (u α).2) (pointNorm_nonneg _)
    _ = pointNorm (DVRFrac V E) x (C.h α).1 := _root_.one_mul _

private lemma overGrp_isoSpec_inv_over {R : Type} [CommRing R] (G : Over (Spec (.of R)))
    [GrpObj G] [IsAffine G.left] :
    let _ := overGrpAlgebra G
    G.left.isoSpec.inv ≫ G.hom = Spec.algebraMap R Γ(G.left, ⊤) := by
  let _ := overGrpAlgebra G
  have hhom_left : (overGrpIsoHopfSpec G).hom.hom.hom.left = G.left.isoSpec.hom := by
    rcases G with ⟨X, ⟨⟨⟩⟩, f⟩
    let _ : X.Over (Spec (.of R)) := ⟨f⟩
    let _ : GrpObj (X.asOver (Spec (.of R))) := ‹GrpObj _›
    change (eqToHom rfl : Grp.mk (X.asOver (Spec (.of R))) ⟶ _).hom.hom.left ≫
        (CommRingCat.globalSectionsSpecIso (.of R) X).hom.hom.hom.left = X.isoSpec.hom
    rw [eqToHom_refl, CommRingCat.globalSectionsSpecIso_hom_left]
    exact Category.id_comp X.isoSpec.hom
  have hw := Over.w (overGrpIsoHopfSpec G).hom.hom.hom
  rw [hhom_left] at hw
  change G.left.isoSpec.hom ≫ Spec.algebraMap R Γ(G.left, ⊤) = G.hom at hw
  have hspec := congrArg (G.left.isoSpec.inv ≫ ·) hw
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hspec
  exact hspec.symm

lemma torusAwayMap_inclToA_over (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) (n : ℕ) :
    (torusAwayMap 𝒜 ϖ hϖ j n (C.h α) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n) ≫ 𝒜.hom =
      Spec.algebraMap V (Localization.Away (unitTorusIntToTrunc hϖ n (C.h α))) := by
  rw [Category.assoc, torusOpenLiftInclToA_w]; dsimp only [torusAwayMap]; rw [Category.assoc]
  have hUn : (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv ≫ (torusOpenLift 𝒜 ϖ hϖ j n).hom =
      let _ := instAlgebraTruncRingTorusOpenLiftGamma 𝒜 ϖ hϖ j n
      Spec.algebraMap (TruncRing ϖ n) Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤) :=
    overGrp_isoSpec_inv_over (torusOpenLift 𝒜 ϖ hϖ j n)
  rw [← Category.assoc ((torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv) ((torusOpenLift 𝒜 ϖ hϖ j n).hom),
    hUn, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext v
  change (algebraMap _ (Localization.Away (unitTorusIntToTrunc hϖ n (C.h α))))
    (((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n) (algebraMap (TruncRing ϖ n) _ (algebraMap V (TruncRing ϖ n) v))) = _
  rw [AlgEquiv.commutes]; rfl

def algHomOfRangeSubsetFromSpecV {V B : Type} [CommRing V] [CommRing B] [Algebra V B]
    (𝒜 : Over (Spec (CommRingCat.of V))) {W₀ : 𝒜.left.Opens} (hW₀ : IsAffineOpen W₀)
    (f : Spec (.of B) ⟶ 𝒜.left) (hf_over : f ≫ 𝒜.hom = Spec.algebraMap V B) (hf_range : Set.range f ⊆ W₀) :
    letI := 𝒜.hom.sectionsAlgebra W₀
    { φ : Γ(𝒜.left, W₀) →ₐ[V] B // Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hW₀.fromSpec = f } := by
  letI := 𝒜.hom.sectionsAlgebra W₀
  have hrf : Set.range f ⊆ Set.range hW₀.fromSpec := by
    rintro _ ⟨x, rfl⟩; exact Scheme.Hom.mem_opensRange.mp (hW₀.opensRange_fromSpec.symm ▸ hf_range ⟨x, rfl⟩)
  let l := IsOpenImmersion.lift hW₀.fromSpec f hrf
  have hl_fac : l ≫ hW₀.fromSpec = f := IsOpenImmersion.lift_fac hW₀.fromSpec f hrf
  have hl_over : l ≫ Spec.algebraMap V Γ(𝒜.left, W₀) = Spec.algebraMap V B := by
    change l ≫ Spec.map (CommRingCat.ofHom (@algebraMap V Γ(𝒜.left, W₀) _ _ (𝒜.hom.sectionsAlgebra W₀))) = Spec.algebraMap V B
    rw [← 𝒜.hom.fromSpec_toSpec hW₀, ← Category.assoc, hl_fac, hf_over]
  exact ⟨Spec.homEquivAlgHom ⟨l, hl_over⟩, by
    have hspec : Spec.map (CommRingCat.ofHom (Spec.homEquivAlgHom ⟨l, hl_over⟩).toRingHom) = l := by
      rw [← Spec.homEquivAlgHom_symm_apply_val, Equiv.symm_apply_apply]
    rw [hspec, hl_fac]⟩

/-- Truncated `V`-algebra homomorphism `Γ(𝒜.left, C.W α) →ₐ[V] Localization.Away (unitTorusIntToTrunc hϖ n (C.h α))`. -/
def chartTruncHom (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) (n : ℕ) :
    letI := 𝒜.hom.sectionsAlgebra (C.W α); Γ(𝒜.left, C.W α) →ₐ[V] Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)) :=
  letI := 𝒜.hom.sectionsAlgebra (C.W α)
  (algHomOfRangeSubsetFromSpecV 𝒜 (C.W_affine α) (torusAwayMap 𝒜 ϖ hϖ j n (C.h α) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n)
    (C.torusAwayMap_inclToA_over α n) (range_torusAwayMap_subset_of_zero 𝒜 ϖ hϖ j (C.h_range0 α) n)).1

lemma chartTruncHom_spec (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) (n : ℕ) :
    letI := 𝒜.hom.sectionsAlgebra (C.W α)
    Spec.map (CommRingCat.ofHom (C.chartTruncHom α n).toRingHom) ≫ (C.W_affine α).fromSpec =
      torusAwayMap 𝒜 ϖ hϖ j n (C.h α) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n :=
  letI := 𝒜.hom.sectionsAlgebra (C.W α)
  (algHomOfRangeSubsetFromSpecV 𝒜 (C.W_affine α) (torusAwayMap 𝒜 ϖ hϖ j n (C.h α) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n)
    (C.torusAwayMap_inclToA_over α n) (range_torusAwayMap_subset_of_zero 𝒜 ϖ hϖ j (C.h_range0 α) n)).2

/-- Compatibility of `chartTruncHom` across truncation levels `n + 1 ↦ n`. -/
lemma chartTruncHom_compat (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) (n : ℕ) (b : Γ(𝒜.left, C.W α)) :
    laurentTruncFactor hϖ n (C.h α) (C.chartTruncHom α (n + 1) b) = C.chartTruncHom α n b := by
  let _ := 𝒜.hom.sectionsAlgebra (C.W α)
  let φ₁ : Γ(𝒜.left, C.W α) →ₐ[V] Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)) :=
    (laurentTruncFactor hϖ n (C.h α)).comp (C.chartTruncHom α (n + 1))
  let g := torusAwayMap 𝒜 ϖ hϖ j n (C.h α) ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n
  have hg : Set.range g ⊆ Set.range (C.W_affine α).fromSpec := by
    rintro _ ⟨y, rfl⟩; exact Scheme.Hom.mem_opensRange.mp ((C.W_affine α).opensRange_fromSpec.symm ▸
      range_torusAwayMap_subset_of_zero 𝒜 ϖ hϖ j (C.h_range0 α) n ⟨y, rfl⟩)
  have h1 : Spec.map (CommRingCat.ofHom φ₁.toRingHom) ≫ (C.W_affine α).fromSpec = g := by
    dsimp [φ₁, g]; rw [AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    change Spec.map (CommRingCat.ofHom (laurentTruncFactor hϖ n (C.h α)).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (C.chartTruncHom α (n + 1)).toRingHom) ≫ (C.W_affine α).fromSpec) = _
    rw [C.chartTruncHom_spec α (n + 1), ← Category.assoc, torusAwayMap_compat, Category.assoc, torusOpenLiftStepMap_comp_inclToA]
  have hl1 := IsOpenImmersion.lift_uniq (C.W_affine α).fromSpec g hg (Spec.map (CommRingCat.ofHom φ₁.toRingHom)) h1
  have hl2 := IsOpenImmersion.lift_uniq (C.W_affine α).fromSpec g hg
    (Spec.map (CommRingCat.ofHom (C.chartTruncHom α n).toRingHom)) (C.chartTruncHom_spec α n)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective (hl1.trans hl2.symm))) b

/-- Unique lifted `V`-algebra map `Γ(𝒜.left, C.W α) →ₐ[V] LaurentAwayBall (C.h α)`. -/
def chartBallHom (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) :
    letI := 𝒜.hom.sectionsAlgebra (C.W α); Γ(𝒜.left, C.W α) →ₐ[V] LaurentAwayBall (C.h α) :=
  letI := 𝒜.hom.sectionsAlgebra (C.W α)
  (existsUnique_toLaurentAwayBall_of_compat hϖ (C.h α) (C.chartTruncHom α) (C.chartTruncHom_compat α)).exists.choose

lemma chartBallHom_spec (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) (n : ℕ) :
    letI := 𝒜.hom.sectionsAlgebra (C.W α)
    (laurentAwayBallToTrunc hϖ n (C.h α)).comp (C.chartBallHom α) = C.chartTruncHom α n :=
  letI := 𝒜.hom.sectionsAlgebra (C.W α)
  (existsUnique_toLaurentAwayBall_of_compat hϖ (C.h α) (C.chartTruncHom α) (C.chartTruncHom_compat α)).exists.choose_spec n

/-- Generic-fiber chart morphism `Spec (LaurentAway (C.h α)) ⟶ A_E.left`. -/
def chartMorph (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) :
    Spec (.of (LaurentAway (C.h α))) ⟶ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left :=
  letI := 𝒜.hom.sectionsAlgebra (C.W α)
  let fBall : Γ(𝒜.left, C.W α) →+* LaurentAway (C.h α) := RingHom.comp (LaurentAwayBall (C.h α)).subtype (C.chartBallHom α).toRingHom
  let fE : E →+* LaurentAway (C.h α) := (algebraMap (DVRFrac V E) (LaurentAway (C.h α))).comp (WithVal.equiv (dvrValuation V E)).symm.toRingHom
  Limits.pullback.lift (Spec.map (CommRingCat.ofHom fBall) ≫ (C.W_affine α).fromSpec) (Spec.map (CommRingCat.ofHom fE)) (by
    rw [Category.assoc, 𝒜.hom.fromSpec_toSpec (C.W_affine α), ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext v; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fBall, fE]
    change ((C.chartBallHom α) (algebraMap V Γ(𝒜.left, C.W α) v) : LaurentAway (C.h α)) = _; rw [AlgHom.commutes]; rfl)

lemma chartMorph_over (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α : Fin C.M) :
    C.chartMorph α ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom =
      Spec.map (CommRingCat.ofHom ((algebraMap (DVRFrac V E) (LaurentAway (C.h α))).comp
        (WithVal.equiv (dvrValuation V E)).symm.toRingHom)) :=
  Limits.pullback.lift_snd _ _ _

end TorusAffineCoverData
end CoverProps
end Lib.AlgebraicGeometry.Degeneration
