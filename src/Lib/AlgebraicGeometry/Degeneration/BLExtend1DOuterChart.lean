module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DChart
public import Lib.AlgebraicGeometry.Degeneration.SwissCheeseCech
public import Lib.AlgebraicGeometry.Degeneration.SwissCheeseSetup
import Lib.AlgebraicGeometry.Degeneration.SmoothGroupChartsBase
import Lib.AlgebraicGeometry.Degeneration.SwissCheeseGlue
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# 1D Swiss-Cheese Outer Smooth Chart Extraction over a Finite Extension

* `baseChangeUnitTorusPt`: base change of a unit-circle morphism `Spec (Polyannulus K 1 (unit 1)) ⟶ A`
  along a finite complete ultrametric extension `K' / K`.
* `exists_swissCheese_outer_chart`: produces `K' / K`, the 1D Swiss-cheese cover `(b, π_ε)`, a smooth
  affine neighborhood `W' ≤ L'.opens j₀` of the identity, and an outer chart lift `ψ₀ : Γ(A', W') →ₐ[K'] SwissOuter b π_ε (unit 1)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology MonoidalCategory

namespace Lib.AlgebraicGeometry.Degeneration

section BaseChangePt

/-- Base change of a unit-circle point `u₁ : Spec (Polyannulus K 1 (unit 1)) ⟶ A` along `K → K'`. -/
def baseChangeUnitTorusPt (K K' : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NontriviallyNormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    [NormedAlgebra K K'] (A : Over (Spec (CommRingCat.of K)))
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A) :
    Over.mk (Spec.algebraMap K' (Polyannulus K' 1 (PolyannulusRadii.unit 1))) ⟶
      (Over.pullback (Spec.algebraMap K K')).obj A :=
  Over.homMk (Limits.pullback.lift
      (Spec.map (CommRingCat.ofHom (polyannulusMap (L := K') (PolyannulusRadii.unit 1))) ≫ u₁.left)
      (Spec.algebraMap K' (Polyannulus K' 1 (PolyannulusRadii.unit 1))) (by
        rw [Category.assoc, u₁.w]; change _ ≫ Spec.algebraMap K _ = _; unfold Spec.algebraMap
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 2; refine RingHom.ext fun c ↦ Polyannulus.ext fun m ↦ ?_
        simp [Polyannulus.algebraMap_eq_monomial])) (Limits.pullback.lift_snd _ _ _)

private lemma baseChangeUnitTorusPt_fst (K K' : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField K'] [IsUltrametricDist K']
    [CompleteSpace K'] [NormedAlgebra K K'] (A : Over (Spec (CommRingCat.of K)))
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A) :
    (baseChangeUnitTorusPt K K' A u₁).left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K K') =
      Spec.map (CommRingCat.ofHom (polyannulusMap (L := K') (PolyannulusRadii.unit 1))) ≫ u₁.left :=
  Limits.pullback.lift_fst _ _ _

private lemma baseChangeUnitTorusPt_one (K K' : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [NontriviallyNormedField K'] [IsUltrametricDist K']
    [CompleteSpace K'] [NormedAlgebra K K'] (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A)
    (hu₁_one : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1
      (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u₁.left = (MonObj.one (X := A)).left) :
    Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1
      (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ (baseChangeUnitTorusPt K K' A u₁).left =
      (MonObj.one (X := (Over.pullback (Spec.algebraMap K K')).obj A)).left := by
  let hxK : ∀ i : Fin 1, (PolyannulusRadii.unit 1).ρ i ≤ ‖((1 : Fin 1 → Kˣ) i : K)‖ ∧
      ‖((1 : Fin 1 → Kˣ) i : K)‖ ≤ (PolyannulusRadii.unit 1).R i := fun _ ↦ by simp [PolyannulusRadii.unit]
  let hxK' : ∀ i : Fin 1, (PolyannulusRadii.unit 1).ρ i ≤ ‖((1 : Fin 1 → K'ˣ) i : K')‖ ∧
      ‖((1 : Fin 1 → K'ˣ) i : K')‖ ≤ (PolyannulusRadii.unit 1).R i := fun _ ↦ by simp [PolyannulusRadii.unit]
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, baseChangeUnitTorusPt_fst]
    have h1_fst : η[(Over.pullback (Spec.algebraMap K K')).obj A].left ≫
        Limits.pullback.fst A.hom (Spec.algebraMap K K') = Spec.algebraMap K K' ≫ η[A].left := by
      have h := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst (Spec.algebraMap K K') (Grp.mk A)
        (𝟙_ (Over (Spec (CommRingCat.of K'))))
      simp [Hom.one_def] at h; exact h
    rw [show (MonObj.one (X := (Over.pullback (Spec.algebraMap K K')).obj A)).left =
        η[(Over.pullback (Spec.algebraMap K K')).obj A].left from rfl, h1_fst,
      ← hu₁_one, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply CommRingCat.hom_ext; refine RingHom.ext fun f ↦ ?_
    change Polyannulus.eval (PolyannulusRadii.unit 1) (1 : Fin 1 → K'ˣ) hxK'
        (polyannulusMap (PolyannulusRadii.unit 1) f) =
      algebraMap K K' (Polyannulus.eval (PolyannulusRadii.unit 1) (1 : Fin 1 → Kˣ) hxK f)
    rw [Polyannulus.eval_apply, Polyannulus.eval_apply]
    have hts := ((Polyannulus.summable_evalTerm (PolyannulusRadii.unit 1) (1 : Fin 1 → Kˣ) hxK f).hasSum.map
      (algebraMap K K').toAddMonoidHom (continuous_algebraMap K K')).tsum_eq
    exact (tsum_congr fun m ↦ by simp [Algebra.algebraMap_self, polyannulusMap_coeff]).trans hts
  · rw [Category.assoc, show pullback.snd A.hom (Spec.algebraMap K K') =
        ((Over.pullback (Spec.algebraMap K K')).obj A).hom from rfl,
      (baseChangeUnitTorusPt K K' A u₁).w, Over.w η[(Over.pullback _).obj A], Over.tensorUnit_hom]
    change Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1)
        (1 : Fin 1 → K'ˣ) hxK').toRingHom) ≫ Spec.algebraMap K' _ = 𝟙 (Spec (.of K'))
    unfold Spec.algebraMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (Polyannulus.eval (PolyannulusRadii.unit 1) (1 : Fin 1 → K'ˣ) hxK').toRingHom.comp
          (algebraMap K' _) = RingHom.id K' from
        RingHom.ext fun c ↦ (Polyannulus.eval (PolyannulusRadii.unit 1) (1 : Fin 1 → K'ˣ) hxK').commutes c,
      CommRingCat.ofHom_id, Spec.map_id]

end BaseChangePt

section CuttingAndOuterChart

private lemma outer_chart_pullback_smooth {K K' : Type} [Field K] [Field K'] [Algebra K K']
    {g : ℕ} (A : Over (Spec (CommRingCat.of K))) {W : A.left.Opens} (hW : IsAffineOpen W)
    (hW_sm : (A.hom.appLE ⊤ W (fun _ _ ↦ trivial)).hom.IsStandardSmoothOfRelativeDimension g) :
    let q := Limits.pullback.fst A.hom (Spec.algebraMap K K')
    let A' := (Over.pullback (Spec.algebraMap K K')).obj A
    let W' : A'.left.Opens := q ⁻¹ᵁ W
    IsAffineOpen W' ∧
      ∃ m' : ℕ, Nonempty (letI := A'.hom.sectionsAlgebra W'; StandardSmoothChart K' Γ(A'.left, W') g m') := by
  intro q A' W'
  have : IsAffineHom (Spec.algebraMap K K') := inferInstance
  have hq_aff : IsAffineHom q :=
    AlgebraicGeometry.isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback A.hom (Spec.algebraMap K K')).flip inferInstance
  have hW' : IsAffineOpen W' := @IsAffineOpen.preimage _ _ _ hW q hq_aff
  have hW'_sm : (A'.hom.appLE ⊤ W' (fun _ _ ↦ trivial)).hom.IsStandardSmoothOfRelativeDimension g := by
    have H : IsPullback q A'.hom A.hom (Spec.algebraMap K K') := IsPullback.of_hasPullback _ _
    have hpush := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := W) (UY := W') (fun _ _ ↦ trivial)
      (fun _ _ ↦ trivial) (by simp [W'])).mp (isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := ⊤)
      (UX := W) (UY := W') (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (by simp [W']) (isAffineOpen_top _)
      (isAffineOpen_top _) hW)
    exact (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      (RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange g)).of_isPushout
      hpush.flip hW_sm
  let := A'.hom.sectionsAlgebra W'
  have : Algebra.IsStandardSmoothOfRelativeDimension g K' Γ(A'.left, W') :=
    isStandardSmoothOfRelativeDimension_sectionsAlgebra A' W' hW'_sm
  exact ⟨hW', exists_standardSmoothChart_of_isStandardSmoothOfRelativeDimension
    (K := K') (S := Γ(A'.left, W')) (g := g)⟩

private lemma cutting_elem_props {K κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [Fintype κ] {g : ℕ} (A : Over (Spec (CommRingCat.of K)))
    [GrpObj A] [IsCommMonObj A] [SmoothOfRelativeDimension g A.hom]
    (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A)
    (F₁ : κ → Polyannulus K 1 (PolyannulusRadii.unit 1))
    (hF₁_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁.left) (fun j ↦ ψ (F₁ j)))
    (hu₁_one : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1
      (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u₁.left = (MonObj.one (X := A)).left) :
    ∃ (j₀ : κ) (W : A.left.Opens) (_ : IsAffineOpen W),
      W ≤ L.opens j₀ ∧ (A.hom.appLE ⊤ W (fun _ _ ↦ trivial)).hom.IsStandardSmoothOfRelativeDimension g ∧
      ∃ (g_cut S_cut : Polyannulus K 1 (PolyannulusRadii.unit 1)),
        g_cut = F₁ j₀ * S_cut ∧ g_cut ≠ 0 ∧
        ∀ (B : Type) [CommRing B] [Algebra K B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →ₐ[K] B),
          IsUnit (ψ g_cut) → New.LandsIn (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left) W := by
  classical
  let G := (exists_groupChart_at_one (g := g) A ⊤ (TopologicalSpace.Opens.mem_top _)).some
  obtain ⟨D⟩ := nonempty_analyticGroupLogData G
  obtain ⟨j₀, b₁, hb₁_eps, hb₁_le, _, P₀, hP₀_ne, hP₀_lands⟩ :=
    exists_principal_smoothChart_at_one A L hL G D
  let P₁ := Polyannulus K 1 (PolyannulusRadii.unit 1)
  let N_deg := P₀.totalDegree
  let S_cut : P₁ := ∑ m ∈ P₀.support, algebraMap K P₁ (P₀.coeff m) *
    F₁ j₀ ^ (N_deg - m.sum fun _ n ↦ n) * ∏ k ∈ m.support, F₁ k ^ m k
  let g_cut : P₁ := F₁ j₀ * S_cut
  have hformula : ∀ (B : Type) [CommRing B] [Algebra K B] (ψ : P₁ →ₐ[K] B),
      IsUnit (ψ (F₁ j₀)) →
        ψ g_cut = ψ (F₁ j₀) ^ (N_deg + 1) *
          MvPolynomial.aeval (fun k ↦ L.transition j₀ k (.of B)
            (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left)) P₀ := by
    intro B _ _ ψ hj₀
    have hc := hF₁_coords B ψ.toRingHom
    have hterm (m : κ →₀ ℕ) (hm : m ∈ P₀.support) :
        ψ (F₁ j₀) ^ (N_deg - m.sum fun _ n ↦ n) * ∏ k ∈ m.support, ψ (F₁ k) ^ m k =
          ψ (F₁ j₀) ^ N_deg *
            ∏ k ∈ m.support, (L.transition j₀ k (.of B) (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left)) ^ m k := by
      have hprod : ∏ k ∈ m.support, ψ (F₁ k) ^ m k =
          (∏ k ∈ m.support, (L.transition j₀ k (.of B) (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left)) ^ m k) *
            ψ (F₁ j₀) ^ (m.sum fun _ n ↦ n) := by
        have htr (k : κ) : ψ (F₁ k) ^ m k =
            (L.transition j₀ k (.of B) (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left)) ^ m k *
              ψ (F₁ j₀) ^ m k :=
          (congrArg (· ^ m k) (hc.transition_mul_eq hj₀ k).symm).trans (mul_pow _ _ _)
        simp_rw [htr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
      have hle : m.sum (fun _ n ↦ n) ≤ N_deg :=
        Finset.le_sup (f := fun s : κ →₀ ℕ ↦ s.sum fun _ n ↦ n) hm
      rw [hprod, mul_left_comm, ← pow_add, Nat.sub_add_cancel hle, mul_comm]
    dsimp only [g_cut, S_cut]
    rw [map_mul, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_mul, map_prod, map_pow, AlgHom.commutes]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [mul_assoc ((algebraMap K B) (P₀.coeff m)) (ψ (F₁ j₀) ^ (N_deg - m.sum fun _ n ↦ n)),
      hterm m hm]; ring
  have hg_cut_ne : g_cut ≠ 0 := by
    let ev1 : P₁ →ₐ[K] K := Polyannulus.eval (PolyannulusRadii.unit 1) (1 : Fin 1 → Kˣ)
      (fun _ ↦ by simp [PolyannulusRadii.unit])
    have hev1_eq : Spec.map (CommRingCat.ofHom ev1.toRingHom) ≫ u₁.left = (MonObj.one (X := A)).left := hu₁_one
    have h1_lands : New.LandsIn (MonObj.one (X := A)).left (L.opens j₀) := by
      let := A.hom.sectionsAlgebra G.W₀
      have hsub : ∀ y : Spec (.of K),
          Spec.map (CommRingCat.ofHom G.eps.toRingHom) y ∈ PrimeSpectrum.basicOpen b₁ := fun y ↦
        (PrimeSpectrum.mem_basicOpen b₁ _).mpr fun hm ↦ by
          have h0 : y.asIdeal = ⊥ := (Ideal.eq_bot_or_top y.asIdeal).resolve_right y.isPrime.ne_top
          exact hb₁_eps (Ideal.mem_bot.mp (h0 ▸ Ideal.mem_comap.mp hm))
      rw [← G.fromSpec_eps]
      intro x _
      exact hb₁_le (by
        change Spec.map (CommRingCat.ofHom G.eps.toRingHom) x ∈ G.W₀_affine.fromSpec ⁻¹ᵁ A.left.basicOpen b₁
        rw [G.W₀_affine.fromSpec_preimage_basicOpen]; exact hsub x)
    have hj₀ : IsUnit (ev1 (F₁ j₀)) :=
      ((hF₁_coords K ev1.toRingHom).landsIn_iff_isUnit j₀).mp (hev1_eq ▸ h1_lands)
    intro h0
    have hev0 := congrArg ev1 h0
    rw [map_zero, hformula K ev1 hj₀, hev1_eq, mul_eq_zero, pow_eq_zero_iff (Nat.succ_ne_zero _)] at hev0
    rcases hev0 with hF0 | hP0
    · exact hj₀.ne_zero hF0
    · change MvPolynomial.eval (fun k ↦ L.transition j₀ k (.of K) (MonObj.one (X := A)).left) P₀ = 0 at hP0
      exact hP₀_ne hP0
  let W := A.left.basicOpen b₁
  have hW_sm : (A.hom.appLE ⊤ W (fun _ _ ↦ trivial)).hom.IsStandardSmoothOfRelativeDimension g := by
    have hres : (A.left.presheaf.map (homOfLE (A.left.basicOpen_le b₁)).op).hom.IsStandardSmoothOfRelativeDimension 0 := by
      let := A.hom.sectionsAlgebra G.W₀; let := A.hom.sectionsAlgebra W
      have : IsLocalization.Away b₁ Γ(A.left, W) := G.W₀_affine.isLocalization_basicOpen b₁
      rw [RingHom.IsStandardSmoothOfRelativeDimension]
      exact Algebra.IsStandardSmoothOfRelativeDimension.localization_away b₁
    rw [← zero_add g, show A.hom.appLE ⊤ W (fun _ _ ↦ trivial) =
        A.hom.appLE ⊤ G.W₀ (fun _ _ ↦ trivial) ≫
          A.left.presheaf.map (homOfLE (A.left.basicOpen_le b₁)).op from
        (Scheme.Hom.appLE_map A.hom (U := (⊤ : (Spec (.of K)).Opens)) (fun _ _ ↦ trivial)
          (homOfLE (A.left.basicOpen_le b₁)).op).symm,
      CommRingCat.hom_comp]
    exact hres.comp G.W₀_smooth
  refine ⟨j₀, W, G.W₀_affine.basicOpen b₁, hb₁_le, hW_sm, g_cut, S_cut, rfl, hg_cut_ne, fun B _ _ ψ hunit ↦ ?_⟩
  have hunit' := hunit; rw [show g_cut = F₁ j₀ * S_cut from rfl, map_mul] at hunit'
  have hj₀ : IsUnit (ψ (F₁ j₀)) := (IsUnit.mul_iff.mp hunit').1
  rw [hformula B ψ hj₀] at hunit
  have hP0_unit : IsUnit (MvPolynomial.aeval (fun k ↦ L.transition j₀ k (.of B)
      (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left)) P₀) := (IsUnit.mul_iff.mp hunit).2
  have ht_over : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left) ≫ A.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    rw [Category.assoc, u₁.w]; change Spec.map _ ≫ Spec.algebraMap K _ = Spec.map _
    unfold Spec.algebraMap; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact RingHom.ext fun c ↦ ψ.commutes c
  exact hP₀_lands B _ ht_over (((hF₁_coords B ψ.toRingHom).landsIn_iff_isUnit j₀).mpr hj₀) hP0_unit

private lemma outer_chart_lift_over_ext {K K' κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [NontriviallyNormedField K'] [IsUltrametricDist K']
    [CompleteSpace K'] [NormedAlgebra K K'] [Fintype κ] {g : ℕ}
    (A : Over (Spec (CommRingCat.of K))) (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A)
    (F₁ : κ → Polyannulus K 1 (PolyannulusRadii.unit 1)) (hF₁_span : Ideal.span (Set.range F₁) = ⊤)
    (hF₁_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁.left) (fun j ↦ ψ (F₁ j)))
    {j₀ : κ} {W : A.left.Opens} (hW : IsAffineOpen W)
    (hW_sm : (A.hom.appLE ⊤ W (fun _ _ ↦ trivial)).hom.IsStandardSmoothOfRelativeDimension g)
    {g_cut S_cut : Polyannulus K 1 (PolyannulusRadii.unit 1)} (hcut_eq : g_cut = F₁ j₀ * S_cut)
    (hg_cut_lands : ∀ (B : Type) [CommRing B] [Algebra K B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →ₐ[K] B),
      IsUnit (ψ g_cut) → New.LandsIn (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ u₁.left) W)
    {M : ℕ} (hM : 0 < M) (b : Fin M → K') (π_ε : K'ˣ) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    (hc₀_ge : ∀ x : MaximalSpectrum (Polyannulus K' 1 (PolyannulusRadii.unit 1)),
      (∀ j : Fin M, ‖(π_ε : K')‖ ≤ pointNorm K' x
        (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ 1) 1 - algebraMap K' _ (b j))) →
      pointNorm K' x (polyannulusMap (L := K') (PolyannulusRadii.unit 1) g_cut) ≠ 0) :
    let q := Limits.pullback.fst A.hom (Spec.algebraMap K K')
    let A' := (Over.pullback (Spec.algebraMap K K')).obj A
    let L' := L.pull q
    let u₁' := baseChangeUnitTorusPt K K' A u₁
    let F₁' : κ → Polyannulus K' 1 (PolyannulusRadii.unit 1) :=
      fun j ↦ polyannulusMap (L := K') (PolyannulusRadii.unit 1) (F₁ j)
    let W' : A'.left.Opens := q ⁻¹ᵁ W
    CharZero K' ∧ L'.IsProjEmbedding A'.hom ∧ Ideal.span (Set.range F₁') = ⊤ ∧
      (∀ (B : Type) [CommRing B] (ψ : Polyannulus K' 1 (PolyannulusRadii.unit 1) →+* B),
        L'.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁'.left) (fun j ↦ ψ (F₁' j))) ∧
      ∃ hW' : IsAffineOpen W',
        (∃ m' : ℕ, Nonempty (letI := A'.hom.sectionsAlgebra W'; StandardSmoothChart K' Γ(A'.left, W') g m')) ∧
        IsUnit (algebraMap (Polyannulus K' 1 (PolyannulusRadii.unit 1))
          (SwissOuter b π_ε (PolyannulusRadii.unit 1)) (F₁' j₀)) ∧
        ∃ ψ₀ : (letI := A'.hom.sectionsAlgebra W';
            Γ(A'.left, W') →ₐ[K'] SwissOuter b π_ε (PolyannulusRadii.unit 1)),
          (overPtOfAffine A' hW' ψ₀).left =
            Spec.map (CommRingCat.ofHom (algebraMap (Polyannulus K' 1 (PolyannulusRadii.unit 1))
              (SwissOuter b π_ε (PolyannulusRadii.unit 1)))) ≫ u₁'.left := by
  intro q A' L' u₁' F₁' W'
  obtain ⟨hW', m', ⟨C'_K'⟩⟩ := outer_chart_pullback_smooth A hW hW_sm (K' := K')
  have hcz : CharZero K' :=
    ⟨fun a b h ↦ Nat.cast_injective (R := K) ((algebraMap K K').injective (by simpa using h))⟩
  let P₁' := Polyannulus K' 1 (PolyannulusRadii.unit 1)
  let O₁' := SwissOuter b π_ε (PolyannulusRadii.unit 1)
  have hF₁'_span : Ideal.span (Set.range F₁') = ⊤ := by
    change Ideal.span (Set.range ((polyannulusMap (L := K') (PolyannulusRadii.unit 1)) ∘ F₁)) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, hF₁_span, Ideal.map_top]
  have hF₁'_coords : ∀ (B : Type) [CommRing B] (ψ : P₁' →+* B),
      L'.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁'.left) (fun j ↦ ψ (F₁' j)) := by
    intro B _ ψ
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, Category.assoc, baseChangeUnitTorusPt_fst,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact hF₁_coords B (ψ.comp (polyannulusMap (L := K') (PolyannulusRadii.unit 1)))
  have hP₁'_aff := isAffinoidAlgebra_polyannulus (K := K') (isValueGroupRadii_unit K' 1)
  have hO₁'_aff := (isAffinoidSubdomainMap_swissOuter hM hb_sep π_ε (PolyannulusRadii.unit 1) hP₁'_aff).isAffinoidAlgebra
  have hgcut_unit : IsUnit (algebraMap P₁' O₁' (polyannulusMap (L := K') (PolyannulusRadii.unit 1) g_cut)) := by
    refine hO₁'_aff.isUnit_iff_forall_pointNorm_ne_zero.mpr fun y ↦ ?_
    have hcomap := hO₁'_aff.pointNorm_maximalSpectrumComap
      (IsScalarTower.toAlgHom K' P₁' O₁') y (polyannulusMap (L := K') (PolyannulusRadii.unit 1) g_cut)
    change pointNorm K' y ((IsScalarTower.toAlgHom K' P₁' O₁') _) ≠ 0
    rw [← hcomap]
    have hx := (isAffinoidSubdomainMap_swissOuter hM hb_sep π_ε (PolyannulusRadii.unit 1) hP₁'_aff).range_maximalSpectrumComap_subset ⟨y, rfl⟩
    rw [SetLike.mem_coe, mem_swissSubdomain_none] at hx
    exact hc₀_ge _ hx
  have hFj₀_unit : IsUnit (algebraMap P₁' O₁' (F₁' j₀)) := by
    have hu := hgcut_unit; rw [hcut_eq, map_mul, map_mul] at hu; exact (IsUnit.mul_iff.mp hu).1
  let ψ_cut_hom : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* O₁' :=
    (algebraMap P₁' O₁').comp (polyannulusMap (L := K') (PolyannulusRadii.unit 1))
  let : Algebra K O₁' := (ψ_cut_hom.comp (algebraMap K _)).toAlgebra
  let ψ_cut : Polyannulus K 1 (PolyannulusRadii.unit 1) →ₐ[K] O₁' :=
    { toRingHom := ψ_cut_hom, commutes' := fun _ ↦ rfl }
  have hlands_W : New.LandsIn ((Spec.map (CommRingCat.ofHom (algebraMap P₁' O₁')) ≫ u₁'.left) ≫ q) W := by
    rw [Category.assoc, baseChangeUnitTorusPt_fst, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact hg_cut_lands O₁' ψ_cut hgcut_unit
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap P₁' O₁')) ≫ u₁'.left) ⊆ Set.range hW'.fromSpec := by
    rintro _ ⟨x, rfl⟩; rw [hW'.range_fromSpec]
    exact hlands_W (TopologicalSpace.Opens.mem_top x)
  let l : Spec (.of O₁') ⟶ Spec (.of Γ(A'.left, W')) := IsOpenImmersion.lift hW'.fromSpec _ hrange
  have hl_fac : l ≫ hW'.fromSpec = Spec.map (CommRingCat.ofHom (algebraMap P₁' O₁')) ≫ u₁'.left :=
    IsOpenImmersion.lift_fac _ _ _
  let := A'.hom.sectionsAlgebra W'
  have hl_over : l ≫ Spec.algebraMap K' Γ(A'.left, W') = Spec.algebraMap K' O₁' := by
    change l ≫ Spec.map (CommRingCat.ofHom (@algebraMap K' Γ(A'.left, W') _ _ (A'.hom.sectionsAlgebra W'))) = _
    rw [← A'.hom.fromSpec_toSpec hW', ← Category.assoc, hl_fac, Category.assoc, u₁'.w]
    dsimp only [Over.mk_hom, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let ψ₀ : Γ(A'.left, W') →ₐ[K'] O₁' :=
    { (Spec.preimage l).hom with
      commutes' := fun c ↦ by
        have h : Spec.map (CommRingCat.ofHom ((Spec.preimage l).hom.comp (algebraMap K' Γ(A'.left, W')))) =
            Spec.map (CommRingCat.ofHom (algebraMap K' O₁')) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp,
            show CommRingCat.ofHom (Spec.preimage l).hom = Spec.preimage l from rfl, Spec.map_preimage]
          exact hl_over
        exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp (Spec.map_injective h)) c }
  refine ⟨hcz, hL.of_isPullback (IsPullback.of_hasPullback _ _), hF₁'_span, hF₁'_coords, hW',
    ⟨m', ⟨C'_K'⟩⟩, hFj₀_unit, ψ₀, ?_⟩
  change Spec.map (CommRingCat.ofHom (Spec.preimage l).hom) ≫ hW'.fromSpec = _
  rw [show CommRingCat.ofHom (Spec.preimage l).hom = Spec.preimage l from rfl, Spec.map_preimage, hl_fac]

/-- Extracts a finite extension `K' / K`, a 1D Swiss-cheese cover `(b, π_ε)`, a smooth affine chart
`W' ≤ L'.opens j₀`, and an outer chart algebra map `ψ₀ : Γ(A', W') →ₐ[K'] SwissOuter b π_ε (unit 1)`. -/
theorem exists_swissCheese_outer_chart {K κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] [Fintype κ] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {g : ℕ} (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A]
    [SmoothOfRelativeDimension g A.hom] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A)
    (F₁ : κ → Polyannulus K 1 (PolyannulusRadii.unit 1)) (hF₁_span : Ideal.span (Set.range F₁) = ⊤)
    (hF₁_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁.left) (fun j ↦ ψ (F₁ j)))
    (hu₁_one : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1
      (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u₁.left = (MonObj.one (X := A)).left) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K'),
      letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
      letI : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
      letI : CompleteSpace K' := completeSpace_spectralNorm K K'
      letI : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
      let A' := (Over.pullback (Spec.algebraMap K K')).obj A
      let L' := L.pull (Limits.pullback.fst A.hom (Spec.algebraMap K K'))
      let u₁' := baseChangeUnitTorusPt K K' A u₁
      let F₁' : κ → Polyannulus K' 1 (PolyannulusRadii.unit 1) :=
        fun j ↦ polyannulusMap (L := K') (PolyannulusRadii.unit 1) (F₁ j)
      CharZero K' ∧ L'.IsProjEmbedding A'.hom ∧ Ideal.span (Set.range F₁') = ⊤ ∧
      (∀ (B : Type) [CommRing B] (ψ : Polyannulus K' 1 (PolyannulusRadii.unit 1) →+* B),
        L'.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁'.left) (fun j ↦ ψ (F₁' j))) ∧
      (Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1
        (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u₁'.left = (MonObj.one (X := A')).left) ∧
      ∃ (M : ℕ) (_ : 0 < M) (b : Fin M → K') (π_ε : K'ˣ),
        (∀ j, ‖b j‖ = 1) ∧ (∀ j l, j ≠ l → ‖b j - b l‖ = 1) ∧ 0 < ‖(π_ε : K')‖ ∧ ‖(π_ε : K')‖ < 1 ∧
        ∃ (j₀ : κ) (W' : A'.left.Opens) (hW' : IsAffineOpen W'), W' ≤ L'.opens j₀ ∧
          (∃ m' : ℕ, Nonempty (letI := A'.hom.sectionsAlgebra W'; StandardSmoothChart K' Γ(A'.left, W') g m')) ∧
          IsUnit (algebraMap (Polyannulus K' 1 (PolyannulusRadii.unit 1))
            (SwissOuter b π_ε (PolyannulusRadii.unit 1)) (F₁' j₀)) ∧
          ∃ ψ₀ : (letI := A'.hom.sectionsAlgebra W';
              Γ(A'.left, W') →ₐ[K'] SwissOuter b π_ε (PolyannulusRadii.unit 1)),
            (overPtOfAffine A' hW' ψ₀).left =
              Spec.map (CommRingCat.ofHom (algebraMap (Polyannulus K' 1 (PolyannulusRadii.unit 1))
                (SwissOuter b π_ε (PolyannulusRadii.unit 1)))) ≫ u₁'.left := by
  obtain ⟨j₀, W, hW, hW_le, hW_sm, g_cut, S_cut, hcut_eq, hg_cut_ne, hg_cut_lands⟩ :=
    cutting_elem_props (g := g) A L hL u₁ F₁ hF₁_coords hu₁_one
  obtain ⟨K', hFK', hAlgK', hFinK', M, hM, b, π_ε, hb_norm, hb_sep, hπ0, hπ1, c₀, _, hc₀_ge⟩ :=
    exists_swissCheese_centers_and_radius K ϖ hϖ0 hϖ1 g_cut hg_cut_ne
  let : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
  let : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
  let : CompleteSpace K' := completeSpace_spectralNorm K K'
  let : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
  obtain ⟨hcz, hL', hF₁'_span, hF₁'_coords, hW', hm', hFj₀_unit, ψ₀, hψ₀⟩ :=
    outer_chart_lift_over_ext A L hL u₁ F₁ hF₁_span hF₁_coords hW hW_sm hcut_eq hg_cut_lands
      hM b π_ε hb_sep (fun x hx ↦ (hc₀_ge x hx).2)
  exact ⟨K', hFK', hAlgK', hFinK', hcz, hL', hF₁'_span, hF₁'_coords,
    baseChangeUnitTorusPt_one K K' A u₁ hu₁_one, M, hM, b, π_ε, hb_norm, hb_sep, hπ0, hπ1, j₀, _, hW',
    fun _ hx ↦ hW_le hx, hm', hFj₀_unit, ψ₀, hψ₀⟩

end CuttingAndOuterChart

end Lib.AlgebraicGeometry.Degeneration
