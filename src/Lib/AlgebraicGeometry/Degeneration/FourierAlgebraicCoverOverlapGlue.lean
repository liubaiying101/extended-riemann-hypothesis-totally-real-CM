module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicCover
public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicCoverOverlapBase
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Subdomain
import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicCoverOverlap
import Mathlib.Tactic.Lemma

/-!
# Chart Overlap Gluing and Standard-Cover Transfer

Proves `chartMorph_overlap` (`Spec (LaurentAway₂ (C.h α) (C.h β)) ⟶ A_E.left`) and transfers the
chart morphisms to the standard rational cover `(T_cover C, U_cover C)` of the unit poly-torus.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped Topology CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section ChartOverlap

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] [Smooth 𝒜.hom]
  {ϖ : V} (hϖ : Irreducible ϖ)
  {j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜}
  [IsOpenImmersion j.left] [IsMonHom j]

private lemma truncUnit_of_laurent {F : Type} [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (DVRFrac V E) F] (n : ℕ) {h : UnitTorusInt V E g}
    (q : LaurentAway h →ₐ[DVRFrac V E] F) (hq : ∀ z : LaurentAwayBall h, ‖q z.1‖ ≤ 1) :
    IsUnit (truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n
      (q.comp (IsScalarTower.toAlgHom (DVRFrac V E)
        (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway h)))
      (norm_qP_le_one_aux q hq) (unitTorusIntToTrunc hϖ n h)) := by
  let P := Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)
  let O := Subring.unitClosedBall F
  let In : Ideal O := Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set O)
  let qk := Ideal.Quotient.mk In
  let X0 : TateSub V E g := ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩
  have hm1 : Ideal.Quotient.mk (laurentFractionIdeal Fin.elim0 fun _ : Fin 1 ↦ h.1)
      (algebraMap P (TateSub V E g) h.1) * Ideal.Quotient.mk _ X0 = 1 :=
    TauCeti.LaurentFraction.algebraMap_mul_mk_X_natAdd (f := Fin.elim0) (g := fun _ : Fin 1 ↦ h.1) 0
  have hX0_norm : ‖Ideal.Quotient.mk (laurentFractionIdeal Fin.elim0 fun _ : Fin 1 ↦ h.1) X0‖ ≤ 1 :=
    (Ideal.Quotient.norm_mk_le_norm _ _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by
      simp [X0, _root_.MvPowerSeries.coeff_X]; split_ifs <;> simp)
  rw [← qP_unitTorusInt_mod_eq hϖ n _ (norm_qP_le_one_aux q hq) h]
  refine isUnit_iff_exists_inv.mpr ⟨qk ⟨q (Ideal.Quotient.mk _ X0),
    Subring.mem_unitClosedBall.mpr (hq ⟨_, hX0_norm⟩)⟩, ?_⟩
  rw [← map_mul, ← map_one qk]; apply congrArg qk; apply Subtype.ext
  change q (algebraMap P (LaurentAway h) h.1) * q (Ideal.Quotient.mk _ X0) = 1
  rw [← map_mul, show algebraMap P (LaurentAway h) h.1 = Ideal.Quotient.mk _ (algebraMap P (TateSub V E g) h.1) from rfl,
    hm1, map_one]

private lemma truncEvalRingHom_congr {F : Type} [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (DVRFrac V E) F] (n : ℕ)
    {q₁ q₂ : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] F}
    (hq₁ : ∀ u : UnitTorusInt V E g, ‖q₁ u.1‖ ≤ 1)
    (hq₂ : ∀ u : UnitTorusInt V E g, ‖q₂ u.1‖ ≤ 1) (heq : q₁ = q₂) :
    truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n q₁ hq₁ =
      truncEvalRingHom (ϖ := ϖ) n q₂ hq₂ := by
  subst heq; rfl

private def toBallHom {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F]
    {h : UnitTorusInt V E g} (q : LaurentAway h →ₐ[DVRFrac V E] F)
    (hq : ∀ z : LaurentAwayBall h, ‖q z.1‖ ≤ 1) :
    let : Algebra V (Subring.unitClosedBall F) := (vToOF (V := V) (E := E) (F := F)).toAlgebra
    LaurentAwayBall h →ₐ[V] Subring.unitClosedBall F :=
  let : Algebra V (Subring.unitClosedBall F) := (vToOF (V := V) (E := E) (F := F)).toAlgebra
  { toFun := fun z ↦ ⟨q z.1, Subring.mem_unitClosedBall.mpr (hq z)⟩
    map_one' := Subtype.ext (map_one q), map_mul' := fun _ _ ↦ Subtype.ext (map_mul q _ _)
    map_zero' := Subtype.ext (map_zero q), map_add' := fun _ _ ↦ Subtype.ext (map_add q _ _)
    commutes' := fun v ↦ Subtype.ext (by
      change q (algebraMap (DVRFrac V E) _ (algebraMap V (DVRFrac V E) v)) = _
      rw [AlgHom.commutes]; rfl) }

private lemma spec_qk_chartSide {F : Type} [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (DVRFrac V E) F] (C : TorusAffineCoverData E 𝒜 ϖ hϖ j)
    (α : Fin C.M) (n : ℕ)
    (qP : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] F)
    (hqP : ∀ u : UnitTorusInt V E g, ‖qP u.1‖ ≤ 1)
    (q : LaurentAway (C.h α) →ₐ[DVRFrac V E] F) (hq : ∀ z : LaurentAwayBall (C.h α), ‖q z.1‖ ≤ 1)
    (hq_eq : q.comp (IsScalarTower.toAlgHom (DVRFrac V E) _ _) = qP) :
    let O := Subring.unitClosedBall F
    let : Algebra V O := (vToOF (V := V) (E := E) (F := F)).toAlgebra
    let In : Ideal O := Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set O)
    letI := 𝒜.hom.sectionsAlgebra (C.W α)
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk In)) ≫
        (Spec.map (CommRingCat.ofHom ((toBallHom q hq).comp (C.chartBallHom α)).toRingHom) ≫
          (C.W_affine α).fromSpec) =
      Spec.map (CommRingCat.ofHom ((truncEvalRingHom (ϖ := ϖ) n qP hqP).comp
        ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).toRingHom)) ≫
        (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n := by
  intro O _ In
  let _ := 𝒜.hom.sectionsAlgebra (C.W α)
  let qk := Ideal.Quotient.mk In
  let hu := truncUnit_of_laurent hϖ n q hq
  let evTrunc : Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)) →+* O ⧸ In :=
    IsLocalization.Away.lift (unitTorusIntToTrunc hϖ n (C.h α)) hu
  have hcomp_ring : qk.comp ((toBallHom q hq).comp (C.chartBallHom α)).toRingHom =
      evTrunc.comp (C.chartTruncHom α n).toRingHom := by
    ext b
    change qk ⟨q (C.chartBallHom α b).1, _⟩ = evTrunc (C.chartTruncHom α n b)
    rw [laurentAwayBall_mod_eq hϖ n (C.h α) q hq hu (C.chartBallHom α b),
      ← AlgHom.comp_apply, C.chartBallHom_spec α n]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_ring,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, C.chartTruncHom_spec α n,
    ← Category.assoc]
  dsimp only [torusAwayMap]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hev : evTrunc.comp (algebraMap (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)))
      (Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)))) =
      truncEvalRingHom (ϖ := ϖ) n qP hqP :=
    (RingHom.ext fun a ↦ IsLocalization.Away.lift_eq (S := Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)))
      (unitTorusIntToTrunc hϖ n (C.h α)) hu a).trans
      (truncEvalRingHom_congr (ϖ := ϖ) n (norm_qP_le_one_aux q hq) hqP hq_eq)
  rw [← RingHom.comp_assoc, hev, Category.assoc]

private lemma chartMorph_overlap_point (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α β : Fin C.M)
    {F : Type} [instNF : NormedField F] [instUlt : IsUltrametricDist F]
    [instNA : NormedAlgebra (DVRFrac V E) F]
    (qx : LaurentAway₂ (C.h α) (C.h β) →ₐ[DVRFrac V E] F)
    (hqL : ∀ z : LaurentAwayBall (C.h α), ‖qx (toOverlapLeft (C.h α) (C.h β) z.1)‖ ≤ 1)
    (hqR : ∀ z : LaurentAwayBall (C.h β), ‖qx (toOverlapRight (C.h α) (C.h β) z.1)‖ ≤ 1) :
    Spec.map (CommRingCat.ofHom qx.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (toOverlapLeft (C.h α) (C.h β)).toRingHom) ≫ C.chartMorph α) =
      Spec.map (CommRingCat.ofHom qx.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (toOverlapRight (C.h α) (C.h β)).toRingHom) ≫ C.chartMorph β) := by
  let K := DVRFrac V E
  let P := Polyannulus K g (PolyannulusRadii.unit g)
  let qL : LaurentAway (C.h α) →ₐ[K] F := qx.comp (toOverlapLeft (C.h α) (C.h β))
  let qR : LaurentAway (C.h β) →ₐ[K] F := qx.comp (toOverlapRight (C.h α) (C.h β))
  let O := Subring.unitClosedBall F
  let : Algebra V O := (vToOF (V := V) (E := E) (F := F)).toAlgebra
  let qBallL := toBallHom qL hqL
  let qBallR := toBallHom qR hqR
  let _ := 𝒜.hom.sectionsAlgebra (C.W α)
  let _ := 𝒜.hom.sectionsAlgebra (C.W β)
  let pα : Spec (.of O) ⟶ 𝒜.left :=
    Spec.map (CommRingCat.ofHom (qBallL.comp (C.chartBallHom α)).toRingHom) ≫ (C.W_affine α).fromSpec
  let pβ : Spec (.of O) ⟶ 𝒜.left :=
    Spec.map (CommRingCat.ofHom (qBallR.comp (C.chartBallHom β)).toRingHom) ≫ (C.W_affine β).fromSpec
  let qP := qx.comp (IsScalarTower.toAlgHom K P (LaurentAway₂ (C.h α) (C.h β)))
  have hqP_eqL : qL.comp (IsScalarTower.toAlgHom K P (LaurentAway (C.h α))) = qP :=
    AlgHom.ext fun a ↦ by change qx (toOverlapLeft (C.h α) (C.h β) (algebraMap P _ a)) = _; rw [toOverlapLeft_algebraMap]; rfl
  have hqP_eqR : qR.comp (IsScalarTower.toAlgHom K P (LaurentAway (C.h β))) = qP :=
    AlgHom.ext fun a ↦ by change qx (toOverlapRight (C.h α) (C.h β) (algebraMap P _ a)) = _; rw [toOverlapRight_algebraMap]; rfl
  have hqP : ∀ u : UnitTorusInt V E g, ‖qP u.1‖ ≤ 1 := by
    intro u; rw [← hqP_eqL]; exact norm_qP_le_one_aux qL hqL u
  have hp_eq : pα = pβ := by
    refine specLocalHom_eq_of_forall_mod_pow (vToOF (V := V) (E := E) (F := F) ϖ)
      (vToOF_ϖ_mem_maximalIdeal hϖ) (vToOF_pow_sep hϖ) fun n ↦ ?_
    exact (spec_qk_chartSide hϖ C α n qP hqP qL hqL hqP_eqL).trans
      (spec_qk_chartSide hϖ C β n qP hqP qR hqR hqP_eqR).symm
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine Limits.pullback.hom_ext ?_ ?_
  · change (Spec.map (CommRingCat.ofHom qL.toRingHom) ≫ C.chartMorph α) ≫ Limits.pullback.fst _ _ =
      (Spec.map (CommRingCat.ofHom qR.toRingHom) ≫ C.chartMorph β) ≫ Limits.pullback.fst _ _
    simp only [Category.assoc, TorusAffineCoverData.chartMorph, Limits.pullback.lift_fst]
    have hL_fac : (Spec.map (CommRingCat.ofHom qL.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (RingHom.comp (LaurentAwayBall (C.h α)).subtype (C.chartBallHom α).toRingHom))) ≫
        (C.W_affine α).fromSpec = Spec.map (CommRingCat.ofHom O.subtype) ≫ pα := by
      dsimp only [pα]
      rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 3
    have hR_fac : (Spec.map (CommRingCat.ofHom qR.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (RingHom.comp (LaurentAwayBall (C.h β)).subtype (C.chartBallHom β).toRingHom))) ≫
        (C.W_affine β).fromSpec = Spec.map (CommRingCat.ofHom O.subtype) ≫ pβ := by
      dsimp only [pβ]
      rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 3
    change (Spec.map (CommRingCat.ofHom qL.toRingHom) ≫
        (Spec.map _ ≫ (C.W_affine α).fromSpec)) =
      (Spec.map (CommRingCat.ofHom qR.toRingHom) ≫
        (Spec.map _ ≫ (C.W_affine β).fromSpec))
    rw [← Category.assoc, hL_fac]; conv_rhs => rw [← Category.assoc, hR_fac]
    rw [hp_eq]
  · change Spec.map (CommRingCat.ofHom qL.toRingHom) ≫
        (C.chartMorph α ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom) =
      Spec.map (CommRingCat.ofHom qR.toRingHom) ≫
        (C.chartMorph β ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom)
    rw [C.chartMorph_over α, C.chartMorph_over β, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext e
    change qL (algebraMap K _ _) = qR (algebraMap K _ _)
    rw [AlgHom.commutes, AlgHom.commutes]

/-- Overlap agreement of the toric chart morphisms on `Spec (LaurentAway₂ (C.h α) (C.h β))`. -/
theorem chartMorph_overlap (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (α β : Fin C.M) :
    Spec.map (CommRingCat.ofHom (toOverlapLeft (C.h α) (C.h β)).toRingHom) ≫ C.chartMorph α =
      Spec.map (CommRingCat.ofHom (toOverlapRight (C.h α) (C.h β)).toRingHom) ≫ C.chartMorph β := by
  let K := DVRFrac V E
  let P := Polyannulus K g (PolyannulusRadii.unit g)
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
  let B := LaurentAway₂ (C.h α) (C.h β)
  let hB := isAffinoidAlgebra_laurentAway₂ (V := V) (E := E) (C.h α) (C.h β)
  have : IsReduced B := isReduced_laurentAway₂ (C.h α) (C.h β)
  have : IsJacobsonRing B := isJacobsonRing_laurentAway₂ (C.h α) (C.h β)
  refine specHom_eq_of_forall_maximalSpectrum fun x ↦ ?_
  let F := B ⧸ x.asIdeal
  let : Field F := Ideal.Quotient.field x.asIdeal
  have : Module.Finite K F := hB.finite_quotient_of_isMaximal x.asIdeal
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  let qx : B →ₐ[K] F := Ideal.Quotient.mkₐ K x.asIdeal
  have hqx_ker : x.asIdeal ≤ RingHom.ker qx.toRingHom := fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have hqL : ∀ z : LaurentAwayBall (C.h α),
      spectralNorm K F (qx (toOverlapLeft (C.h α) (C.h β) z.1)) ≤ 1 := fun z ↦ by
    have := (hA.isRestricted_subring (τ := Fin 1)).isClosed_ideal
      (laurentFractionIdeal (Fin.elim0 : Fin 0 → P) (fun _ : Fin 1 ↦ (C.h α).1))
    have hL := LaurentFraction.isAffinoidAlgebra hA (Fin.elim0 : Fin 0 → P) (fun _ : Fin 1 ↦ (C.h α).1)
    rw [← pointNorm_eq_spectralNorm (x := x) (ψ := qx) hqx_ker,
      ← hB.pointNorm_maximalSpectrumComap (toOverlapLeft (C.h α) (C.h β)) x]
    exact (hL.pointNorm_le_norm _ z.1).trans z.2
  have hqR : ∀ z : LaurentAwayBall (C.h β),
      spectralNorm K F (qx (toOverlapRight (C.h α) (C.h β) z.1)) ≤ 1 := fun z ↦ by
    have := (hA.isRestricted_subring (τ := Fin 1)).isClosed_ideal
      (laurentFractionIdeal (Fin.elim0 : Fin 0 → P) (fun _ : Fin 1 ↦ (C.h β).1))
    have hR := LaurentFraction.isAffinoidAlgebra hA (Fin.elim0 : Fin 0 → P) (fun _ : Fin 1 ↦ (C.h β).1)
    rw [← pointNorm_eq_spectralNorm (x := x) (ψ := qx) hqx_ker,
      ← hB.pointNorm_maximalSpectrumComap (toOverlapRight (C.h α) (C.h β)) x]
    exact (hR.pointNorm_le_norm _ z.1).trans z.2
  exact chartMorph_overlap_point hϖ C α β (F := F) (instNF := spectralNormedField K F)
    (instUlt := isUltrametricDist_spectralNormedField K F) (instNA := spectralNormedAlgebra K F)
    qx hqL hqR

end ChartOverlap

section StandardCoverGlue

open Classical

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] [Smooth 𝒜.hom]
  {ϖ : V} (hϖ : Irreducible ϖ)
  {j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜}
  [IsOpenImmersion j.left] [IsMonHom j]

/-- Standard finite generating subset of `Polyannulus (DVRFrac V E) g (unit g)` for `C`. -/
def T_cover (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) :
    Finset (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :=
  Finset.univ.image (fun α : Fin C.M ↦ (C.h α).1)

lemma T_cover_nonempty (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) : (T_cover hϖ C).Nonempty := by
  have : Nonempty (Fin C.M) := ⟨⟨0, C.M_pos⟩⟩
  exact Finset.univ_nonempty.image _

lemma T_cover_span (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) :
    Ideal.span (T_cover hϖ C : Set (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) = ⊤ := by
  rw [T_cover, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact C.h_span_poly

/-- Standard rational cover associated to `T_cover hϖ C`. -/
def U_cover (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t : T_cover hϖ C) :
    AffinoidSubdomain (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :=
  AffinoidSubdomain.rational (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g))
    (g := t.1) (f := fun α : Fin C.M ↦ (C.h α).1) (by
      have ht : t.1 ∈ Set.range fun α : Fin C.M ↦ (C.h α).1 := by simpa [T_cover] using t.2
      rw [Set.insert_eq_of_mem ht]
      exact C.h_span_poly)

lemma U_cover_mem_iff (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t : T_cover hϖ C)
    (x : MaximalSpectrum (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) :
    x ∈ U_cover hϖ C t ↔
      pointNorm (DVRFrac V E) x t.1 ≠ 0 ∧
        ∀ t' ∈ T_cover hϖ C, pointNorm (DVRFrac V E) x t' ≤ pointNorm (DVRFrac V E) x t.1 := by
  dsimp only [U_cover]
  rw [← SetLike.mem_coe, AffinoidSubdomain.coe_rational, mem_rationalDomain]
  simp [T_cover]

/-- Choice of cover index `α : Fin C.M` representing `t : T_cover hϖ C`. -/
def chooseCoverIdx (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t : T_cover hϖ C) : Fin C.M :=
  (Finset.mem_image.mp t.2).choose

lemma chooseCoverIdx_spec (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t : T_cover hϖ C) :
    (C.h (chooseCoverIdx hϖ C t)).1 = t.1 :=
  (Finset.mem_image.mp t.2).choose_spec.2

private lemma pointNorm_cover_eq_one_on_U (C : TorusAffineCoverData E 𝒜 ϖ hϖ j)
    {R : Type} [CommRing R] [Algebra (DVRFrac V E) R] (hR : IsAffinoidAlgebra (DVRFrac V E) R)
    (φ : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] R)
    (t : T_cover hϖ C)
    (hmem : ∀ y : MaximalSpectrum R, hR.maximalSpectrumComap φ y ∈ U_cover hϖ C t)
    (y : MaximalSpectrum R) :
    pointNorm (DVRFrac V E) (hR.maximalSpectrumComap φ y) (C.h (chooseCoverIdx hϖ C t)).1 = 1 := by
  let x := hR.maximalSpectrumComap φ y
  have hx := (U_cover_mem_iff hϖ C t x).mp (hmem y)
  obtain ⟨β, hβ⟩ := C.exists_pointNorm_eq_one x
  have hβ_mem : (C.h β).1 ∈ T_cover hϖ C := Finset.mem_image_of_mem _ (Finset.mem_univ β)
  have h1 : 1 ≤ pointNorm (DVRFrac V E) x t.1 := hβ ▸ hx.2 _ hβ_mem
  have h2 : pointNorm (DVRFrac V E) x t.1 ≤ 1 := by
    rw [← chooseCoverIdx_spec hϖ C t]
    exact ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)).pointNorm_le_norm x _).trans
      (C.h (chooseCoverIdx hϖ C t)).2
  rw [chooseCoverIdx_spec hϖ C t]
  exact le_antisymm h2 h1

/-- Canonical `K`-algebra map `LaurentAway (C.h (chooseCoverIdx hϖ C t)) →ₐ[K] (U_cover hϖ C t).sections`. -/
def toStdCover (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t : T_cover hϖ C) :
    LaurentAway (C.h (chooseCoverIdx hϖ C t)) →ₐ[DVRFrac V E] (U_cover hϖ C t).sections :=
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0)
      (g := fun _ : Fin 1 ↦ (C.h (chooseCoverIdx hϖ C t)).1)).existsUnique_algHom
    (U_cover hϖ C t).isAffinoidAlgebra (U_cover hϖ C t).toSections (by
      rintro _ ⟨y, rfl⟩; rw [mem_laurentDomain]; refine ⟨fun i ↦ i.elim0, fun _ ↦ ?_⟩
      rw [pointNorm_cover_eq_one_on_U hϖ C (U_cover hϖ C t).isAffinoidAlgebra (U_cover hϖ C t).toSections t
        (fun z ↦ (U_cover hϖ C t).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨z, rfl⟩) y])).exists.choose

private lemma toStdCover_comp (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t : T_cover hϖ C) :
    (toStdCover hϖ C t).comp (IsScalarTower.toAlgHom (DVRFrac V E) _ _) = (U_cover hϖ C t).toSections :=
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0)
      (g := fun _ : Fin 1 ↦ (C.h (chooseCoverIdx hϖ C t)).1)).existsUnique_algHom
    (U_cover hϖ C t).isAffinoidAlgebra (U_cover hϖ C t).toSections (by
      rintro _ ⟨y, rfl⟩; rw [mem_laurentDomain]; refine ⟨fun i ↦ i.elim0, fun _ ↦ ?_⟩
      rw [pointNorm_cover_eq_one_on_U hϖ C (U_cover hϖ C t).isAffinoidAlgebra (U_cover hϖ C t).toSections t
        (fun z ↦ (U_cover hϖ C t).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨z, rfl⟩) y])).exists.choose_spec

/-- Chart morphism `Spec (.of (U_cover hϖ C t).sections) ⟶ A_E.left` on a standard cover piece. -/
def stdCoverChartMorph (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t : T_cover hϖ C) :
    Spec (.of (U_cover hϖ C t).sections) ⟶ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left :=
  Spec.map (CommRingCat.ofHom (toStdCover hϖ C t).toRingHom) ≫ C.chartMorph (chooseCoverIdx hϖ C t)

/-- Standard-cover chart morphisms agree on pairwise intersections `U_cover C t₁ ⊓ U_cover C t₂`. -/
theorem stdCoverChartMorph_overlap (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (t₁ t₂ : T_cover hϖ C) :
    letI : Fact (IsAffinoidAlgebra (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) :=
      ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)⟩
    Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict
        (inf_le_left : U_cover hϖ C t₁ ⊓ U_cover hϖ C t₂ ≤ U_cover hϖ C t₁)).toRingHom) ≫
        stdCoverChartMorph hϖ C t₁ =
      Spec.map (CommRingCat.ofHom (AffinoidSubdomain.restrict
        (inf_le_right : U_cover hϖ C t₁ ⊓ U_cover hϖ C t₂ ≤ U_cover hϖ C t₂)).toRingHom) ≫
        stdCoverChartMorph hϖ C t₂ := by
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  let _ : Fact (IsAffinoidAlgebra (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) := ⟨hA⟩
  let U₁₂ := U_cover hϖ C t₁ ⊓ U_cover hϖ C t₂
  let hU₁₂ := U₁₂.isAffinoidSubdomainMap
  let α := chooseCoverIdx hϖ C t₁
  let β := chooseCoverIdx hϖ C t₂
  let hL12 := LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0) (g := ![ (C.h α).1, (C.h β).1 ])
  have hmem12 : Set.range (U₁₂.isAffinoidAlgebra.maximalSpectrumComap U₁₂.toSections) ⊆
      laurentDomain (DVRFrac V E) Fin.elim0 ![ (C.h α).1, (C.h β).1 ] := by
    rintro _ ⟨y, rfl⟩
    rw [mem_laurentDomain]
    refine ⟨fun i ↦ i.elim0, fun k ↦ by
      fin_cases k
      · dsimp; rw [pointNorm_cover_eq_one_on_U hϖ C U₁₂.isAffinoidAlgebra U₁₂.toSections t₁
          (fun z ↦ (hU₁₂.range_maximalSpectrumComap_subset ⟨z, rfl⟩).1) y]
      · dsimp; rw [pointNorm_cover_eq_one_on_U hϖ C U₁₂.isAffinoidAlgebra U₁₂.toSections t₂
          (fun z ↦ (hU₁₂.range_maximalSpectrumComap_subset ⟨z, rfl⟩).2) y]⟩
  let to12 : LaurentAway₂ (C.h α) (C.h β) →ₐ[DVRFrac V E] U₁₂.sections :=
    (hL12.existsUnique_algHom U₁₂.isAffinoidAlgebra U₁₂.toSections hmem12).exists.choose
  have hto12 : to12.comp (IsScalarTower.toAlgHom (DVRFrac V E) _ _) = U₁₂.toSections :=
    (hL12.existsUnique_algHom U₁₂.isAffinoidAlgebra U₁₂.toSections hmem12).exists.choose_spec
  let hLAα := LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0) (g := fun _ : Fin 1 ↦ (C.h α).1)
  let hLAβ := LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0) (g := fun _ : Fin 1 ↦ (C.h β).1)
  have hfacL : (AffinoidSubdomain.restrict inf_le_left).comp (toStdCover hϖ C t₁) =
      to12.comp (toOverlapLeft (C.h α) (C.h β)) := by
    refine hLAα.algHom_ext U₁₂.isAffinoidAlgebra (AlgHom.ext fun p ↦ ?_)
    change AffinoidSubdomain.restrict inf_le_left ((toStdCover hϖ C t₁) (algebraMap _ _ p)) =
      to12 (toOverlapLeft (C.h α) (C.h β) (algebraMap _ _ p))
    rw [toOverlapLeft_algebraMap]
    change AffinoidSubdomain.restrict inf_le_left (((toStdCover hϖ C t₁).comp (IsScalarTower.toAlgHom _ _ _)) p) =
      (to12.comp (IsScalarTower.toAlgHom _ _ _)) p
    rw [toStdCover_comp hϖ C t₁, hto12, AffinoidSubdomain.restrict_toSections]
  have hfacR : (AffinoidSubdomain.restrict inf_le_right).comp (toStdCover hϖ C t₂) =
      to12.comp (toOverlapRight (C.h α) (C.h β)) := by
    refine hLAβ.algHom_ext U₁₂.isAffinoidAlgebra (AlgHom.ext fun p ↦ ?_)
    change AffinoidSubdomain.restrict inf_le_right ((toStdCover hϖ C t₂) (algebraMap _ _ p)) =
      to12 (toOverlapRight (C.h α) (C.h β) (algebraMap _ _ p))
    rw [toOverlapRight_algebraMap]
    change AffinoidSubdomain.restrict inf_le_right (((toStdCover hϖ C t₂).comp (IsScalarTower.toAlgHom _ _ _)) p) =
      (to12.comp (IsScalarTower.toAlgHom _ _ _)) p
    rw [toStdCover_comp hϖ C t₂, hto12, AffinoidSubdomain.restrict_toSections]
  dsimp only [stdCoverChartMorph]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show RingHom.comp (AffinoidSubdomain.restrict inf_le_left).toRingHom (toStdCover hϖ C t₁).toRingHom =
      RingHom.comp to12.toRingHom (toOverlapLeft (C.h α) (C.h β)).toRingHom from congrArg AlgHom.toRingHom hfacL,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  conv_rhs =>
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show RingHom.comp (AffinoidSubdomain.restrict inf_le_right).toRingHom (toStdCover hϖ C t₂).toRingHom =
        RingHom.comp to12.toRingHom (toOverlapRight (C.h α) (C.h β)).toRingHom from congrArg AlgHom.toRingHom hfacR,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [chartMorph_overlap hϖ C α β]

end StandardCoverGlue

end Lib.AlgebraicGeometry.Degeneration
