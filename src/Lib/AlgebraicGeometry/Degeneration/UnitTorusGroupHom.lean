module
public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicCoverOverlap
public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicCoverOverlapGlue
public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeCompact
public import TauCeti.RingTheory.Affinoid.QuotientNorm
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
/-! # Analytic Unit-Torus Homomorphism `T₁(F) ↪ A_E(F)` -/
@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Lib.AlgebraicGeometry.Degeneration
section BaseObjects
variable (V E F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field E] [Algebra V E]
  [IsFractionRing V E] [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F]
/-- `Spec O_F` over `Spec V`. -/
abbrev specUnitBallOver : Over (Spec (CommRingCat.of V)) := Over.mk (Spec.map (CommRingCat.ofHom (vToOF (V := V) (E := E) (F := F))))
/-- `Spec F` over `Spec E`. -/
abbrev specExtOver : Over (Spec (CommRingCat.of E)) :=
  Over.mk (Spec.map (CommRingCat.ofHom ((algebraMap (DVRFrac V E) F).comp (WithVal.equiv (dvrValuation V E)).symm.toRingHom)))
/-- Truncation quotient `O_F ⧸ (vToOF ϖ)^{n+1}`. -/
abbrev TruncBallMod (ϖ : V) (n : ℕ) : Type :=
  Subring.unitClosedBall F ⧸ Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set _)
/-- Ring homomorphism `V ⧸ (ϖ^{n+1}) →+* O_F ⧸ (vToOF ϖ)^{n+1}`. -/
def truncToUnitBallMod (ϖ : V) (n : ℕ) : TruncRing ϖ n →+* TruncBallMod V E F ϖ n :=
  Ideal.Quotient.lift (Ideal.span ({ϖ ^ (n + 1)} : Set V)) ((Ideal.Quotient.mk _).comp (vToOF (V := V) (E := E) (F := F))) fun a ha ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha; change Ideal.Quotient.mk _ (vToOF (ϖ ^ (n + 1) * r)) = 0
    rw [map_mul, map_pow, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
end BaseObjects
section PolyAndLaurentEval
variable (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E] {g : ℕ}
/-- Contractive evaluation `Polyannulus (DVRFrac V E) g (unit g) →ₐ F` at `x ∈ unitTorusSubgroup F g`. -/
def polyUnitEval (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
    (x : unitTorusSubgroup F g) : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] F :=
  Polyannulus.eval (PolyannulusRadii.unit g) x.1 fun i ↦ ⟨by simp [PolyannulusRadii.unit, x.2 i], by simp [PolyannulusRadii.unit, x.2 i]⟩
section
variable {V E} (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]

lemma norm_polyUnitEval_le (x : unitTorusSubgroup F g) (f : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :
    ‖polyUnitEval V E F x f‖ ≤ ‖f‖ := Polyannulus.norm_eval_le _ _ _ f
@[simp] lemma polyUnitEval_monomial (x : unitTorusSubgroup F g) (m : Fin g → ℤ) (c : DVRFrac V E) :
    polyUnitEval V E F x (Polyannulus.monomial (PolyannulusRadii.unit g) m c) = algebraMap (DVRFrac V E) F c * (evalChar m x.1).val :=
  Polyannulus.eval_monomial _ _ _ m c
lemma norm_polyUnitEval_unitTorusInt_le_one (x : unitTorusSubgroup F g) (u : UnitTorusInt V E g) :
    ‖polyUnitEval V E F x u.1‖ ≤ 1 := (norm_polyUnitEval_le F x u.1).trans u.2

/-- Contractive lift of `polyUnitEval V E F x` to `LaurentAway h` when `‖polyUnitEval V E F x h.1‖ = 1`. -/
def laurentEval (x : unitTorusSubgroup F g) {h : UnitTorusInt V E g} (hh : ‖polyUnitEval V E F x h.1‖ = 1) :
    LaurentAway h →ₐ[DVRFrac V E] F :=
  let P₁ := Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)
  let evTate : TateSub V E g →+* F := _root_.MvPowerSeries.restrictedEval₂ (polyUnitEval V E F x).toRingHom
    (fun _ : Fin 1 ↦ (polyUnitEval V E F x h.1)⁻¹) (norm_polyUnitEval_le F x) (fun _ ↦ by simp [hh])
  let evAlg : TateSub V E g →ₐ[DVRFrac V E] F :=
    { toRingHom := evTate
      commutes' := fun c ↦ by
        change evTate (algebraMap P₁ (TateSub V E g) (algebraMap (DVRFrac V E) P₁ c)) = _
        rw [_root_.MvPowerSeries.restrictedEval₂_algebraMap]; exact (polyUnitEval V E F x).commutes c }
  Ideal.Quotient.liftₐ _ evAlg fun z hz ↦ by
    rw [TauCeti.laurentFractionIdeal_def, Submodule.mem_sup] at hz; rcases hz with ⟨a, ha, b, hb, rfl⟩
    have ha0 : a = 0 := Ideal.mem_bot.mp ((by rw [Set.range_eq_empty, Ideal.span_empty] : Ideal.span (Set.range fun i : Fin 0 ↦
      ⟨_root_.MvPowerSeries.X (Fin.castAdd 1 i), _root_.MvPowerSeries.isRestricted_X _ _⟩ - algebraMap P₁ (TateSub V E g) (Fin.elim0 i)) = ⊥) ▸ ha)
    rw [ha0, zero_add b]; refine Submodule.span_induction (p := fun y _ ↦ evAlg y = 0) ?_ (map_zero _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun _ _ _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hb
    rintro _ ⟨j, rfl⟩; fin_cases j; change evTate (algebraMap P₁ (TateSub V E g) h.1 * ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩ - 1) = 0
    rw [map_sub, map_mul, map_one, _root_.MvPowerSeries.restrictedEval₂_algebraMap, _root_.MvPowerSeries.restrictedEval₂_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hh]; norm_num)), sub_self]

lemma laurentEval_comp (x : unitTorusSubgroup F g) {h : UnitTorusInt V E g} (hh : ‖polyUnitEval V E F x h.1‖ = 1) :
    (laurentEval F x hh).comp (IsScalarTower.toAlgHom (DVRFrac V E) _ _) = polyUnitEval V E F x :=
  AlgHom.ext fun a ↦ _root_.MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ a
lemma norm_laurentEval_le_one (x : unitTorusSubgroup F g) {h : UnitTorusInt V E g}
    (hh : ‖polyUnitEval V E F x h.1‖ = 1) (z : LaurentAwayBall h) : ‖laurentEval F x hh z.1‖ ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨G, hG, hGn⟩ := Ideal.Quotient.exists_norm_mk_lt z.1 hε; rw [← hG]
  exact (_root_.MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ G).trans (hGn.le.trans (add_le_add z.2 le_rfl))
end
/-- At any `x ∈ unitTorusSubgroup F g`, some `(C.h α).1` satisfies `‖polyUnitEval V E F x (C.h α).1‖ = 1`. -/
theorem exists_norm_polyUnitEval_h_eq_one {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E] {g : ℕ}
    {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] [Smooth 𝒜.hom] {ϖ : V} {hϖ : Irreducible ϖ}
    {j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
      (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜} [IsOpenImmersion j.left] [IsMonHom j]
    (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedAlgebra (DVRFrac V E) F] (x : unitTorusSubgroup F g) : ∃ α : Fin C.M, ‖polyUnitEval V E F x (C.h α).1‖ = 1 := by
  classical
  obtain ⟨u, hu⟩ := C.exists_unitTorusInt_bezout_approx
  let q := polyUnitEval V E F x; let s := ∑ α, (u α).1 * (C.h α).1
  have hs_diff : ‖q (s - 1)‖ < 1 := (norm_polyUnitEval_le F x _).trans_lt (hu.trans_lt (by norm_num))
  have hs_norm : ‖q s‖ = 1 := by rw [show q s = 1 + q (s - 1) by rw [map_sub, map_one, add_sub_cancel],
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hs_diff.ne'), norm_one, max_eq_left hs_diff.le]
  obtain ⟨α, _, hαmax⟩ := Finset.univ.exists_max_image (fun β : Fin C.M ↦ ‖q ((u β).1 * (C.h β).1)‖) ⟨⟨0, C.M_pos⟩, Finset.mem_univ _⟩
  have hs_le : ‖q s‖ ≤ ‖q ((u α).1 * (C.h α).1)‖ := (show q s = ∑ β : Fin C.M, q ((u β).1 * (C.h β).1) from map_sum q _ _) ▸
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun β hβ ↦ hαmax β hβ
  rw [hs_norm, map_mul, norm_mul] at hs_le; refine ⟨α, le_antisymm (norm_polyUnitEval_unitTorusInt_le_one F x (C.h α)) (hs_le.trans ?_)⟩
  simpa using mul_le_mul_of_nonneg_right (norm_polyUnitEval_unitTorusInt_le_one F x (u α)) (norm_nonneg _)
end PolyAndLaurentEval
section PointsAndGroupHom
variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
  [Field E] [Algebra V E] [IsFractionRing V E] {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] [Smooth 𝒜.hom]
  {ϖ : V} {hϖ : Irreducible ϖ} {j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜} [IsOpenImmersion j.left] [IsMonHom j]
/-- Restriction of contractive `LaurentAway h →ₐ F` to `LaurentAwayBall h →ₐ[V] O_F`. -/
def toBallAlgHom (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
    {h : UnitTorusInt V E g} (q : LaurentAway h →ₐ[DVRFrac V E] F) (hq : ∀ z : LaurentAwayBall h, ‖q z.1‖ ≤ 1) :
    let : Algebra V (Subring.unitClosedBall F) := (vToOF (V := V) (E := E) (F := F)).toAlgebra
    LaurentAwayBall h →ₐ[V] Subring.unitClosedBall F :=
  let : Algebra V (Subring.unitClosedBall F) := (vToOF (V := V) (E := E) (F := F)).toAlgebra
  { toFun := fun z ↦ ⟨q z.1, Subring.mem_unitClosedBall.mpr (hq z)⟩, map_one' := Subtype.ext (map_one q), map_mul' := fun _ _ ↦ Subtype.ext (map_mul q _ _)
    map_zero' := Subtype.ext (map_zero q), map_add' := fun _ _ ↦ Subtype.ext (map_add q _ _)
    commutes' := fun v ↦ Subtype.ext (by change q (algebraMap (DVRFrac V E) _ (algebraMap V _ v)) = _; rw [AlgHom.commutes]; rfl) }
private lemma specMap_overGrpAlgEquivOfIso' {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))}
    [GrpObj G] [IsAffine G.left] {g : ℕ} (e : TauCeti.SplitTorus.groupScheme R (Fin g) ≅ Grp.mk G) :
    letI : Algebra R Γ(G.left, ⊤) := overGrpAlgebra G
    Spec.map (CommRingCat.ofHom (overGrpAlgEquivOfIso e).toRingHom) = (splitTorusIsoHopfSpec R g).inv.hom.hom.left ≫ e.hom.hom.hom.left ≫ G.left.isoSpec.hom := by
  let _ : HopfAlgebra R Γ(G.left, ⊤) := overGrpHopfAlgebra G
  have h := congrArg (fun f ↦ f.hom.hom.left) ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage ((splitTorusIsoHopfSpec R g).inv ≫ e.hom ≫ (overGrpIsoHopfSpec G).hom))
  have ho : (overGrpIsoHopfSpec G).hom.hom.hom.left = G.left.isoSpec.hom := by
    rcases G with ⟨X, ⟨⟨⟩⟩, f⟩; let _ : X.Over (Spec (CommRingCat.of R)) := ⟨f⟩; let _ : GrpObj (X.asOver (Spec (CommRingCat.of R))) := ‹GrpObj _›
    change (eqToHom rfl : Grp.mk (X.asOver (Spec (CommRingCat.of R))) ⟶ _).hom.hom.left ≫ (CommRingCat.globalSectionsSpecIso (CommRingCat.of R) X).hom.hom.hom.left = X.isoSpec.hom
    rw [eqToHom_refl, CommRingCat.globalSectionsSpecIso_hom_left]; exact Category.id_comp _
  rwa [Grp.comp_hom_hom, Grp.comp_hom_hom, Over.comp_left, Over.comp_left, ho] at h
/-- Reduction of `x ∈ unitTorusSubgroup F g` to `((O_F ⧸ (ϖ^{n+1}))ˣ)^g`. -/
def unitTorusModUnits (ϖ : V) (n : ℕ) (F : Type) [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F] :
    unitTorusSubgroup F g →* (Fin g → (TruncBallMod V E F ϖ n)ˣ) where
  toFun x i := Units.map (Ideal.Quotient.mk _).toMonoidHom ⟨⟨(x.1 i : F), Subring.mem_unitClosedBall.mpr (x.2 i).le⟩,
    ⟨((x.1 i)⁻¹ : F), Subring.mem_unitClosedBall.mpr (by simp [x.2 i])⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  map_one' := funext fun _ ↦ Units.ext (by change Ideal.Quotient.mk _ (1 : Subring.unitClosedBall F) = 1; exact map_one _)
  map_mul' _ _ := funext fun _ ↦ Units.ext (by simp only [Units.coe_map, Pi.mul_apply, Units.val_mul, ← map_mul]; exact congrArg _ (Subtype.ext (by simp)))
/-- The `(O_F ⧸ (ϖ^{n+1}))`-point of `T_{R_n}` corresponding to `x ∈ unitTorusSubgroup F g`. -/
def torusEvalMod (ϖ : V) (n : ℕ) (F : Type) [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F]
    (x : unitTorusSubgroup F g) : let : Algebra (TruncRing ϖ n) _ := (truncToUnitBallMod V E F ϖ n).toAlgebra
    (Spec (.of (TruncBallMod V E F ϖ n))).asOver (Spec (.of (TruncRing ϖ n))) ⟶ (TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g)).X :=
  let : Algebra (TruncRing ϖ n) _ := (truncToUnitBallMod V E F ϖ n).toAlgebra
  (TauCeti.SplitTorus.schemePointsMulEquiv (R := TruncRing ϖ n)).symm (unitTorusModUnits ϖ n F x)
lemma torusEvalMod_eq_truncEvalRingHom (n : ℕ) (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedAlgebra (DVRFrac V E) F] (x : unitTorusSubgroup F g) :
    (torusEvalMod ϖ n F x).left = Spec.map (CommRingCat.ofHom (truncEvalRingHom (V := V) (E := E) (F := F)
      (ϖ := ϖ) n (polyUnitEval V E F x) (norm_polyUnitEval_unitTorusInt_le_one F x))) ≫ (splitTorusIsoHopfSpec (TruncRing ϖ n) g).inv.hom.hom.left := by
  let : Algebra (TruncRing ϖ n) (TruncBallMod V E F ϖ n) := (truncToUnitBallMod V E F ϖ n).toAlgebra
  let trAlg : MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)) →ₐ[TruncRing ϖ n] TruncBallMod V E F ϖ n :=
    { toRingHom := truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n (polyUnitEval V E F x) (norm_polyUnitEval_unitTorusInt_le_one F x)
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, show (1 : MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))) = MonoidAlgebra.single 1 1 from rfl,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; dsimp [truncEvalRingHom, MonoidAlgebra.liftNCRingHom]; rw [MonoidAlgebra.liftNC_single]
        change _ * Ideal.Quotient.mk _ (unitOFOfPolyHom (V := V) (E := E) (polyUnitEval V E F x)
          (norm_polyUnitEval_unitTorusInt_le_one F x) (torusIndexEquiv g 1)).val = truncToUnitBallMod V E F ϖ n _
        rw [show torusIndexEquiv g 1 = 0 from by ext i; simp [torusIndexEquiv], show (unitOFOfPolyHom (V := V) (E := E)
          (polyUnitEval V E F x) (norm_polyUnitEval_unitTorusInt_le_one F x) 0 : Subring.unitClosedBall F) = 1 from Subtype.ext (by
            change polyUnitEval V E F x (Polyannulus.monomial _ 0 1) = 1; simp [Polyannulus.monomial_zero_one]), map_one, mul_one]; rfl }
  let p₀ : (Spec (.of (TruncBallMod V E F ϖ n))).asOver (Spec (.of (TruncRing ϖ n))) ⟶ (TauCeti.SplitTorus.groupScheme (TruncRing ϖ n) (Fin g)).X :=
    Over.homMk (Spec.map (CommRingCat.ofHom trAlg.toRingHom) ≫ (splitTorusIsoHopfSpec (TruncRing ϖ n) g).inv.hom.hom.left) (by
      refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) (Over.w (splitTorusIsoHopfSpec (TruncRing ϖ n) g).inv.hom.hom)) ?_)
      change Spec.map (CommRingCat.ofHom trAlg.toRingHom) ≫ Spec.algebraMap (TruncRing ϖ n) _ = Spec.algebraMap (TruncRing ϖ n) _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext trAlg.commutes)
  suffices hp : p₀ = torusEvalMod ϖ n F x from congrArg Over.Hom.left hp.symm
  refine (TauCeti.SplitTorus.schemePointsMulEquiv (R := TruncRing ϖ n) (A := TruncBallMod V E F ϖ n)).injective ?_
  rw [show torusEvalMod ϖ n F x = (TauCeti.SplitTorus.schemePointsMulEquiv (R := TruncRing ϖ n) (A := TruncBallMod V E F ϖ n)).symm
    (unitTorusModUnits ϖ n F x) from rfl, MulEquiv.apply_symm_apply]
  ext i; rw [TauCeti.SplitTorus.schemePointsMulEquiv_apply_coe]; let G := TauCeti.SplitTorus.characterGroup (Fin g)
  have h1 : p₀.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (TruncRing ϖ n) G) = Spec.map (CommRingCat.ofHom trAlg.toRingHom) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (by dsimp [splitTorusIsoHopfSpec]; rw [TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left]; exact (eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))
  have h2 := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp (R := TruncRing ϖ n) (A := TruncBallMod V E F ϖ n) G p₀
  rw [h1, CommHopfAlgCat.mapMulEquiv_left] at h2
  have h2r : (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := TruncRing ϖ n) (A := TruncBallMod V E F ϖ n) G p₀).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) = trAlg (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) :=
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h2)) _).symm
  refine h2r.trans ?_
  have hsingle : trAlg (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1) = Ideal.Quotient.mk _ (unitOFOfPolyHom (V := V) (E := E)
      (polyUnitEval V E F x) (norm_polyUnitEval_unitTorusInt_le_one F x) (torusIndexEquiv g (Multiplicative.ofAdd (Finsupp.single i 1)))).val := by
    change truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n (polyUnitEval V E F x) _ (MonoidAlgebra.single _ 1) = _
    dsimp [truncEvalRingHom]; rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]; rfl
  rw [hsingle]; dsimp [unitTorusModUnits]; apply congrArg (Ideal.Quotient.mk _); apply Subtype.ext
  change polyUnitEval V E F x (Polyannulus.monomial (PolyannulusRadii.unit g) (torusIndexEquiv g (Multiplicative.ofAdd (Finsupp.single i 1))) 1) = (x.1 i : F)
  rw [polyUnitEval_monomial, map_one, one_mul, show torusIndexEquiv g (Multiplicative.ofAdd (Finsupp.single i 1)) = Pi.single i 1 from by
      ext j; simp [torusIndexEquiv, Pi.single_apply, Finsupp.single_apply, eq_comm], evalChar,
    Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
/-- Restriction of points along `r : W ⟶ (Over.pullback s).obj X` as a `MonoidHom`. -/
def restrictPullbackHom {S' S : Scheme.{0}} (s : S' ⟶ S) {X G : Over S} [GrpObj G] {W : Over S'} (r : W ⟶ (Over.pullback s).obj X) :
    (X ⟶ G) →* (W ⟶ (Over.pullback s).obj G) where
  toFun p := r ≫ (Over.pullback s).map p
  map_one' := (((yonedaMonObj ((Over.pullback s).obj G)).map r.op).hom.comp (Over.pullback s).homMonoidHom).map_one
  map_mul' p q := (((yonedaMonObj ((Over.pullback s).obj G)).map r.op).hom.comp (Over.pullback s).homMonoidHom).map_mul p q
/-- Mod `ϖ^(n+1)` restriction of `O_F`-points of `𝒜` to `S_n`-points of `𝒜_n`. -/
def restrictToTruncFiber (ϖ : V) (n : ℕ) (F : Type) [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F] :
    (specUnitBallOver V E F ⟶ 𝒜) →* let : Algebra (TruncRing ϖ n) _ := (truncToUnitBallMod V E F ϖ n).toAlgebra
      (Spec (.of (TruncBallMod V E F ϖ n))).asOver (Spec (.of (TruncRing ϖ n))) ⟶ truncFiber 𝒜 ϖ n :=
  let In : Ideal (Subring.unitClosedBall F) := Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set _)
  let : Algebra (TruncRing ϖ n) (TruncBallMod V E F ϖ n) := (truncToUnitBallMod V E F ϖ n).toAlgebra
  restrictPullbackHom (Spec.algebraMap V (TruncRing ϖ n)) (Over.homMk (Limits.pullback.lift (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk In)))
    (Spec.algebraMap (TruncRing ϖ n) (TruncBallMod V E F ϖ n)) (by
      dsimp [OverClass.asOver, Scheme.asOver, specUnitBallOver, Spec.algebraMap]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 2)) (Limits.pullback.lift_snd _ _ _))
omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Smooth 𝒜.hom] in
private lemma restrictToTruncFiber_fst (ϖ : V) (n : ℕ) (F : Type) [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F]
    (p : specUnitBallOver V E F ⟶ 𝒜) : let : Algebra (TruncRing ϖ n) _ := (truncToUnitBallMod V E F ϖ n).toAlgebra
    (restrictToTruncFiber ϖ n F p).left ≫ Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (TruncRing ϖ n)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set _)))) ≫ p.left := by
  let : Algebra (TruncRing ϖ n) (TruncBallMod V E F ϖ n) := (truncToUnitBallMod V E F ϖ n).toAlgebra
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p.left) (pullback.lift_fst _ _ _))))
omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Smooth 𝒜.hom] in
lemma eq_of_forall_restrictToTruncFiber (ϖ : V) (hϖ : Irreducible ϖ) (F : Type) [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (DVRFrac V E) F] {p q : specUnitBallOver V E F ⟶ 𝒜} (h : ∀ n, restrictToTruncFiber (𝒜 := 𝒜) ϖ n F p = restrictToTruncFiber ϖ n F q) : p = q :=
  Over.OverMorphism.ext (specLocalHom_eq_of_forall_mod_pow (vToOF (V := V) (E := E) (F := F) ϖ) (vToOF_ϖ_mem_maximalIdeal hϖ)
    (vToOF_pow_sep hϖ) fun n ↦ by
      have hn := congrArg (fun f ↦ f.left ≫ pullback.fst 𝒜.hom (Spec.algebraMap V (TruncRing ϖ n))) (h n)
      rwa [restrictToTruncFiber_fst, restrictToTruncFiber_fst] at hn)
section WithCoverAndField
variable (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
private lemma truncEvalRingHom_congr' {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F] (n : ℕ)
    {q₁ q₂ : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] F} (hq₁ : ∀ u : UnitTorusInt V E g, ‖q₁ u.1‖ ≤ 1)
    (hq₂ : ∀ u : UnitTorusInt V E g, ‖q₂ u.1‖ ≤ 1) (heq : q₁ = q₂) :
    truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n q₁ hq₁ = truncEvalRingHom (ϖ := ϖ) n q₂ hq₂ := by subst heq; rfl
/-- Integral `O_F`-point of `𝒜` obtained from chart `α`. -/
def unitTorusIntPtOfIdx (x : unitTorusSubgroup F g) (α : Fin C.M) (hα : ‖polyUnitEval V E F x (C.h α).1‖ = 1) : specUnitBallOver V E F ⟶ 𝒜 :=
  let : Algebra V (Subring.unitClosedBall F) := (vToOF (V := V) (E := E) (F := F)).toAlgebra
  let _ := 𝒜.hom.sectionsAlgebra (C.W α); let q := laurentEval F x hα; let hq := norm_laurentEval_le_one F x hα
  Over.homMk (Spec.map (CommRingCat.ofHom ((toBallAlgHom F q hq).comp (C.chartBallHom α)).toRingHom) ≫ (C.W_affine α).fromSpec) (by
    rw [Category.assoc, 𝒜.hom.fromSpec_toSpec (C.W_affine α), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact RingHom.ext fun v ↦ ((toBallAlgHom F q hq).comp (C.chartBallHom α)).commutes v)
/-- Mod `ϖ^(n+1)` formula for `unitTorusIntPtOfIdx C F x α`, independent of `α`. -/
theorem unitTorusIntPtOfIdx_mod_eq (n : ℕ) (x : unitTorusSubgroup F g) (α : Fin C.M) (hα : ‖polyUnitEval V E F x (C.h α).1‖ = 1) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set _)))) ≫
      (unitTorusIntPtOfIdx C F x α hα).left = (torusEvalMod ϖ n F x).left ≫ ((formalTorusLift 𝒜 ϖ hϖ j).liftHom n).left ≫
        Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (TruncRing ϖ n)) := by
  let : Algebra V (Subring.unitClosedBall F) := (vToOF (V := V) (E := E) (F := F)).toAlgebra
  let _ := 𝒜.hom.sectionsAlgebra (C.W α)
  let qk : Subring.unitClosedBall F →+* TruncBallMod V E F ϖ n := Ideal.Quotient.mk _; let q := laurentEval F x hα; let hq := norm_laurentEval_le_one F x hα
  let qP := q.comp (IsScalarTower.toAlgHom (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway (C.h α)))
  have hqP_eq : qP = polyUnitEval V E F x := laurentEval_comp F x hα
  have hqP : ∀ u : UnitTorusInt V E g, ‖qP u.1‖ ≤ 1 := fun u ↦ hqP_eq ▸ norm_polyUnitEval_unitTorusInt_le_one F x u
  let X0 : TateSub V E g := ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩
  have hu : IsUnit (truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n qP hqP (unitTorusIntToTrunc hϖ n (C.h α))) := by
    rw [← qP_unitTorusInt_mod_eq hϖ n qP hqP (C.h α)]
    refine isUnit_iff_exists_inv.mpr ⟨qk ⟨q (Ideal.Quotient.mk _ X0), Subring.mem_unitClosedBall.mpr (hq ⟨_, (Ideal.Quotient.norm_mk_le_norm _ _).trans
      (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by simp [X0, _root_.MvPowerSeries.coeff_X]; split_ifs <;> simp)⟩)⟩, ?_⟩
    rw [← map_mul, ← map_one qk]; apply congrArg qk; apply Subtype.ext
    change q (algebraMap _ (LaurentAway (C.h α)) (C.h α).1) * q (Ideal.Quotient.mk _ X0) = 1
    rw [← map_mul, show algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway (C.h α)) (C.h α).1 * Ideal.Quotient.mk _ X0 = 1 from
      TauCeti.LaurentFraction.algebraMap_mul_mk_X_natAdd (f := Fin.elim0) (g := fun _ : Fin 1 ↦ (C.h α).1) 0, map_one]
  let evTrunc : Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)) →+* TruncBallMod V E F ϖ n := IsLocalization.Away.lift _ hu
  have hcomp_ring : qk.comp ((toBallAlgHom F q hq).comp (C.chartBallHom α)).toRingHom = evTrunc.comp (C.chartTruncHom α n).toRingHom := by
    ext b; change qk ⟨q (C.chartBallHom α b).1, _⟩ = evTrunc (C.chartTruncHom α n b); rw [laurentAwayBall_mod_eq hϖ n (C.h α) q hq hu (C.chartBallHom α b), ← AlgHom.comp_apply, C.chartBallHom_spec α n]
  have hev : evTrunc.comp (algebraMap (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)))
      (Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)))) =
      truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n (polyUnitEval V E F x) (norm_polyUnitEval_unitTorusInt_le_one F x) :=
    (RingHom.ext fun a ↦ IsLocalization.Away.lift_eq (S := Localization.Away (unitTorusIntToTrunc hϖ n (C.h α)))
      (unitTorusIntToTrunc hϖ n (C.h α)) hu a).trans (truncEvalRingHom_congr' n hqP _ hqP_eq)
  have hl : (unitTorusIntPtOfIdx C F x α hα).left =
      Spec.map (CommRingCat.ofHom ((toBallAlgHom F q hq).comp (C.chartBallHom α)).toRingHom) ≫ (C.W_affine α).fromSpec := rfl
  rw [hl, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp_ring, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, C.chartTruncHom_spec α n, ← Category.assoc]
  dsimp only [torusAwayMap]
  have hcr : Spec.map (CommRingCat.ofHom ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).toRingEquiv.toRingHom) =
      (splitTorusIsoHopfSpec (TruncRing ϖ n) g).inv.hom.hom.left ≫ (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom.left ≫
        (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.hom := specMap_overGrpAlgEquivOfIso' (torusOpenLiftIso 𝒜 ϖ hϖ j n)
  have hincl : ((formalTorusLift 𝒜 ϖ hϖ j).liftHom n).left ≫ Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (TruncRing ϖ n)) =
      (torusOpenLiftIso 𝒜 ϖ hϖ j n).hom.hom.hom.left ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n := Category.assoc _ _ _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hev, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, hcr, torusEvalMod_eq_truncEvalRingHom n F x, hincl]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))))))).trans (Category.assoc _ _ _).symm
/-- Underlying map of `unitTorusIntPt`. -/
def unitTorusIntPtFun (x : unitTorusSubgroup F g) : specUnitBallOver V E F ⟶ 𝒜 :=
  unitTorusIntPtOfIdx C F x _ (exists_norm_polyUnitEval_h_eq_one C F x).choose_spec
private lemma restrictToTruncFiber_intFun (n : ℕ) (x : unitTorusSubgroup F g) :
    restrictToTruncFiber ϖ n F (unitTorusIntPtFun C F x) = torusEvalMod (V := V) (E := E) ϖ n F x ≫ (formalTorusLift 𝒜 ϖ hϖ j).liftHom n := by
  let : Algebra (TruncRing ϖ n) (TruncBallMod V E F ϖ n) := (truncToUnitBallMod V E F ϖ n).toAlgebra
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · rw [restrictToTruncFiber_fst]; exact unitTorusIntPtOfIdx_mod_eq C F n x _ _
  · exact (Over.w _).trans (Over.w _).symm
/-- The integral unit-torus group homomorphism `unitTorusSubgroup F g →* (specUnitBallOver ⟶ 𝒜)`. -/
def unitTorusIntPt : unitTorusSubgroup F g →* (specUnitBallOver V E F ⟶ 𝒜) where
  toFun := unitTorusIntPtFun C F
  map_one' := eq_of_forall_restrictToTruncFiber ϖ hϖ F fun n ↦ by
    let : Algebra (TruncRing ϖ n) (TruncBallMod V E F ϖ n) := (truncToUnitBallMod V E F ϖ n).toAlgebra
    have := (formalTorusLift 𝒜 ϖ hϖ j).isMonHom_liftHom n
    have h1 : torusEvalMod (V := V) (E := E) (g := g) ϖ n F 1 = 1 := by dsimp [torusEvalMod]; rw [(unitTorusModUnits (V := V) (E := E) ϖ n F).map_one, map_one]
    rw [restrictToTruncFiber_intFun, h1, MonObj.one_comp, (restrictToTruncFiber ϖ n F).map_one]
  map_mul' x y := eq_of_forall_restrictToTruncFiber ϖ hϖ F fun n ↦ by
    let : Algebra (TruncRing ϖ n) (TruncBallMod V E F ϖ n) := (truncToUnitBallMod V E F ϖ n).toAlgebra; have := (formalTorusLift 𝒜 ϖ hϖ j).isMonHom_liftHom n
    let e := TauCeti.SplitTorus.schemePointsMulEquiv (R := TruncRing ϖ n) (A := TruncBallMod V E F ϖ n) (sigma := Fin g)
    have h1 : torusEvalMod (V := V) (E := E) ϖ n F (x * y) = torusEvalMod (V := V) (E := E) ϖ n F x * torusEvalMod (V := V) (E := E) ϖ n F y :=
      e.symm.map_mul _ _ ▸ congrArg e.symm ((unitTorusModUnits (V := V) (E := E) ϖ n F).map_mul x y)
    rw [restrictToTruncFiber_intFun, h1, MonObj.mul_comp, ← restrictToTruncFiber_intFun C F n x, ← restrictToTruncFiber_intFun C F n y, (restrictToTruncFiber ϖ n F).map_mul]
lemma unitTorusIntPt_eq_ofIdx (x : unitTorusSubgroup F g) (α : Fin C.M) (hα : ‖polyUnitEval V E F x (C.h α).1‖ = 1) :
    unitTorusIntPt C F x = unitTorusIntPtOfIdx C F x α hα :=
  Over.OverMorphism.ext (specLocalHom_eq_of_forall_mod_pow (vToOF (V := V) (E := E) (F := F) ϖ) (vToOF_ϖ_mem_maximalIdeal hϖ)
    (vToOF_pow_sep hϖ) fun n ↦ (unitTorusIntPtOfIdx_mod_eq C F n x _ _).trans (unitTorusIntPtOfIdx_mod_eq C F n x α hα).symm)
/-- Generic-fiber unit-torus group homomorphism `unitTorusSubgroup F g →* (specExtOver ⟶ A_E)`. -/
def unitTorusPt : unitTorusSubgroup F g →* (specExtOver V E F ⟶ (Over.pullback (Spec.algebraMap V E)).obj 𝒜) :=
  (restrictPullbackHom (Spec.algebraMap V E) (Over.homMk (Limits.pullback.lift (Spec.map (CommRingCat.ofHom (Subring.unitClosedBall F).subtype))
    (specExtOver V E F).hom (by dsimp [specUnitBallOver, specExtOver, Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 2)) (Limits.pullback.lift_snd _ _ _))).comp (unitTorusIntPt C F)
lemma unitTorusPt_eq_chartMorph (x : unitTorusSubgroup F g) (α : Fin C.M) (hα : ‖polyUnitEval V E F x (C.h α).1‖ = 1) :
    (unitTorusPt C F x).left = Spec.map (CommRingCat.ofHom (laurentEval F x hα).toRingHom) ≫ C.chartMorph α := by
  apply pullback.hom_ext
  · have hfst : (unitTorusPt C F x).left ≫ pullback.fst 𝒜.hom (Spec.algebraMap V E) = Spec.map (CommRingCat.ofHom (Subring.unitClosedBall F).subtype) ≫ (unitTorusIntPt C F x).left :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (unitTorusIntPt C F x).left) (pullback.lift_fst _ _ _))))
    rw [hfst, unitTorusIntPt_eq_ofIdx C F x α hα]; simp only [unitTorusIntPtOfIdx, Over.homMk_left, TorusAffineCoverData.chartMorph, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]; congr 3
  · change (unitTorusPt C F x).left ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom = (Spec.map _ ≫ C.chartMorph α) ≫ ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).hom
    rw [Over.w, Category.assoc, C.chartMorph_over]; dsimp [specExtOver, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext e; exact ((laurentEval F x hα).commutes _).symm
end WithCoverAndField
private lemma eq_laurentEval {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F]
    {x : unitTorusSubgroup F g} {h : UnitTorusInt V E g} (hh : ‖polyUnitEval V E F x h.1‖ = 1) (ψ : LaurentAway h →ₐ[DVRFrac V E] F)
    (hcont : Continuous (ψ.toRingHom.comp (Ideal.Quotient.mk (laurentFractionIdeal Fin.elim0 _))))
    (hcomp : ψ.comp (IsScalarTower.toAlgHom (DVRFrac V E) _ _) = polyUnitEval V E F x) : ψ = laurentEval F x hh := by
  let P₁ := Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g); refine Ideal.Quotient.algHom_ext (DVRFrac V E) (AlgHom.toRingHom_injective ?_)
  refine (_root_.MvPowerSeries.eq_restrictedEval₂ (polyUnitEval V E F x).toRingHom (fun _ : Fin 1 ↦ (polyUnitEval V E F x h.1)⁻¹)
    (norm_polyUnitEval_le F x) (fun _ ↦ by simp [hh]) _ hcont (fun r ↦ AlgHom.congr_fun hcomp r) (fun i ↦ ?_)).trans (RingHom.ext fun _ ↦ rfl)
  fin_cases i; change ψ (Ideal.Quotient.mk _ ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩) = _
  have hm1 : algebraMap P₁ (LaurentAway h) h.1 * Ideal.Quotient.mk _ ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩ = 1 :=
    TauCeti.LaurentFraction.algebraMap_mul_mk_X_natAdd (f := Fin.elim0) (g := fun _ : Fin 1 ↦ h.1) 0
  have hm : ψ (algebraMap P₁ _ h.1) * ψ (Ideal.Quotient.mk _ ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩) = 1 := by rw [← map_mul, hm1, map_one]
  rw [show ψ (algebraMap P₁ _ h.1) = polyUnitEval V E F x h.1 from AlgHom.congr_fun hcomp h.1] at hm; exact eq_inv_of_mul_eq_one_right hm
/-- Compatibility of `unitTorusPt` with `stdCoverChartMorph` on `U_cover hϖ C t`. -/
theorem unitTorusPt_eq_stdCoverChartMorph (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type) [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F] (x : unitTorusSubgroup F g) (t : T_cover hϖ C) (_ : ‖polyUnitEval V E F x t.1‖ = 1)
    (q_t : (U_cover hϖ C t).sections →ₐ[DVRFrac V E] F) (hq_comp : q_t.comp (U_cover hϖ C t).toSections = polyUnitEval V E F x)
    (hq_cont : let := (U_cover hϖ C t).isAffinoidAlgebra.residueNormedCommRing; Continuous q_t) :
    (unitTorusPt C F x).left = Spec.map (CommRingCat.ofHom q_t.toRingHom) ≫ stdCoverChartMorph hϖ C t := by
  classical
  let α := chooseCoverIdx hϖ C t; have hα : ‖polyUnitEval V E F x (C.h α).1‖ = 1 := by rwa [chooseCoverIdx_spec hϖ C t]
  rw [unitTorusPt_eq_chartMorph C F x α hα, stdCoverChartMorph, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 3
  have heq : q_t.comp (toStdCover hϖ C t) = laurentEval F x hα := by
    let _ := (U_cover hϖ C t).isAffinoidAlgebra.residueNormedCommRing; let _ := (U_cover hϖ C t).isAffinoidAlgebra.residueNormedAlgebra
    have : IsUltrametricDist (U_cover hϖ C t).sections := (U_cover hϖ C t).isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing
    have : CompleteSpace (U_cover hϖ C t).sections := (U_cover hϖ C t).isAffinoidAlgebra.completeSpace_residueNormedCommRing
    have : IsNoetherianRing (TateSub V E g) := ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)).isRestricted_subring (τ := Fin 1)).isNoetherianRing
    have hto : (toStdCover hϖ C t).comp (IsScalarTower.toAlgHom (DVRFrac V E) _ _) = (U_cover hϖ C t).toSections := by
      let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
      exact ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0) (g := fun _ : Fin 1 ↦ (C.h α).1)).existsUnique_algHom
        (U_cover hϖ C t).isAffinoidAlgebra (U_cover hϖ C t).toSections (by
          rintro _ ⟨y, rfl⟩; rw [mem_laurentDomain]; refine ⟨fun i ↦ i.elim0, fun _ ↦ ?_⟩
          let xpt := (U_cover hϖ C t).isAffinoidAlgebra.maximalSpectrumComap (U_cover hϖ C t).toSections y
          have hy := (U_cover_mem_iff hϖ C t xpt).mp ((U_cover hϖ C t).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩)
          obtain ⟨β, hβ⟩ := C.exists_pointNorm_eq_one xpt
          have h1 : 1 ≤ pointNorm (DVRFrac V E) xpt (C.h α).1 := by rw [chooseCoverIdx_spec hϖ C t]; exact hβ ▸ hy.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
          exact h1)).exists.choose_spec
    exact eq_laurentEval hα _ (hq_cont.comp ((U_cover hϖ C t).isAffinoidAlgebra.continuous_algHom ((toStdCover hϖ C t).comp (Ideal.Quotient.mkₐ (DVRFrac V E) _)))) (by rw [AlgHom.comp_assoc, hto, hq_comp])
  exact congrArg AlgHom.toRingHom heq.symm
/-- Injectivity of `unitTorusPt C F`. -/
theorem unitTorusPt_injective [IsSeparated 𝒜.hom] (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) (F : Type)
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra (DVRFrac V E) F] : Function.Injective (unitTorusPt C F) := by
  intro x y hxy
  have hint_left : (unitTorusIntPt C F x).left = (unitTorusIntPt C F y).left := by
    have hfst (z : unitTorusSubgroup F g) : (unitTorusPt C F z).left ≫ pullback.fst 𝒜.hom (Spec.algebraMap V E) =
        Spec.map (CommRingCat.ofHom (Subring.unitClosedBall F).subtype) ≫ (unitTorusIntPt C F z).left :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (unitTorusIntPt C F z).left) (pullback.lift_fst _ _ _))))
    have hs := (hfst x).symm.trans ((congrArg (fun f ↦ f.left ≫ pullback.fst 𝒜.hom (Spec.algebraMap V E)) hxy).trans (hfst y))
    have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (Subring.unitClosedBall F).subtype)) :=
      (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).mpr Subtype.coe_injective
    exact TauCeti.ext_of_isSchemeTheoreticallyDominant _ 𝒜.hom ((Over.w (unitTorusIntPt C F x)).trans (Over.w (unitTorusIntPt C F y)).symm) hs
  ext i; apply sub_eq_zero.mp
  have hdiff_mem (n : ℕ) : ⟨(x.1 i : F), Subring.mem_unitClosedBall.mpr (x.2 i).le⟩ - ⟨(y.1 i : F), Subring.mem_unitClosedBall.mpr (y.2 i).le⟩ ∈
      Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set _) := by
    let : Algebra (TruncRing ϖ n) (TruncBallMod V E F ϖ n) := (truncToUnitBallMod V E F ϖ n).toAlgebra; have := (formalTorusLift 𝒜 ϖ hϖ j).isOpenImmersion_liftHom n
    have hmod := (restrictToTruncFiber_intFun C F n x).symm.trans <|
      (congrArg (restrictToTruncFiber ϖ n F) (Over.OverMorphism.ext hint_left)).trans (restrictToTruncFiber_intFun C F n y)
    have : Mono ((formalTorusLift 𝒜 ϖ hϖ j).liftHom n) := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono ((formalTorusLift 𝒜 ϖ hϖ j).liftHom n).left))
    have hmu := congrArg (fun p ↦ TauCeti.SplitTorus.schemePointsMulEquiv (R := TruncRing ϖ n) (A := TruncBallMod V E F ϖ n) p i)
      ((cancel_mono ((formalTorusLift 𝒜 ϖ hϖ j).liftHom n)).mp hmod)
    dsimp [torusEvalMod] at hmu; rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at hmu; exact Ideal.Quotient.eq.mp (congrArg Units.val hmu)
  exact congrArg Subtype.val (vToOF_pow_sep hϖ _ hdiff_mem)
/-- Functoriality of `unitTorusPt` under isometric `DVRFrac V E`-algebra maps `φ : F₁ →ₐ F₂`. -/
theorem unitTorusPt_functorial (C : TorusAffineCoverData E 𝒜 ϖ hϖ j) {F₁ F₂ : Type} [NormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] [NormedAlgebra (DVRFrac V E) F₁] [NormedField F₂] [IsUltrametricDist F₂] [CompleteSpace F₂]
    [NormedAlgebra (DVRFrac V E) F₂] (φ : F₁ →ₐ[DVRFrac V E] F₂) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (x : unitTorusSubgroup F₁ g) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (unitTorusPt C F₁ x).left =
      (unitTorusPt C F₂ ⟨fun i ↦ Units.map φ.toMonoidHom (x.1 i), fun i ↦ (hφ _).trans (x.2 i)⟩).left := by
  let y : unitTorusSubgroup F₂ g := ⟨fun i ↦ Units.map φ.toMonoidHom (x.1 i), fun i ↦ (hφ _).trans (x.2 i)⟩
  obtain ⟨α, hα1⟩ := exists_norm_polyUnitEval_h_eq_one C F₁ x; have hcont : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun a ↦ by simp [hφ]
  have hpoly : φ.comp (polyUnitEval V E F₁ x) = polyUnitEval V E F₂ y := by
    ext f; have hts := ((Polyannulus.summable_evalTerm (PolyannulusRadii.unit g) x.1
      (fun i ↦ ⟨by simp [PolyannulusRadii.unit, x.2 i], by simp [PolyannulusRadii.unit, x.2 i]⟩) f).hasSum.map φ.toAddMonoidHom hcont).tsum_eq
    change φ (∑' m : Fin g → ℤ, algebraMap (DVRFrac V E) F₁ (f.coeff m) * (evalChar m x.1).val) = ∑' m : Fin g → ℤ, algebraMap (DVRFrac V E) F₂ (f.coeff m) * (evalChar m y.1).val
    rw [show φ (∑' m : Fin g → ℤ, algebraMap (DVRFrac V E) F₁ (f.coeff m) * (evalChar m x.1).val) = φ.toAddMonoidHom (∑' m : Fin g → ℤ, _) from rfl, ← hts]
    refine tsum_congr fun m ↦ ?_; change φ (algebraMap (DVRFrac V E) F₁ (f.coeff m) * (evalChar m x.1).val) = _
    rw [map_mul, φ.commutes]; exact congrArg (_ * ·) (congrArg Units.val (map_evalChar (Units.map φ.toMonoidHom) m x.1))
  have hα2 : ‖polyUnitEval V E F₂ y (C.h α).1‖ = 1 := by rw [← hpoly, AlgHom.comp_apply, hφ, hα1]
  rw [unitTorusPt_eq_chartMorph C F₁ x α hα1, unitTorusPt_eq_chartMorph C F₂ y α hα2, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 3
  refine congrArg AlgHom.toRingHom (eq_laurentEval hα2 (φ.comp (laurentEval F₁ x hα1)) ?_ (by rw [AlgHom.comp_assoc, laurentEval_comp, hpoly]))
  have hφ1 : (laurentEval F₁ x hα1).toRingHom.comp (Ideal.Quotient.mk (laurentFractionIdeal Fin.elim0 _)) =
      _root_.MvPowerSeries.restrictedEval₂ (polyUnitEval V E F₁ x).toRingHom (fun _ : Fin 1 ↦ (polyUnitEval V E F₁ x (C.h α).1)⁻¹)
        (norm_polyUnitEval_le F₁ x) (fun _ ↦ by simp [hα1]) := rfl
  change Continuous (φ.toRingHom.comp ((laurentEval F₁ x hα1).toRingHom.comp (Ideal.Quotient.mk _))); rw [hφ1]; exact hcont.comp (_root_.MvPowerSeries.continuous_restrictedEval₂ _ _ _ _)
end PointsAndGroupHom
end Lib.AlgebraicGeometry.Degeneration
