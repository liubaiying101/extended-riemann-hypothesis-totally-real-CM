module

public import Lib.AlgebraicGeometry.Degeneration.DVRCompleteExt
public import Lib.AlgebraicGeometry.Degeneration.PeriodLattice
public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeDiscrete
public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeRank
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusOps
public import Lib.AlgebraicGeometry.Degeneration.ProjectiveMorphGlue
public import Lib.AlgebraicGeometry.Degeneration.SmoothGroupCharts
public import Lib.AlgebraicGeometry.Degeneration.TorusExtension
public import Lib.AlgebraicGeometry.Degeneration.TorusOpenSubgroup
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreBase
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import Lib.AlgebraicGeometry.Degeneration.ProjectiveCompactGroupExt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.RingTheory.Affinoid.SupSeminorm

/-! # Thickened polyannulus point evaluation, base change of points, and fine uniformizer extensions -/
@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

lemma norm_spectralNorm_tower {K₀ K₁ L : Type*} [NontriviallyNormedField K₀] [IsUltrametricDist K₀] [CompleteSpace K₀]
    [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedAlgebra K₀ K₁]
    [Field L] [Algebra K₁ L] [Algebra.IsAlgebraic K₁ L] [Algebra K₀ L] [IsScalarTower K₀ K₁ L] [Algebra.IsAlgebraic K₀ L] (x : L) :
    @norm L (spectralNorm.normedField K₀ L).toNorm x = @norm L (spectralNorm.normedField K₁ L).toNorm x := by
  have h1 : @norm L (spectralNorm.normedField K₁ L).toNorm x = spectralNorm K₀ L x := by
    let : NormedField L := spectralNorm.normedField K₁ L; let : NormedAlgebra K₁ L := spectralNorm.normedAlgebra K₁ L
    let : NormedAlgebra K₀ L := { norm_smul_le := fun _ _ ↦ by rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply K₀ K₁ L, norm_algebraMap', norm_algebraMap'] }
    exact TauCeti.norm_eq_spectralNorm K₀ (Algebra.IsAlgebraic.isAlgebraic x)
  have h0 : @norm L (spectralNorm.normedField K₀ L).toNorm x = spectralNorm K₀ L x := by
    let : NormedField L := spectralNorm.normedField K₀ L; let : NormedAlgebra K₀ L := spectralNorm.normedAlgebra K₀ L; exact TauCeti.norm_eq_spectralNorm K₀ (Algebra.IsAlgebraic.isAlgebraic x)
  exact h0.trans h1.symm

/-- Evaluates a thickened polyannulus morphism `u_thick : Spec (Polyannulus K₁ g r_thick) ⟶ A` at an `F`-point `x : Fin g → Fˣ`. -/
def thickEvalPt {K₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] {g : ℕ} {r_thick : PolyannulusRadii g}
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] (x : Fin g → Fˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r_thick.R i) :
    Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Over.pullback (Spec.algebraMap K₁ F)).obj A :=
  let ev := Polyannulus.eval (L := F) r_thick x hx
  (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K₁ F) (Grp.mk A) (Over.mk (𝟙 (Spec (CommRingCat.of F))))).symm <|
    Over.homMk (Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ u_thick.left) (by
      rw [Category.assoc, u_thick.w]; dsimp only [Over.map_obj_hom, Over.mk_hom, Spec.algebraMap]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show ev.toRingHom.comp (algebraMap K₁ _) = algebraMap K₁ F from RingHom.ext ev.commutes]; exact (Category.id_comp _).symm)
lemma thickEvalPt_fst {K₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] {g : ℕ} {r_thick : PolyannulusRadii g}
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] (x : Fin g → Fˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r_thick.R i) :
    (thickEvalPt A u_thick F x hx).left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ F) = Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F) r_thick x hx).toRingHom) ≫ u_thick.left := by
  have h := TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left (Spec.algebraMap K₁ F) (Grp.mk A) (Over.mk (𝟙 (Spec (.of F)))) (thickEvalPt A u_thick F x hx)
  erw [← h]; dsimp only [thickEvalPt]; rw [MulEquiv.apply_symm_apply]; rfl

/-- Base-change homomorphism on points of `A` induced by `e : F →ₐ[K₁] F'`. -/
def baseChangePtsMap {K₁ : Type} [Field K₁] (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] {F F' : Type} [Field F] [Algebra K₁ F] [Field F'] [Algebra K₁ F'] (e : F →ₐ[K₁] F') :
    (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Over.pullback (Spec.algebraMap K₁ F)).obj A) →* (Over.mk (𝟙 (Spec (CommRingCat.of F'))) ⟶ (Over.pullback (Spec.algebraMap K₁ F')).obj A) :=
  let sOver : (Over.map (Spec.algebraMap K₁ F')).obj (Over.mk (𝟙 (Spec (.of F')))) ⟶ (Over.map (Spec.algebraMap K₁ F)).obj (Over.mk (𝟙 (Spec (.of F)))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom e.toRingHom)) (by
      dsimp only [Over.map_obj_hom, Over.mk_hom, Spec.algebraMap]; erw [Category.id_comp, Category.id_comp]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show e.toRingHom.comp (algebraMap K₁ F) = algebraMap K₁ F' from RingHom.ext fun c ↦ e.commutes c])
  let pre : ((Over.map (Spec.algebraMap K₁ F)).obj (Over.mk (𝟙 (Spec (.of F)))) ⟶ A) →* ((Over.map (Spec.algebraMap K₁ F')).obj (Over.mk (𝟙 (Spec (.of F')))) ⟶ A) :=
    { toFun := fun p ↦ sOver ≫ p
      map_one' := by change sOver ≫ (CartesianMonoidalCategory.toUnit _ ≫ η[A]) = _; rw [← Category.assoc, Subsingleton.elim (sOver ≫ CartesianMonoidalCategory.toUnit _) (CartesianMonoidalCategory.toUnit _)]; rfl
      map_mul' := fun p q ↦ by change sOver ≫ (CartesianMonoidalCategory.lift p q ≫ μ[A]) = _; rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]; rfl }
  (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K₁ F') (Grp.mk A) (Over.mk (𝟙 (Spec (.of F'))))).symm.toMonoidHom.comp
    (pre.comp (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K₁ F) (Grp.mk A) (Over.mk (𝟙 (Spec (.of F))))).toMonoidHom)
lemma baseChangePtsMap_apply_left {K₁ : Type} [Field K₁] (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] {F F' : Type} [Field F] [Algebra K₁ F] [Field F'] [Algebra K₁ F'] (e : F →ₐ[K₁] F')
    (p : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Over.pullback (Spec.algebraMap K₁ F)).obj A) :
    (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K₁ F') (Grp.mk A) (Over.mk (𝟙 (Spec (.of F')))) (baseChangePtsMap A e p)).left =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K₁ F) (Grp.mk A) (Over.mk (𝟙 (Spec (.of F)))) p).left := by
  dsimp only [baseChangePtsMap]; erw [MonoidHom.comp_apply, MulEquiv.apply_symm_apply]; rfl
lemma baseChangePtsMap_injective {K₁ : Type} [Field K₁] (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] {F F' : Type} [Field F] [Algebra K₁ F] [Field F'] [Algebra K₁ F'] (e : F →ₐ[K₁] F') :
    Function.Injective (baseChangePtsMap A e) := by
  let A_F := (Over.pullback (Spec.algebraMap K₁ F)).obj A
  intro p q hpq; have hpq' := congrArg (fun z ↦ (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K₁ F') (Grp.mk A) (Over.mk (𝟙 (Spec (.of F')))) z).left) hpq
  rw [baseChangePtsMap_apply_left, baseChangePtsMap_apply_left] at hpq'; erw [TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left, TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left] at hpq'
  refine fieldBaseChange_pts_injective e.toRingHom A_F (Over.OverMorphism.ext (Limits.pullback.hom_ext ?_ ?_))
  · change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ p.left) ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ F) =
      (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ q.left) ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ F); rw [Category.assoc, Category.assoc]; exact hpq'
  · change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ p.left) ≫ A_F.hom = (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ q.left) ≫ A_F.hom; rw [Category.assoc, Over.w p, Category.assoc, Over.w q]
lemma baseChangePtsMap_thickEvalPt {K₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] {g : ℕ} {r_thick : PolyannulusRadii g}
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) {F F' : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedAlgebra K₁ F] [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F'] [NormedAlgebra K₁ F'] (e : F →ₐ[K₁] F') (he : ∀ a, ‖e a‖ = ‖a‖)
    (x : Fin g → Fˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r_thick.R i) :
    baseChangePtsMap A e (thickEvalPt A u_thick F x hx) = thickEvalPt A u_thick F' (torusMap e.toRingHom g x) (fun i ↦ by simpa [torusMap, he] using hx i) := by
  apply (TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap K₁ F') (Grp.mk A) (Over.mk (𝟙 (Spec (.of F'))))).injective; apply Over.OverMorphism.ext
  rw [baseChangePtsMap_apply_left]; dsimp only [thickEvalPt]; erw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.eval r_thick x hx).toRingHom) ≫ u_thick.left = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 3; ext f
  have hts := ((Polyannulus.summable_evalTerm r_thick x hx f).hasSum.map e.toAddMonoidHom (AddMonoidHomClass.continuous_of_bound e 1 fun a ↦ by simp [he])).tsum_eq
  change e (Polyannulus.eval r_thick x hx f) = Polyannulus.eval r_thick (torusMap e.toRingHom g x) _ f; rw [Polyannulus.eval_apply, Polyannulus.eval_apply]
  change e.toAddMonoidHom (∑' m : Fin g → ℤ, algebraMap K₁ F (f.coeff m) * (evalChar m x).val) = _; rw [← hts]; refine tsum_congr fun m ↦ ?_
  change e (algebraMap K₁ F (f.coeff m) * (evalChar m x).val) = _; rw [map_mul, e.commutes]; congr 1; exact congrArg Units.val (map_evalChar (Units.map e.toMonoidHom) m x)
lemma thickEvalPt_one {K₁ F : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F]
    {g : ℕ} {r_thick : PolyannulusRadii g} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_lo : ∀ i, r_thick.ρ i ≤ 1 - δ) (hδ_hi : ∀ i, 1 + δ ≤ r_thick.R i)
    (h1 : thickEvalPt A u_thick K₁ 1 (fun i ↦ ⟨(hδ_lo i).trans ((sub_le_self 1 hδ0.le).trans_eq (norm_one (α := K₁)).symm), (norm_one (α := K₁)).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi i))⟩) = 1) :
    thickEvalPt A u_thick F 1 (fun i ↦ ⟨(hδ_lo i).trans ((sub_le_self 1 hδ0.le).trans_eq (norm_one (α := F)).symm), (norm_one (α := F)).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi i))⟩) = 1 := by
  have hbt := baseChangePtsMap_thickEvalPt A u_thick (Algebra.ofId K₁ F) (fun _ ↦ by change ‖algebraMap K₁ F _‖ = _; rw [norm_algebraMap']) 1
    (fun i ↦ ⟨(hδ_lo i).trans ((sub_le_self 1 hδ0.le).trans_eq (norm_one (α := K₁)).symm), (norm_one (α := K₁)).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi i))⟩)
  simpa [h1] using hbt.symm
lemma polyannulus_algHom_norm_le {E₁ F : Type} [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] {g : ℕ} {r : PolyannulusRadii g}
    (hr_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r)) [Field F] [Algebra E₁ F] [Module.Finite E₁ F] (ψ : Polyannulus E₁ g r →ₐ[E₁] F) (f : Polyannulus E₁ g r) :
    let : NormedField F := spectralNorm.normedField E₁ F; ‖ψ f‖ ≤ ‖f‖ := by
  dsimp only; let : NormedField F := spectralNorm.normedField E₁ F; let : NormedAlgebra E₁ F := spectralNorm.normedAlgebra E₁ F; let m := RingHom.ker ψ.toRingHom
  have hm : m.IsMaximal := by
    have : IsDomain (Polyannulus E₁ g r ⧸ m) := (Ideal.Quotient.isDomain_iff_prime m).mpr (RingHom.ker_isPrime _)
    let q : Polyannulus E₁ g r ⧸ m →ₐ[E₁] F := { toRingHom := RingHom.kerLift ψ.toRingHom, commutes' c := by rw [RingHom.toFun_eq_coe, ← Ideal.Quotient.mk_algebraMap, RingHom.kerLift_mk]; exact ψ.commutes c }
    have : Module.Finite E₁ (Polyannulus E₁ g r ⧸ m) := Module.Finite.of_injective q.toLinearMap (RingHom.kerLift_injective _)
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mpr (IsField.of_isDomain_of_finite E₁ _)
  rw [TauCeti.norm_eq_spectralNorm E₁ (Algebra.IsAlgebraic.isAlgebraic _), ← TauCeti.pointNorm_eq_spectralNorm (x := ⟨m, hm⟩) le_rfl f]; exact hr_aff.pointNorm_le_norm ⟨m, hm⟩ f
open Classical in
lemma polyannulus_algHom_eq_eval {E₁ F : Type} [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] {g : ℕ} {r : PolyannulusRadii g}
    (hr_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r)) [Field F] [Algebra E₁ F] [Module.Finite E₁ F] (ψ : Polyannulus E₁ g r →ₐ[E₁] F) (x : Fin g → Fˣ)
    (hx : ∀ i, (let : NormedField F := spectralNorm.normedField E₁ F; r.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r.R i)) (hx_eq : ∀ i, (x i : F) = ψ (Polyannulus.monomial r (Pi.single i 1) 1)) :
    let : NormedField F := spectralNorm.normedField E₁ F; let : IsUltrametricDist F := isUltrametricDist_spectralNorm E₁ F; let : CompleteSpace F := completeSpace_spectralNorm E₁ F
    let : NormedAlgebra E₁ F := spectralNorm.normedAlgebra E₁ F; ψ = Polyannulus.eval r x hx := by
  let : NormedField F := spectralNorm.normedField E₁ F; let : IsUltrametricDist F := isUltrametricDist_spectralNorm E₁ F; let : CompleteSpace F := completeSpace_spectralNorm E₁ F; let : NormedAlgebra E₁ F := spectralNorm.normedAlgebra E₁ F
  have hψ_bd := polyannulus_algHom_norm_le hr_aff ψ
  have hmon (n : Fin g → ℤ) (c : E₁) : ψ (Polyannulus.monomial r n c) = Polyannulus.eval r x hx (Polyannulus.monomial r n c) := by
    let u : Fin g → (Polyannulus E₁ g r)ˣ := fun i ↦ (Polyannulus.isUnit_monomial r (Pi.single i 1) one_ne_zero).unit
    have hnat (i : Fin g) (a : Polyannulus E₁ g r) (z : ℤ) (ha : a = Polyannulus.monomial r (Pi.single i z) 1) (k : ℕ) : a ^ k = Polyannulus.monomial r (Pi.single i (k * z)) 1 := by
      induction k with | zero => simp [Polyannulus.monomial_zero_one] | succ k ih => rw [pow_succ, ih, ha, Polyannulus.monomial_mul, mul_one]; congr 1; ext j; by_cases h : j = i <;> simp [h]; ring
    have hzpow (i : Fin g) (z : ℤ) : (u i ^ z).val = Polyannulus.monomial r (Pi.single i z) 1 := by
      cases z with
      | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; simpa using hnat i (u i).val 1 (IsUnit.unit_spec _) k
      | negSucc k =>
        have hinv : (u i)⁻¹.val = Polyannulus.monomial r (Pi.single i (-1)) 1 := by rw [← Units.mul_eq_one_iff_inv_eq, IsUnit.unit_spec, Polyannulus.monomial_mul, mul_one, ← Polyannulus.monomial_zero_one]; congr 1; ext j; by_cases h : j = i <;> simp [h]
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; simpa [Int.negSucc_eq] using hnat i (u i)⁻¹.val (-1) hinv (k + 1)
    have hfin : ∀ s : Finset (Fin g), ∏ i ∈ s, Polyannulus.monomial r (Pi.single i (n i)) (1 : E₁) = Polyannulus.monomial r (∑ i ∈ s, Pi.single i (n i)) 1 := fun s ↦ by
      induction s using Finset.induction_on with | empty => simp [Polyannulus.monomial_zero_one] | insert a s ha ih => rw [Finset.prod_insert ha, ih, Polyannulus.monomial_mul, Finset.sum_insert ha, mul_one]
    have hprod : Polyannulus.monomial r n c = algebraMap E₁ _ c * (∏ i : Fin g, u i ^ n i).val := by
      rw [Units.coe_prod]; simp_rw [hzpow, hfin Finset.univ]; rw [show (∑ i : Fin g, Pi.single i (n i)) = n from funext fun j ↦ by simp, Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul, mul_one, zero_add]
    have hmp : ψ (∏ i : Fin g, u i ^ n i).val = (evalChar n x).val := by
      rw [Units.coe_prod, map_prod]; simp only [evalChar, Units.coe_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_; change (Units.map ψ.toRingHom.toMonoidHom (u i ^ n i)).val = (x i ^ n i).val; rw [map_zpow]; congr 2; exact Units.ext (by simp [u, hx_eq i])
    rw [Polyannulus.eval_monomial, hprod, map_mul, ψ.commutes, hmp]
  ext f; refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  have hfin := f.finite_norm_coeff_mul_weight_ge (half_pos hε); let fs := ∑ m ∈ hfin.toFinset, Polyannulus.monomial r m (f.coeff m)
  have hsum (u : Finset (Fin g → ℤ)) (k : Fin g → ℤ) : (∑ m ∈ u, Polyannulus.monomial r m (f.coeff m)).coeff k = if k ∈ u then f.coeff k else 0 := by
    induction u using Finset.induction_on with | empty => simp | insert a u ha ih => rw [Finset.sum_insert ha, Polyannulus.add_coeff, ih, Polyannulus.monomial_coeff]; split_ifs <;> simp_all
  have hfs_lt : ‖f - fs‖ < ε := (Polyannulus.norm_le_iff.mpr fun k ↦ by
    rw [Polyannulus.sub_coeff, hsum]; split_ifs with hk; · simp [(half_pos hε).le]
    · rw [sub_zero]; exact (not_le.mp fun hge ↦ hk (hfin.mem_toFinset.mpr hge)).le).trans_lt (half_lt_self hε)
  rw [show ψ f - Polyannulus.eval r x hx f = ψ (f - fs) - Polyannulus.eval r x hx (f - fs) by simp [fs, map_sub, map_sum, hmon], zero_add, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hψ_bd _).trans hfs_lt.le) ((norm_neg _).trans_le ((Polyannulus.norm_eval_le r x hx _).trans hfs_lt.le)))
lemma eval_restrict_mapRingHom {K₁ E₁ F : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁]
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] [NormedAlgebra E₁ F] [IsScalarTower K₁ E₁ F] {g : ℕ} {r₁ r₂ : PolyannulusRadii g} (hle : r₁ ≤ r₂) (x : Fin g → Fˣ)
    (hx₁ : ∀ i, r₁.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r₁.R i) (hx₂ : ∀ i, r₂.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r₂.R i) (f : Polyannulus K₁ g r₂) :
    Polyannulus.eval r₁ x hx₁ (Polyannulus.restrict hle (Polyannulus.mapRingHom (algebraMap K₁ E₁) (fun _ ↦ by rw [norm_algebraMap']) r₂ f)) = Polyannulus.eval r₂ x hx₂ f := by
  rw [Polyannulus.eval_restrict, Polyannulus.eval_apply, Polyannulus.eval_apply]; exact tsum_congr fun m ↦ by rw [Polyannulus.mapRingHom_coeff, ← IsScalarTower.algebraMap_apply K₁ E₁ F]
def thickRestrictHom {K₁ : Type} (E₁ : Type) [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁]
    {g : ℕ} {r r_thick : PolyannulusRadii g} (hle : r ≤ r_thick) (A : Over (Spec (CommRingCat.of K₁))) (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) :
    Over.mk (Spec.algebraMap E₁ (Polyannulus E₁ g r)) ⟶ (Over.pullback (Spec.algebraMap K₁ E₁)).obj A :=
  let m : Polyannulus K₁ g r_thick →+* Polyannulus E₁ g r := (Polyannulus.restrict hle).toRingHom.comp (Polyannulus.mapRingHom (algebraMap K₁ E₁) (fun _ ↦ by rw [norm_algebraMap']) r_thick)
  Over.homMk (Limits.pullback.lift (Spec.map (CommRingCat.ofHom m) ≫ u_thick.left) (Spec.algebraMap E₁ _) (by
    rw [Category.assoc, u_thick.w]; dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact RingHom.ext fun c ↦ by change Polyannulus.restrict hle (Polyannulus.mapRingHom (algebraMap K₁ E₁) _ r_thick (Polyannulus.monomial r_thick 0 c)) = _; rw [Polyannulus.mapRingHom_monomial]; rfl))
    (Limits.pullback.lift_snd _ _ _)
lemma thickRestrictHom_eval {K₁ E₁ F : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁]
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] [NormedAlgebra E₁ F] [IsScalarTower K₁ E₁ F] {g : ℕ} {r r_thick : PolyannulusRadii g} (hle : r ≤ r_thick)
    (A : Over (Spec (CommRingCat.of K₁))) (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) (x : Fin g → Fˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r.R i) :
    Spec.map (CommRingCat.ofHom (Polyannulus.eval r x hx).toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ E₁) =
      Spec.map (CommRingCat.ofHom (Polyannulus.eval r_thick x (fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩)).toRingHom) ≫ u_thick.left := by
  simp only [thickRestrictHom, Over.homMk_left, Limits.pullback.lift_fst, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (· ≫ u_thick.left) (congrArg Spec.map (congrArg CommRingCat.ofHom (RingHom.ext fun f ↦ eval_restrict_mapRingHom hle x hx _ f)))
lemma exists_fine_uniformizer_ext (V E K₁ : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
    [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedAlgebra (DVRFrac V E) K₁] [Module.Finite (DVRFrac V E) K₁] (ϖ : K₁) (hϖ0 : 0 < ‖ϖ‖) {m_rat : ℕ} (hm_rat : 0 < m_rat) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : Algebra K₁ E₁) (_ : Module.Finite K₁ E₁), let : NormedField E₁ := spectralNorm.normedField K₁ E₁
      ∃ (π_box π_E₁ : E₁ˣ), ‖(π_box : E₁)‖ = ‖ϖ‖ ^ (1 / (m_rat : ℝ)) ∧ (1 + δ)⁻¹ ≤ ‖(π_E₁ : E₁)‖ ∧ ‖(π_E₁ : E₁)‖ < 1 ∧ (∀ x : E₁ˣ, ∃ k : ℤ, ‖(x : E₁)‖ = ‖(π_E₁ : E₁)‖ ^ k) := by
  obtain ⟨E₀, instF₀, instA₀, instM₀, π_box0, _, hnorm0⟩ := exists_uniformizer_ext_of_pow K₁ ϖ hϖ0 hm_rat
  let : NontriviallyNormedField E₀ := { __ := spectralNorm.normedField K₁ E₀, non_trivial := let ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K₁)
    ⟨algebraMap K₁ E₀ a, by let : NormedAlgebra K₁ E₀ := spectralNorm.normedAlgebra K₁ E₀; rwa [norm_algebraMap']⟩ }
  let : IsUltrametricDist E₀ := isUltrametricDist_spectralNorm K₁ E₀; let : CompleteSpace E₀ := completeSpace_spectralNorm K₁ E₀; let : NormedAlgebra K₁ E₀ := spectralNorm.normedAlgebra K₁ E₀
  let : Algebra (DVRFrac V E) E₀ := (RingHom.comp (algebraMap K₁ E₀) (algebraMap (DVRFrac V E) K₁)).toAlgebra; have : IsScalarTower (DVRFrac V E) K₁ E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (DVRFrac V E) E₀ := Module.Finite.trans K₁ E₀; have : Algebra.IsAlgebraic (DVRFrac V E) E₀ := Algebra.IsAlgebraic.of_finite _ _; have : Algebra.IsAlgebraic K₁ E₀ := Algebra.IsAlgebraic.of_finite K₁ E₀
  obtain ⟨π₀, hπ₀_pos_dvr, hπ₀_lt_dvr, _, _⟩ := exists_uniformizer_of_finite_ext (V := V) (E := E) (F := E₀)
  have hπ₀_eq := norm_spectralNorm_tower (K₀ := DVRFrac V E) (K₁ := K₁) (π₀ : E₀); have hπ₀_pos : 0 < ‖(π₀ : E₀)‖ := hπ₀_eq ▸ hπ₀_pos_dvr; have hπ₀_lt : ‖(π₀ : E₀)‖ < 1 := hπ₀_eq ▸ hπ₀_lt_dvr
  have hlim : Tendsto (fun m : ℕ ↦ ‖(π₀ : E₀)‖ ^ ((1 : ℝ) / m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hπ₀_pos.ne')).tendsto.comp (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨k_ram, hk_pos, hk_lo⟩ := ((eventually_ge_atTop 1).and (hlim.eventually (lt_mem_nhds (inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + δ))))).exists
  obtain ⟨E₁, instF₁, instA₁, instM₁, π_r, _, hnorm_r⟩ := exists_uniformizer_ext_of_pow E₀ (π₀ : E₀) hπ₀_pos hk_pos
  let : Algebra K₁ E₁ := (RingHom.comp (algebraMap E₀ E₁) (algebraMap K₁ E₀)).toAlgebra; have : IsScalarTower K₁ E₀ E₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite K₁ E₁ := Module.Finite.trans E₀ E₁; have : Algebra.IsAlgebraic K₁ E₁ := Algebra.IsAlgebraic.of_finite K₁ E₁; have : Algebra.IsAlgebraic E₀ E₁ := Algebra.IsAlgebraic.of_finite E₀ E₁
  let : Algebra (DVRFrac V E) E₁ := (RingHom.comp (algebraMap K₁ E₁) (algebraMap (DVRFrac V E) K₁)).toAlgebra; have : IsScalarTower (DVRFrac V E) K₁ E₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (DVRFrac V E) E₁ := Module.Finite.trans K₁ E₁; have : Algebra.IsAlgebraic (DVRFrac V E) E₁ := Algebra.IsAlgebraic.of_finite _ _
  let nfK₁E₁ : NormedField E₁ := spectralNorm.normedField K₁ E₁; let nfE₀E₁ : NormedField E₁ := spectralNorm.normedField E₀ E₁; let : NormedAlgebra E₀ E₁ := spectralNorm.normedAlgebra E₀ E₁
  have hE₀E₁ : ∀ z : E₁, nfK₁E₁.toNorm.norm z = nfE₀E₁.toNorm.norm z := norm_spectralNorm_tower (K₀ := K₁) (K₁ := E₀)
  obtain ⟨π_E₁, _, hπE₁_lt_dvr, hπE₁_val_dvr, hπE₁_max_dvr⟩ := exists_uniformizer_of_finite_ext (V := V) (E := E) (F := E₁)
  have hdvr_eq : ∀ z : E₁, @norm E₁ (spectralNorm.normedField (DVRFrac V E) E₁).toNorm z = nfK₁E₁.toNorm.norm z := norm_spectralNorm_tower (K₀ := DVRFrac V E) (K₁ := K₁)
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, Units.map (algebraMap E₀ E₁).toMonoidHom π_box0, π_E₁, ?_, ?_, (hdvr_eq _).symm ▸ hπE₁_lt_dvr, ?_⟩
  · change nfK₁E₁.toNorm.norm (algebraMap E₀ E₁ (π_box0 : E₀)) = _; rw [hE₀E₁, norm_algebraMap', hnorm0]
  · have hπr_lt : nfK₁E₁.toNorm.norm (π_r : E₁) < 1 := by rw [hE₀E₁, hnorm_r]; exact Real.rpow_lt_one hπ₀_pos.le hπ₀_lt (by positivity)
    exact hk_lo.le.trans ((hnorm_r ▸ (hE₀E₁ (π_r : E₁)).symm).le.trans ((hdvr_eq _) ▸ (hdvr_eq _) ▸ hπE₁_max_dvr π_r ((hdvr_eq _).symm ▸ hπr_lt)))
  · intro x; obtain ⟨k, hk⟩ := hπE₁_val_dvr x; exact ⟨k, by rw [← hdvr_eq (x : E₁), ← hdvr_eq (π_E₁ : E₁), hk]⟩

end Lib.AlgebraicGeometry.Degeneration
