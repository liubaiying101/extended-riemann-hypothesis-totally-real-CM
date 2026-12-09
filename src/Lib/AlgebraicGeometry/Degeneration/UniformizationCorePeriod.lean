module

public import Lib.AlgebraicGeometry.Degeneration.UniformizationCorePeriodBase
public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Lib.AlgebraicGeometry.Degeneration.PeriodLattice
import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
import Lib.AlgebraicGeometry.Degeneration.ProjectiveMorphGlue
import Lib.AlgebraicGeometry.Degeneration.TorusExtension
import Lib.AlgebraicGeometry.Degeneration.TorusOpenSubgroup
import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Affinoid.SupSeminorm

/-! # Galois Period Lattice Extraction from Thickened Polyannulus Homomorphisms -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

lemma norm_spectralNormedField {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) :
    @norm L (spectralNorm.normedField K L).toNorm x = spectralNorm K L x := rfl
lemma norm_spectralNorm_self {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (z : K) : @norm K (spectralNorm.normedField K K).toNorm z = ‖z‖ :=
  (norm_spectralNormedField z).trans (spectralNorm_extends (K := K) (L := K) z)
lemma norm_algebraMap_spectralNorm {K₁ E₁ F : Type*} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedField E₁] [NormedAlgebra K₁ E₁] [Algebra.IsAlgebraic K₁ E₁]
    [Field F] [Algebra K₁ F] [Algebra E₁ F] [IsScalarTower K₁ E₁ F] [Algebra.IsAlgebraic K₁ F] (z : E₁) : @norm F (spectralNorm.normedField K₁ F).toNorm (algebraMap E₁ F z) = ‖z‖ :=
  (norm_spectralNormedField _).trans ((spectralNorm.eq_of_tower (K := K₁) (L := F) z).symm.trans (TauCeti.norm_eq_spectralNorm K₁ (Algebra.IsAlgebraic.isAlgebraic z)).symm)
lemma norm_algHom_spectralNorm {K₁ F F' : Type*} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [Field F] [Algebra K₁ F] [Algebra.IsAlgebraic K₁ F]
    [Field F'] [Algebra K₁ F'] [Algebra.IsAlgebraic K₁ F'] (e : F →ₐ[K₁] F') (a : F) : @norm F' (spectralNorm.normedField K₁ F').toNorm (e a) = @norm F (spectralNorm.normedField K₁ F).toNorm a :=
  (norm_spectralNormedField _).trans ((e.spectralNorm_map a).trans (norm_spectralNormedField _).symm)

/-- Uniformizer of a finite extension `F / K₁ / DVRFrac V E`, stated for the `K₁`-spectral norm on `F`. -/
lemma exists_uniformizer_of_finite_tower (V E : Type) {K₁ F : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
    [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedAlgebra (DVRFrac V E) K₁] [Field F] [Algebra K₁ F] [Algebra.IsAlgebraic K₁ F] [Algebra (DVRFrac V E) F]
    [IsScalarTower (DVRFrac V E) K₁ F] [Module.Finite (DVRFrac V E) F] :
    ∃ π : Fˣ, @norm F (spectralNorm.normedField K₁ F).toNorm (π : F) < 1 ∧ (∀ x : Fˣ, ∃ k : ℤ, @norm F (spectralNorm.normedField K₁ F).toNorm (x : F) = @norm F (spectralNorm.normedField K₁ F).toNorm (π : F) ^ k) ∧
      (∀ y : Fˣ, @norm F (spectralNorm.normedField K₁ F).toNorm (y : F) < 1 → @norm F (spectralNorm.normedField K₁ F).toNorm (y : F) ≤ @norm F (spectralNorm.normedField K₁ F).toNorm (π : F)) := by
  have : Algebra.IsAlgebraic (DVRFrac V E) F := Algebra.IsAlgebraic.of_finite _ _
  have heq : ∀ z : F, @norm F (spectralNorm.normedField (DVRFrac V E) F).toNorm z = @norm F (spectralNorm.normedField K₁ F).toNorm z := norm_spectralNorm_tower (K₀ := DVRFrac V E) (K₁ := K₁)
  obtain ⟨π, _, h1, h2, h3⟩ := exists_uniformizer_of_finite_ext (V := V) (E := E) (F := F)
  refine ⟨π, (heq _).symm.trans_lt h1, fun x ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h2 x; exact ⟨k, ((heq _).symm.trans hk).trans (congrArg (· ^ k) (heq _))⟩
  · exact ((heq _).symm.trans_le (h3 y ((heq _).trans_lt hy))).trans_eq (heq _)

lemma pullbackPts_ext {K₁ F : Type} [Field K₁] [Field F] [Algebra K₁ F] (A : Over (Spec (CommRingCat.of K₁)))
    (p q : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Over.pullback (Spec.algebraMap K₁ F)).obj A)
    (h : p.left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ F) = q.left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ F)) : p = q :=
  Over.OverMorphism.ext (Limits.pullback.hom_ext h ((Over.w p).trans (Over.w q).symm))
lemma one_left_fst {K₁ F : Type} [Field K₁] [Field F] [Algebra K₁ F] (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] :
    (1 : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Over.pullback (Spec.algebraMap K₁ F)).obj A).left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ F) = Spec.algebraMap K₁ F ≫ (η[A]).left :=
  (TauCeti.GroupScheme.pullback_mapGrp_one_left_fst (Spec.algebraMap K₁ F) (Grp.mk A) (Over.mk (𝟙 (Spec (CommRingCat.of F))))).trans (Category.id_comp _)
lemma one_left_eq_eta {F : Type} [Field F] (B : Over (Spec (CommRingCat.of F))) [GrpObj B] : (1 : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ B).left = (η[B]).left :=
  Category.id_comp _

lemma thickEvalPt_eq_one_iff {K₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] {g : ℕ} {r_thick : PolyannulusRadii g}
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] (x : Fin g → Fˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r_thick.R i) :
    thickEvalPt A u_thick F x hx = 1 ↔ Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F) r_thick x hx).toRingHom) ≫ u_thick.left = Spec.algebraMap K₁ F ≫ (η[A]).left :=
  ⟨fun h ↦ (thickEvalPt_fst A u_thick F x hx).symm.trans ((congrArg (fun p : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (Over.pullback (Spec.algebraMap K₁ F)).obj A ↦
      p.left ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ F)) h).trans (one_left_fst A)),
   fun h ↦ pullbackPts_ext A _ _ ((thickEvalPt_fst A u_thick F x hx).trans (h.trans (one_left_fst A).symm))⟩

lemma thickRestrictHom_fiber_iff {K₁ E₁ F : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁]
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] [NormedAlgebra E₁ F] [IsScalarTower K₁ E₁ F] {g : ℕ} {r r_thick : PolyannulusRadii g} (hle : r ≤ r_thick)
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) (x : Fin g → Fˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r.R i) :
    Spec.map (CommRingCat.ofHom (Polyannulus.eval r x hx).toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left =
        Spec.map (CommRingCat.ofHom (algebraMap E₁ F)) ≫ (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left ↔
      thickEvalPt A u_thick F x (fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩) = 1 := by
  have hη : (Spec.map (CommRingCat.ofHom (algebraMap E₁ F)) ≫ (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left) ≫ Limits.pullback.fst A.hom (Spec.algebraMap K₁ E₁) =
      Spec.algebraMap K₁ F ≫ (η[A]).left := by
    rw [Category.assoc, ← one_left_eq_eta, one_left_fst A, ← Category.assoc]; congr 1
    dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun c ↦ (IsScalarTower.algebraMap_apply K₁ E₁ F c).symm
  have hev := thickRestrictHom_eval (E₁ := E₁) hle A u_thick x hx
  rw [thickEvalPt_eq_one_iff, ← hη, ← hev, ← Category.assoc]
  refine ⟨fun h ↦ by rw [h], fun h ↦ Limits.pullback.hom_ext h ?_⟩
  have hw : (thickRestrictHom E₁ hle A u_thick).left ≫ Limits.pullback.snd A.hom (Spec.algebraMap K₁ E₁) = Spec.algebraMap E₁ (Polyannulus E₁ g r) := (thickRestrictHom E₁ hle A u_thick).w
  have hw1 : (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left ≫ Limits.pullback.snd A.hom (Spec.algebraMap K₁ E₁) = 𝟙 (Spec (CommRingCat.of E₁)) := Over.w (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A))
  rw [Category.assoc, Category.assoc, hw, hw1, Category.comp_id]; dsimp only [Spec.algebraMap]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext (Polyannulus.eval r x hx).commutes

lemma thickEvalPt_congr {K₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] {g : ℕ} {r_thick : PolyannulusRadii g}
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] {x y : Fin g → Fˣ} (h : x = y) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r_thick.R i)
    (hy : ∀ i, r_thick.ρ i ≤ ‖(y i : F)‖ ∧ ‖(y i : F)‖ ≤ r_thick.R i) : thickEvalPt A u_thick F x hx = thickEvalPt A u_thick F y hy := by subst h; rfl

/-- Multiplicativity on the `δ`-polyannulus and triviality of the kernel on the unit torus of `thickEvalPt` over a normed extension `F / K₁`. -/
structure ThickHomOn {K₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] {g : ℕ} {r_thick : PolyannulusRadii g} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A]
    (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) (δ : ℝ) (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] : Prop where
  le : ∀ i, r_thick.ρ i ≤ 1 - δ ∧ 1 + δ ≤ r_thick.R i
  mul : ∀ (x y : Fin g → Fˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r_thick.R i) (hy : ∀ i, r_thick.ρ i ≤ ‖(y i : F)‖ ∧ ‖(y i : F)‖ ≤ r_thick.R i)
    (hxy : ∀ i, r_thick.ρ i ≤ ‖((x * y) i : F)‖ ∧ ‖((x * y) i : F)‖ ≤ r_thick.R i), x ∈ torusPolyannulus F g δ → y ∈ torusPolyannulus F g δ → x * y ∈ torusPolyannulus F g δ →
    thickEvalPt A u_thick F (x * y) hxy = thickEvalPt A u_thick F x hx * thickEvalPt A u_thick F y hy
  ker_unit : ∀ (x : Fin g → Fˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r_thick.R i), x ∈ unitTorusSubgroup F g → thickEvalPt A u_thick F x hx = 1 → x = 1

lemma polyannulusHom_norm_le {E₁ F : Type} [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] {g : ℕ} {r : PolyannulusRadii g}
    (hr_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r)) [NormedField F] [NormedAlgebra E₁ F] [Module.Finite E₁ F] (ψ : Polyannulus E₁ g r →ₐ[E₁] F) (f : Polyannulus E₁ g r) : ‖ψ f‖ ≤ ‖f‖ := by
  let m := RingHom.ker ψ.toRingHom
  have hm : m.IsMaximal := by
    have : IsDomain (Polyannulus E₁ g r ⧸ m) := (Ideal.Quotient.isDomain_iff_prime m).mpr (RingHom.ker_isPrime _)
    let q : Polyannulus E₁ g r ⧸ m →ₐ[E₁] F := { toRingHom := RingHom.kerLift ψ.toRingHom, commutes' c := by rw [RingHom.toFun_eq_coe, ← Ideal.Quotient.mk_algebraMap, RingHom.kerLift_mk]; exact ψ.commutes c }
    have : Module.Finite E₁ (Polyannulus E₁ g r ⧸ m) := Module.Finite.of_injective q.toLinearMap (RingHom.kerLift_injective _)
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mpr (IsField.of_isDomain_of_finite E₁ _)
  rw [TauCeti.norm_eq_spectralNorm E₁ (Algebra.IsAlgebraic.isAlgebraic _), ← TauCeti.pointNorm_eq_spectralNorm (x := ⟨m, hm⟩) le_rfl f]; exact hr_aff.pointNorm_le_norm ⟨m, hm⟩ f

open Classical in
lemma polyannulusHom_eq_eval {E₁ F : Type} [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] {g : ℕ} {r : PolyannulusRadii g}
    (hr_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r)) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra E₁ F] [Module.Finite E₁ F] (ψ : Polyannulus E₁ g r →ₐ[E₁] F) (x : Fin g → Fˣ)
    (hx : ∀ i, r.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r.R i) (hx_eq : ∀ i, (x i : F) = ψ (Polyannulus.monomial r (Pi.single i 1) 1)) : ψ = Polyannulus.eval r x hx := by
  have hψ_bd := polyannulusHom_norm_le hr_aff ψ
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

lemma thick_fiber_pt {K₁ E₁ F : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁]
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] [NormedAlgebra E₁ F] [IsScalarTower K₁ E₁ F] [Module.Finite E₁ F] {g : ℕ} {r r_thick : PolyannulusRadii g} (hle : r ≤ r_thick)
    (hr_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r)) (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    (p : Polyannulus E₁ g r →ₐ[E₁] F) (hp : Spec.map (CommRingCat.ofHom p.toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left =
      Spec.map (CommRingCat.ofHom (algebraMap E₁ F)) ≫ (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left) :
    ∃ (x : Fin g → Fˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r.R i), (∀ i, (x i : F) = p (Polyannulus.monomial r (Pi.single i 1) 1)) ∧ p = Polyannulus.eval r x hx ∧
      thickEvalPt A u_thick F x (fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩) = 1 := by
  let x : Fin g → Fˣ := fun i ↦ Units.mk0 (p (Polyannulus.monomial r (Pi.single i 1) 1)) (((Polyannulus.isUnit_monomial r (Pi.single i 1) one_ne_zero).map p.toRingHom).ne_zero)
  have hx (i : Fin g) : r.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r.R i := by
    have hw1 : polyannulusWeight r.ρ r.R (Pi.single i 1) = r.R i := by simp only [polyannulusWeight]; rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
    have hw_neg : polyannulusWeight r.ρ r.R (Pi.single i (-1)) = (r.ρ i)⁻¹ := by simp only [polyannulusWeight]; rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
    have hinv1 : p (Polyannulus.monomial r (Pi.single i 1) 1) * p (Polyannulus.monomial r (Pi.single i (-1)) 1) = 1 := by rw [← map_mul, Polyannulus.monomial_mul, mul_one, ← Pi.single_add, add_neg_cancel, Pi.single_zero, Polyannulus.monomial_zero_one, map_one]
    have hle1 : ‖p (Polyannulus.monomial r (Pi.single i 1) 1)‖ ≤ r.R i := (polyannulusHom_norm_le hr_aff p _).trans (by rw [Polyannulus.norm_monomial, norm_one, one_mul, hw1])
    have hle2 : ‖(p (Polyannulus.monomial r (Pi.single i 1) 1))⁻¹‖ ≤ (r.ρ i)⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right hinv1]; exact (polyannulusHom_norm_le hr_aff p _).trans (by rw [Polyannulus.norm_monomial, norm_one, one_mul, hw_neg])
    rw [norm_inv] at hle2; exact ⟨(inv_le_inv₀ (norm_pos_iff.mpr (x i).ne_zero) (r.pos i)).mp hle2, hle1⟩
  have hpeq : p = Polyannulus.eval r x hx := polyannulusHom_eq_eval hr_aff p x hx (fun _ ↦ rfl)
  exact ⟨x, hx, fun _ ↦ rfl, hpeq, (thickRestrictHom_fiber_iff hle A u_thick x hx).mp
    ((congrArg (fun q : Polyannulus E₁ g r →ₐ[E₁] F ↦ Spec.map (CommRingCat.ofHom q.toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left) hpeq).symm.trans hp)⟩

lemma thick_fiber_inj {K₁ E₁ F : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁]
    [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NormedAlgebra K₁ F] [NormedAlgebra E₁ F] [IsScalarTower K₁ E₁ F] [Module.Finite E₁ F] {g : ℕ} {r r_thick : PolyannulusRadii g} (hle : r ≤ r_thick)
    (hr_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r)) (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hrδ : ∀ i, 1 - δ ≤ r.ρ i ∧ r.R i ≤ 1 + δ) (hT : ThickHomOn A u_thick δ F) (p₁ p₂ : Polyannulus E₁ g r →ₐ[E₁] F)
    (hp₁ : Spec.map (CommRingCat.ofHom p₁.toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left = Spec.map (CommRingCat.ofHom (algebraMap E₁ F)) ≫ (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left)
    (hp₂ : Spec.map (CommRingCat.ofHom p₂.toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left = Spec.map (CommRingCat.ofHom (algebraMap E₁ F)) ≫ (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left)
    (hnorm : ∀ i : Fin g, ‖p₁ (Polyannulus.monomial r (Pi.single i 1) 1)‖ = ‖p₂ (Polyannulus.monomial r (Pi.single i 1) 1)‖) : p₁ = p₂ := by
  obtain ⟨x₁, hx₁, hx₁_eq, hp₁_eq, hpt₁⟩ := thick_fiber_pt hle hr_aff A u_thick p₁ hp₁
  obtain ⟨x₂, hx₂, hx₂_eq, hp₂_eq, hpt₂⟩ := thick_fiber_pt hle hr_aff A u_thick p₂ hp₂
  have hmem (x : Fin g → Fˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i : F)‖ ∧ ‖(x i : F)‖ ≤ r.R i) : x ∈ torusPolyannulus F g δ := fun i ↦ ⟨(hrδ i).1.trans (hx i).1, (hx i).2.trans (hrδ i).2⟩
  have hqu : x₁ * x₂⁻¹ ∈ unitTorusSubgroup F g := fun i ↦ by
    change ‖((x₁ i * (x₂ i)⁻¹ : Fˣ) : F)‖ = 1
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, hx₁_eq i, hx₂_eq i, hnorm i]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (by rw [← hx₂_eq i]; exact (x₂ i).ne_zero))
  have hqb : ∀ i, r_thick.ρ i ≤ ‖((x₁ * x₂⁻¹) i : F)‖ ∧ ‖((x₁ * x₂⁻¹) i : F)‖ ≤ r_thick.R i := fun i ↦
    ⟨((hT.le i).1.trans (sub_le_self 1 hδ0)).trans_eq (hqu i).symm, (hqu i).trans_le ((le_add_of_nonneg_right hδ0).trans (hT.le i).2)⟩
  have hx₁b : ∀ i, r_thick.ρ i ≤ ‖(x₁ i : F)‖ ∧ ‖(x₁ i : F)‖ ≤ r_thick.R i := fun i ↦ ⟨(hle i).1.trans (hx₁ i).1, (hx₁ i).2.trans (hle i).2⟩
  have hx₂b : ∀ i, r_thick.ρ i ≤ ‖(x₂ i : F)‖ ∧ ‖(x₂ i : F)‖ ≤ r_thick.R i := fun i ↦ ⟨(hle i).1.trans (hx₂ i).1, (hx₂ i).2.trans (hle i).2⟩
  have hprod : x₁ * x₂⁻¹ * x₂ = x₁ := inv_mul_cancel_right x₁ x₂
  have hpb : ∀ i, r_thick.ρ i ≤ ‖((x₁ * x₂⁻¹ * x₂) i : F)‖ ∧ ‖((x₁ * x₂⁻¹ * x₂) i : F)‖ ≤ r_thick.R i := fun i ↦ by rw [hprod]; exact hx₁b i
  have hm := hT.mul (x₁ * x₂⁻¹) x₂ hqb hx₂b hpb (fun i ↦ ⟨(sub_le_self 1 hδ0).trans_eq (hqu i).symm, (hqu i).trans_le (le_add_of_nonneg_right hδ0)⟩) (hmem x₂ hx₂) (by rw [hprod]; exact hmem x₁ hx₁)
  have hq1 : thickEvalPt A u_thick F (x₁ * x₂⁻¹) hqb = 1 :=
    (mul_one _).symm.trans ((congrArg (thickEvalPt A u_thick F (x₁ * x₂⁻¹) hqb * ·) hpt₂).symm.trans (hm.symm.trans ((thickEvalPt_congr A u_thick F hprod hpb hx₁b).trans hpt₁)))
  have hx_eq : x₁ = x₂ := mul_inv_eq_one.mp (hT.ker_unit _ hqb hqu hq1)
  subst hx_eq; exact hp₁_eq.trans hp₂_eq.symm


lemma thickRestrictHom_eval_left {K₁ E₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁]
    {g : ℕ} {r r_thick : PolyannulusRadii g} (hle : r ≤ r_thick) (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    (x : Fin g → E₁ˣ) (hx : ∀ i, r.ρ i ≤ ‖(x i : E₁)‖ ∧ ‖(x i : E₁)‖ ≤ r.R i) :
    Spec.map (CommRingCat.ofHom (Polyannulus.eval r x hx).toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left =
      (thickEvalPt A u_thick E₁ x (fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩)).left := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, thickRestrictHom_eval (E₁ := E₁) hle A u_thick x hx]; exact (thickEvalPt_fst A u_thick E₁ x _).symm
  · have hw : (thickRestrictHom E₁ hle A u_thick).left ≫ Limits.pullback.snd A.hom (Spec.algebraMap K₁ E₁) = Spec.algebraMap E₁ (Polyannulus E₁ g r) := (thickRestrictHom E₁ hle A u_thick).w
    have hw1 : (thickEvalPt A u_thick E₁ x (fun i ↦ ⟨(hle i).1.trans (hx i).1, (hx i).2.trans (hle i).2⟩)).left ≫ Limits.pullback.snd A.hom (Spec.algebraMap K₁ E₁) = 𝟙 (Spec (CommRingCat.of E₁)) := Over.w _
    rw [Category.assoc, hw, hw1]; dsimp only [Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show (Polyannulus.eval r x hx).toRingHom.comp (algebraMap E₁ _) = RingHom.id E₁ from RingHom.ext (Polyannulus.eval r x hx).commutes, CommRingCat.ofHom_id, Spec.map_id]

/-- `ThickHomOn` for the `K₁`-spectral normed structure on a finite extension `F / K₁`. -/
def ThickHomOnSpectral {K₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] {g : ℕ} {r_thick : PolyannulusRadii g} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A]
    (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) (δ : ℝ) (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F] : Prop :=
  @ThickHomOn K₁ _ _ _ g r_thick A _ u_thick δ F (spectralNorm.normedField K₁ F) (isUltrametricDist_spectralNorm K₁ F) (completeSpace_spectralNorm K₁ F) (spectralNorm.normedAlgebra K₁ F)

-- ===================== MAIN FILE PART =====================

private lemma fiber_inj_of_thickHomOn {K₁ E₁ : Type} [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁]
    [NormedAlgebra K₁ E₁] [Module.Finite K₁ E₁] {g : ℕ} {r r_thick : PolyannulusRadii g} (hle : r ≤ r_thick) (hr_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r))
    (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hrδ : ∀ i, 1 - δ ≤ r.ρ i ∧ r.R i ≤ 1 + δ)
    (hT : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], ThickHomOnSpectral A u_thick δ F) (F : Type) [Field F] [Algebra E₁ F] [Module.Finite E₁ F] (p₁ p₂ : Polyannulus E₁ g r →ₐ[E₁] F)
    (hp₁ : Spec.map (CommRingCat.ofHom p₁.toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left = Spec.map (CommRingCat.ofHom (algebraMap E₁ F)) ≫ (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left)
    (hp₂ : Spec.map (CommRingCat.ofHom p₂.toRingHom) ≫ (thickRestrictHom E₁ hle A u_thick).left = Spec.map (CommRingCat.ofHom (algebraMap E₁ F)) ≫ (MonObj.one (X := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A)).left)
    (hnorm : ∀ i : Fin g, @norm F (spectralNorm.normedField E₁ F).toNorm (p₁ (Polyannulus.monomial r (Pi.single i 1) 1)) = @norm F (spectralNorm.normedField E₁ F).toNorm (p₂ (Polyannulus.monomial r (Pi.single i 1) 1))) :
    p₁ = p₂ := by
  let : Algebra K₁ F := ((algebraMap E₁ F).comp (algebraMap K₁ E₁)).toAlgebra
  have : IsScalarTower K₁ E₁ F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite K₁ F := Module.Finite.trans E₁ F
  have : Algebra.IsAlgebraic K₁ F := Algebra.IsAlgebraic.of_finite K₁ F
  have : Algebra.IsAlgebraic E₁ F := Algebra.IsAlgebraic.of_finite E₁ F
  have htow : ∀ z : F, @norm F (spectralNorm.normedField K₁ F).toNorm z = @norm F (spectralNorm.normedField E₁ F).toNorm z := norm_spectralNorm_tower (K₀ := K₁) (K₁ := E₁)
  let : NormedField F := spectralNorm.normedField K₁ F
  have : IsUltrametricDist F := isUltrametricDist_spectralNorm K₁ F
  have : CompleteSpace F := completeSpace_spectralNorm K₁ F
  let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
  let : NormedAlgebra E₁ F := { norm_smul_le := fun c y ↦ by rw [Algebra.smul_def, norm_mul]; exact (congrArg (· * ‖y‖) (norm_algebraMap_spectralNorm (K₁ := K₁) c)).le }
  exact thick_fiber_inj hle hr_aff A u_thick hδ0 hrδ (hT F) p₁ p₂ hp₁ hp₂ (fun i ↦ ((htow _).trans (hnorm i)).trans (htow _).symm)

private lemma discreteness_of_thick_hom {V E K₁ E₁ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
    [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁] [Module.Finite K₁ E₁]
    [NormedAlgebra (DVRFrac V E) E₁] [Module.Finite (DVRFrac V E) E₁] {g : ℕ} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] [IsSeparated A.hom] {r_thick : PolyannulusRadii g}
    (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], ThickHomOnSpectral A u_thick δ F)
    (hTE : ThickHomOn A u_thick δ E₁) (π : E₁ˣ) (hπ_lo : (1 + δ)⁻¹ ≤ ‖(π : E₁)‖) (hπ_hi : ‖(π : E₁)‖ < 1)
    (u_E₁ : (Fin g → E₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of E₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ E₁)).obj A))
    (hu_E₁ : ∀ (x : Fin g → E₁ˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : E₁)‖ ∧ ‖(x i : E₁)‖ ≤ r_thick.R i), x ∈ torusPolyannulus E₁ g δ → u_E₁ x = thickEvalPt A u_thick E₁ x hx) :
    ∃ δ' ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ u_E₁.ker, y ∈ torusPolyannulus E₁ g δ' → y = 1 := by
  let q₁ := ‖(π : E₁)‖; have hq₁0 : 0 < q₁ := norm_pos_iff.mpr π.ne_zero
  let r_d : PolyannulusRadii g := ⟨fun _ ↦ q₁, fun _ ↦ q₁⁻¹, fun _ ↦ hq₁0, fun _ ↦ hπ_hi.le.trans ((one_le_inv₀ hq₁0).mpr hπ_hi.le)⟩
  have h1_le_inv : 1 - δ ≤ (1 + δ)⁻¹ := one_div (1 + δ) ▸ (le_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hq_inv : q₁⁻¹ ≤ 1 + δ := (inv_le_comm₀ (by linarith) hq₁0).mp hπ_lo
  have hr_d_le : r_d ≤ r_thick := fun i ↦ ⟨((hTE.le i).1.trans h1_le_inv).trans hπ_lo, hq_inv.trans (hTE.le i).2⟩
  have hr_d_aff : TauCeti.IsAffinoidAlgebra E₁ (Polyannulus E₁ g r_d) := isAffinoidAlgebra_polyannulus (isValueGroupRadii_pow r_d π.ne_zero 1 (fun _ ↦ by simp [r_d, q₁]) (fun _ ↦ by simp [r_d, q₁]))
  have : IsSeparated ((Over.pullback (Spec.algebraMap K₁ E₁)).obj A).hom := show IsSeparated (Limits.pullback.snd A.hom (Spec.algebraMap K₁ E₁)) from inferInstance
  obtain ⟨δ₀, ⟨hδ₀0, hδ₀1⟩, hδ₀_triv⟩ := exists_delta_ker_trivial_of_spec_hom (V := V) (E := E) (K₁ := E₁) r_d (fun _ ↦ ⟨hπ_hi.le, (one_le_inv₀ hq₁0).mpr hπ_hi.le⟩) hr_d_aff
    ((Over.pullback (Spec.algebraMap K₁ E₁)).obj A) (thickRestrictHom E₁ hr_d_le A u_thick).left (Over.w (thickRestrictHom E₁ hr_d_le A u_thick))
    (by intro F _ _ _ _ p₁ p₂ hp₁ hp₂ hn; exact fiber_inj_of_thickHomOn hr_d_le hr_d_aff A u_thick hδ0.le (fun _ ↦ ⟨h1_le_inv.trans hπ_lo, hq_inv⟩) hT F p₁ p₂ hp₁ hp₂ hn)
  let δ' : ℝ := min (min δ (1 - δ₀)) (min (1 - q₁) (q₁⁻¹ - 1))
  have hδ'_δ : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _); have hδ'_d0 : δ' ≤ 1 - δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'_q1 : δ' ≤ 1 - q₁ := (min_le_right _ _).trans (min_le_left _ _); have hδ'_q1i : δ' ≤ q₁⁻¹ - 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ', ⟨lt_min (lt_min hδ0 (sub_pos.mpr hδ₀1)) (lt_min (sub_pos.mpr hπ_hi) (sub_pos.mpr ((one_lt_inv₀ hq₁0).mpr hπ_hi))), hδ'_δ.trans_lt hδ1⟩, fun y hy_ker hy_tor ↦ ?_⟩
  have hy_δ : y ∈ torusPolyannulus E₁ g δ := fun i ↦ ⟨by linarith [(hy_tor i).1], by linarith [(hy_tor i).2]⟩
  have hy_rd : ∀ i, r_d.ρ i ≤ ‖(y i : E₁)‖ ∧ ‖(y i : E₁)‖ ≤ r_d.R i := fun i ↦ ⟨by change q₁ ≤ _; linarith [(hy_tor i).1], by change _ ≤ q₁⁻¹; linarith [(hy_tor i).2]⟩
  have hyb : ∀ i, r_thick.ρ i ≤ ‖(y i : E₁)‖ ∧ ‖(y i : E₁)‖ ≤ r_thick.R i := fun i ↦ ⟨(hr_d_le i).1.trans (hy_rd i).1, (hy_rd i).2.trans (hr_d_le i).2⟩
  have h_inv_d0 : 1 + δ' ≤ δ₀⁻¹ := by rw [← one_div, le_div_iff₀ hδ₀0]; nlinarith [sq_nonneg (1 - δ₀), mul_nonneg (sub_nonneg.mpr hδ'_d0) hδ₀0.le]
  have hy1 : thickEvalPt A u_thick E₁ y hyb = 1 := (hu_E₁ y hyb hy_δ).symm.trans hy_ker
  have hp_fib := (thickRestrictHom_fiber_iff (E₁ := E₁) hr_d_le A u_thick y hy_rd).mpr hy1
  have hp_eval (j : Fin g) : Polyannulus.eval r_d y hy_rd (Polyannulus.monomial r_d (Pi.single j 1) (1 : E₁)) = (y j : E₁) := by
    simp only [Polyannulus.eval_monomial, map_one, one_mul, evalChar, Units.coe_prod]; rw [Finset.prod_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hy_unit : y ∈ unitTorusSubgroup E₁ g := fun i ↦ by
    have htr := hδ₀_triv E₁ (Polyannulus.eval r_d y hy_rd) hp_fib (fun j ↦ by rw [norm_spectralNorm_self, hp_eval]; exact ⟨by linarith [(hy_tor j).1], (hy_tor j).2.trans h_inv_d0⟩) i
    rw [norm_spectralNorm_self, hp_eval] at htr; exact htr
  exact hTE.ker_unit y hyb hy_unit hy1

private lemma finiteQuotient_of_thick_hom {V E K₁ E₁ κ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Finite (IsLocalRing.ResidueField V)] [Field E] [Algebra V E] [IsFractionRing V E] [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁]
    [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [CharZero E₁] [NormedAlgebra K₁ E₁] [NormedAlgebra (DVRFrac V E) E₁] [Module.Finite (DVRFrac V E) E₁] [Fintype κ]
    {g : ℕ} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] [IsCommMonObj A] [SmoothOfRelativeDimension g A.hom] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    {r_thick : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r_thick) (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (u_E₁ : (Fin g → E₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of E₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ E₁)).obj A))
    (hu_E₁ : ∀ (x : Fin g → E₁ˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : E₁)‖ ∧ ‖(x i : E₁)‖ ≤ r_thick.R i), x ∈ torusPolyannulus E₁ g δ → u_E₁ x = thickEvalPt A u_thick E₁ x hx)
    (hu₁_inj : Function.Injective (u_E₁.comp (unitTorusSubgroup E₁ g).subtype)) : Finite ((Fin g → E₁ˣ) ⧸ (unitTorusSubgroup E₁ g ⊔ u_E₁.ker)) := by
  let A_E₁ := (Over.pullback (Spec.algebraMap K₁ E₁)).obj A; have : IsCommMonObj A_E₁ := ((Over.pullback (Spec.algebraMap K₁ E₁)).mapCommMon.obj ⟨A⟩).comm
  have : SmoothOfRelativeDimension g A_E₁.hom := show SmoothOfRelativeDimension g (Limits.pullback.snd A.hom (Spec.algebraMap K₁ E₁)) from inferInstance
  let L_E₁ := L.pull (Limits.pullback.fst A.hom (Spec.algebraMap K₁ E₁)); have hL_E₁ : L_E₁.IsProjEmbedding A_E₁.hom := hL.of_isPullback (IsPullback.of_hasPullback A.hom (Spec.algebraMap K₁ E₁))
  obtain ⟨G⟩ := exists_groupChart_at_one (g := g) A_E₁ ⊤ (by simp); let u_unit := thickRestrictHom E₁ hr_unit A u_thick
  have hu_pt (x : Fin g → E₁ˣ) (hx : x ∈ unitTorusSubgroup E₁ g) : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit g) x (fun i ↦ ⟨(hx i).ge, (hx i).le⟩)).toRingHom) ≫ u_unit.left = (u_E₁ x).left :=
    (thickRestrictHom_eval_left hr_unit A u_thick x _).trans (congrArg Over.Hom.left (hu_E₁ x _ (fun i ↦ ⟨(sub_le_self 1 hδ0).trans_eq (hx i).symm, (hx i).trans_le (le_add_of_nonneg_right hδ0)⟩)).symm)
  have hu_one : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit g) 1 (fun i ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u_unit.left = (1 : Over.mk (𝟙 (Spec (CommRingCat.of E₁))) ⟶ A_E₁).left := by
    have hpt1 := hu_pt 1 (unitTorusSubgroup E₁ g).one_mem; rw [map_one] at hpt1; exact hpt1
  obtain ⟨r_an, hr_an_pos, hr_an, ψ_u, hψ_u⟩ := exists_analytic_chart_map_of_spec_hom A_E₁ G u_unit hu_one
  let u₁ : unitTorusSubgroup E₁ g →* (Over.mk (𝟙 (Spec (CommRingCat.of E₁))) ⟶ A_E₁) := u_E₁.comp (unitTorusSubgroup E₁ g).subtype
  have hfin_A := finite_quotient_of_analytic_unitTorus_hom (V := V) (E := E) (K₁ := E₁) A_E₁ L_E₁ hL_E₁ G u₁ hu₁_inj r_an hr_an_pos hr_an ψ_u fun z hz ↦ (hu_pt (torusExpPt ⟨z, fun i ↦ (hz i).trans hr_an⟩) (torusExpPt_mem_unitTorus _)).symm.trans (hψ_u z hz)
  let qmap : (Fin g → E₁ˣ) →* ((Over.mk (𝟙 (Spec (CommRingCat.of E₁))) ⟶ A_E₁) ⧸ u₁.range) := (QuotientGroup.mk' u₁.range).comp u_E₁
  have hqmap_ker : unitTorusSubgroup E₁ g ⊔ u_E₁.ker ≤ qmap.ker := sup_le (fun w hw ↦ by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact ⟨⟨w, hw⟩, rfl⟩) (fun k hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hk, map_one])
  refine Finite.of_injective (QuotientGroup.lift (unitTorusSubgroup E₁ g ⊔ u_E₁.ker) qmap hqmap_ker) ?_
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_lift, eq_bot_iff]; rintro y ⟨x, hx, rfl⟩; rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
  obtain ⟨⟨w, hw⟩, hwx⟩ := hx; change u_E₁ w = u_E₁ x at hwx; have hwk : w⁻¹ * x ∈ u_E₁.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hwx, inv_mul_cancel]
  simpa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] using Subgroup.mul_mem _ (Subgroup.mem_sup_left hw) (Subgroup.mem_sup_right hwk)

lemma galois_descent_of_thick_hom {V E K₁ E₁ F₁ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
    [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [NormedAlgebra (DVRFrac V E) K₁] [NontriviallyNormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [NormedAlgebra K₁ E₁] [Module.Finite K₁ E₁]
    [Field F₁] [Algebra E₁ F₁] [Module.Finite E₁ F₁] [IsGalois E₁ F₁] [Algebra K₁ F₁] [IsScalarTower K₁ E₁ F₁] [Module.Finite K₁ F₁] [Algebra (DVRFrac V E) F₁] [IsScalarTower (DVRFrac V E) K₁ F₁]
    [Module.Finite (DVRFrac V E) F₁] {g : ℕ} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] [IsCommMonObj A] {r_thick : PolyannulusRadii g} (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], ThickHomOnSpectral A u_thick δ F)
    (π : E₁ˣ) (hπ_lo : (1 + δ)⁻¹ ≤ ‖(π : E₁)‖) (hπ_hi : ‖(π : E₁)‖ < 1) (hπ_val : ∀ x : E₁ˣ, ∃ k : ℤ, ‖(x : E₁)‖ = ‖(π : E₁)‖ ^ k)
    (u_E₁ : (Fin g → E₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of E₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ E₁)).obj A))
    (hu_E₁ : ∀ (x : Fin g → E₁ˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : E₁)‖ ∧ ‖(x i : E₁)‖ ≤ r_thick.R i), x ∈ torusPolyannulus E₁ g δ → u_E₁ x = thickEvalPt A u_thick E₁ x hx) :
    let : NormedField F₁ := spectralNorm.normedField K₁ F₁; let : IsUltrametricDist F₁ := isUltrametricDist_spectralNorm K₁ F₁
    let : CompleteSpace F₁ := completeSpace_spectralNorm K₁ F₁; let : NormedAlgebra K₁ F₁ := spectralNorm.normedAlgebra K₁ F₁
    ∃ u_F₁ : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A),
      (∀ (x : Fin g → F₁ˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_thick.R i), x ∈ torusPolyannulus F₁ g δ → u_F₁ x = thickEvalPt A u_thick F₁ x hx) ∧
      u_F₁.ker = u_E₁.ker.map (torusMap (algebraMap E₁ F₁) g) := by
  have : Algebra.IsAlgebraic K₁ F₁ := Algebra.IsAlgebraic.of_finite K₁ F₁; have : Algebra.IsAlgebraic K₁ E₁ := Algebra.IsAlgebraic.of_finite K₁ E₁; have : Algebra.IsAlgebraic E₁ F₁ := Algebra.IsAlgebraic.of_finite E₁ F₁
  have : IsCommMonObj ((Over.pullback (Spec.algebraMap K₁ E₁)).obj A) := ((Over.pullback (Spec.algebraMap K₁ E₁)).mapCommMon.obj ⟨A⟩).comm
  have : IsCommMonObj ((Over.pullback (Spec.algebraMap K₁ F₁)).obj A) := ((Over.pullback (Spec.algebraMap K₁ F₁)).mapCommMon.obj ⟨A⟩).comm
  intro _ _ _ _
  have hTF : ThickHomOn A u_thick δ F₁ := hT F₁
  have he_iso : ∀ z : E₁, ‖algebraMap E₁ F₁ z‖ = ‖z‖ := norm_algebraMap_spectralNorm (K₁ := K₁)
  obtain ⟨π_F, hπF_hi, hπF_val, hπF_max⟩ := exists_uniformizer_of_finite_tower V E (K₁ := K₁) (F := F₁)
  have hπF_lo : (1 + δ)⁻¹ ≤ ‖(π_F : F₁)‖ := hπ_lo.trans ((he_iso _).symm.trans_le (hπF_max (Units.map (algebraMap E₁ F₁).toMonoidHom π) ((he_iso _).trans_lt hπ_hi)))
  have hb {K : Type} [NormedField K] {x : Fin g → Kˣ} (hx : x ∈ torusPolyannulus K g δ) : ∀ i, r_thick.ρ i ≤ ‖(x i : K)‖ ∧ ‖(x i : K)‖ ≤ r_thick.R i := fun i ↦ ⟨((hTF.le i).1).trans (hx i).1, (hx i).2.trans (hTF.le i).2⟩
  let u_loc_E : torusPolyannulus E₁ g δ → (Over.mk (𝟙 (Spec (CommRingCat.of E₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ E₁)).obj A) := fun x ↦ thickEvalPt A u_thick E₁ x.1 (hb x.2)
  let u_loc_F : torusPolyannulus F₁ g δ → (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A) := fun x ↦ thickEvalPt A u_thick F₁ x.1 (hb x.2)
  obtain ⟨u_F₁, hu_F₁, -⟩ := existsUnique_extend_from_polyannulus_of_uniformizer hδ0 hδ1 hπF_lo hπF_hi hπF_val u_loc_F (fun x y hx hy hxy ↦ hTF.mul x y _ _ _ hx hy hxy)
  let e : E₁ →ₐ[K₁] F₁ := IsScalarTower.toAlgHom K₁ E₁ F₁
  have h_comm : ∀ x : Fin g → E₁ˣ, baseChangePtsMap A e (u_E₁ x) = u_F₁ (torusMap (algebraMap E₁ F₁) g x) :=
    extend_from_polyannulus_functorial hδ0 hδ1 hπ_lo hπ_hi hπ_val (algebraMap E₁ F₁) he_iso (baseChangePtsMap A e) u_loc_E u_loc_F u_E₁ u_F₁ (fun x hx ↦ hu_E₁ x _ hx) hu_F₁
      (fun x hx ↦ baseChangePtsMap_thickEvalPt A u_thick e he_iso x (hb hx))
  have h_gal : ∀ (σ : F₁ ≃ₐ[E₁] F₁) (y : Fin g → F₁ˣ), y ∈ u_F₁.ker → torusMap σ.toRingHom g y ∈ u_F₁.ker := fun σ y hy ↦ by
    let σK : F₁ →ₐ[K₁] F₁ := (σ : F₁ →ₐ[E₁] F₁).restrictScalars K₁
    have hσ : ∀ z : F₁, ‖σK z‖ = ‖z‖ := norm_algHom_spectralNorm σK
    have h := extend_from_polyannulus_functorial hδ0 hδ1 hπF_lo hπF_hi hπF_val σK.toRingHom hσ (baseChangePtsMap A σK) u_loc_F u_loc_F u_F₁ u_F₁ hu_F₁ hu_F₁
      (fun x hx ↦ baseChangePtsMap_thickEvalPt A u_thick σK hσ x (hb hx)) y
    rw [MonoidHom.mem_ker] at hy ⊢; exact h.symm.trans ((congrArg (baseChangePtsMap A σK) hy).trans (map_one _))
  have htow : ∀ z : F₁, ‖z‖ = @norm F₁ (spectralNorm.normedField E₁ F₁).toNorm z := norm_spectralNorm_tower (K₀ := K₁) (K₁ := E₁)
  have h_unit : ∀ w ∈ @unitTorusSubgroup F₁ (spectralNorm.normedField E₁ F₁) g, w ∈ u_F₁.ker → w = 1 := fun w hw hwk ↦ by
    have hw' : w ∈ unitTorusSubgroup F₁ g := fun i ↦ (htow _).trans (hw i)
    have hwp : w ∈ torusPolyannulus F₁ g δ := fun i ↦ ⟨(sub_le_self 1 hδ0.le).trans_eq (hw' i).symm, (hw' i).trans_le (le_add_of_nonneg_right hδ0.le)⟩
    exact hTF.ker_unit w (hb hwp) hw' ((hu_F₁ w hwp).symm.trans hwk)
  exact ⟨u_F₁, fun x _ hm ↦ hu_F₁ x hm, ker_eq_map_of_isGalois u_E₁ u_F₁ (baseChangePtsMap A e) (baseChangePtsMap_injective A e) h_comm h_gal h_unit⟩

/-- Extracts a finite Galois extension `F₁ / K₁` with an `m_rat`-th root `π_box` of `ϖ`, a torus homomorphism `u_F₁ : (Fin g → F₁ˣ) →* A(F₁)`
extending `u_thick`, and a full-rank `ℤ`-basis `b` of `u_F₁.ker` defined over `E₁` with `M_tor`-th roots and roots of unity in `F₁`. -/
theorem exists_galois_period_lattice_of_thick_hom {V E K₁ κ : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Finite (IsLocalRing.ResidueField V)] [Field E] [Algebra V E] [IsFractionRing V E] [NontriviallyNormedField K₁] [IsUltrametricDist K₁] [CompleteSpace K₁] [CharZero K₁]
    [NormedAlgebra (DVRFrac V E) K₁] [Module.Finite (DVRFrac V E) K₁] [Fintype κ] (ϖ : K₁) (hϖ0 : 0 < ‖ϖ‖) (_hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    {g : ℕ} (A : Over (Spec (CommRingCat.of K₁))) [GrpObj A] [IsCommMonObj A] [SmoothOfRelativeDimension g A.hom] (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    {r_thick : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r_thick) (_hr_aff : TauCeti.IsAffinoidAlgebra K₁ (Polyannulus K₁ g r_thick))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ_lo : ∀ i, r_thick.ρ i ≤ 1 - δ) (hδ_hi : ∀ i, 1 + δ ≤ r_thick.R i) (u_thick : Over.mk (Spec.algebraMap K₁ (Polyannulus K₁ g r_thick)) ⟶ A)
    (h_mul : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], let : NormedField F := spectralNorm.normedField K₁ F; let : IsUltrametricDist F := isUltrametricDist_spectralNorm K₁ F
      let : CompleteSpace F := completeSpace_spectralNorm K₁ F; let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
      ∀ x y (hx : x ∈ torusPolyannulus F g δ) (hy : y ∈ torusPolyannulus F g δ) (hxy : x * y ∈ torusPolyannulus F g δ),
        thickEvalPt A u_thick F (x * y) (fun i ↦ ⟨(hδ_lo i).trans (hxy i).1, (hxy i).2.trans (hδ_hi i)⟩) =
        thickEvalPt A u_thick F x (fun i ↦ ⟨(hδ_lo i).trans (hx i).1, (hx i).2.trans (hδ_hi i)⟩) * thickEvalPt A u_thick F y (fun i ↦ ⟨(hδ_lo i).trans (hy i).1, (hy i).2.trans (hδ_hi i)⟩))
    (h_unit_inj : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], let : NormedField F := spectralNorm.normedField K₁ F; let : IsUltrametricDist F := isUltrametricDist_spectralNorm K₁ F
      let : CompleteSpace F := completeSpace_spectralNorm K₁ F; let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
      ∀ x (hx : x ∈ unitTorusSubgroup F g) y (hy : y ∈ unitTorusSubgroup F g),
        thickEvalPt A u_thick F x (fun i ↦ ⟨(hδ_lo i).trans ((sub_le_self 1 hδ0.le).trans_eq (hx i).symm), (hx i).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi i))⟩) =
        thickEvalPt A u_thick F y (fun i ↦ ⟨(hδ_lo i).trans ((sub_le_self 1 hδ0.le).trans_eq (hy i).symm), (hy i).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi i))⟩) → x = y)
    (h_one : thickEvalPt A u_thick K₁ 1 (fun i ↦ ⟨(hδ_lo i).trans ((sub_le_self 1 hδ0.le).trans_eq (norm_one (α := K₁)).symm), (norm_one (α := K₁)).trans_le (le_trans (le_add_of_nonneg_right hδ0.le) (hδ_hi i))⟩) = 1)
    {M_tor : ℕ} (hM_tor : 0 < M_tor) :
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra K₁ F₁) (_ : Module.Finite K₁ F₁), let : NormedField F₁ := spectralNorm.normedField K₁ F₁; let : IsUltrametricDist F₁ := isUltrametricDist_spectralNorm K₁ F₁
      let : CompleteSpace F₁ := completeSpace_spectralNorm K₁ F₁; let : NormedAlgebra K₁ F₁ := spectralNorm.normedAlgebra K₁ F₁
      ∃ (π_box : F₁ˣ) (u_F₁ : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap K₁ F₁)).obj A)),
        ‖(π_box : F₁)‖ = ‖ϖ‖ ^ (1 / (m_rat : ℝ)) ∧ (∀ x (hx : x ∈ torusPolyannulus F₁ g δ), u_F₁ x = thickEvalPt A u_thick F₁ x (fun i ↦ ⟨(hδ_lo i).trans (hx i).1, (hx i).2.trans (hδ_hi i)⟩)) ∧
        (∃ b : Fin g → u_F₁.ker, LinearIndependent ℝ (fun j i ↦ -Real.log ‖((b j).1 i : F₁)‖) ∧ Subgroup.closure (Set.range fun j ↦ (b j).1) = u_F₁.ker ∧
          (∀ j i, ∃ r : F₁ˣ, r ^ M_tor = (b j).1 i) ∧ (∃ ζ : F₁, IsPrimitiveRoot ζ M_tor) ∧ Nat.card {ζ : F₁ˣ // ζ ^ M_tor = 1} = M_tor) := by
  have : IsProper A.hom := hL.isProper
  have hT : ∀ (F : Type) [Field F] [Algebra K₁ F] [Module.Finite K₁ F], ThickHomOnSpectral A u_thick δ F := fun F _ _ _ ↦ by
    let : NormedField F := spectralNorm.normedField K₁ F; have : IsUltrametricDist F := isUltrametricDist_spectralNorm K₁ F
    have : CompleteSpace F := completeSpace_spectralNorm K₁ F; let : NormedAlgebra K₁ F := spectralNorm.normedAlgebra K₁ F
    exact ⟨fun i ↦ ⟨hδ_lo i, hδ_hi i⟩, fun x y _ _ _ mx my mxy ↦ h_mul F x y mx my mxy,
      fun x _ mx h1 ↦ h_unit_inj F x mx 1 (Subgroup.one_mem _) (h1.trans (thickEvalPt_one A u_thick hδ0 hδ_lo hδ_hi h_one).symm)⟩
  obtain ⟨E₁, instE₁F, instE₁A, instE₁M, π_box_E₁, π_E₁, hπbox_E₁, hπE₁_lo, hπE₁_hi, hπE₁_val⟩ := exists_fine_uniformizer_ext V E K₁ ϖ hϖ0 hm_rat hδ0
  let : NontriviallyNormedField E₁ := spectralNorm.nontriviallyNormedField K₁ E₁
  have : IsUltrametricDist E₁ := isUltrametricDist_spectralNorm K₁ E₁; have : CompleteSpace E₁ := completeSpace_spectralNorm K₁ E₁; let : NormedAlgebra K₁ E₁ := spectralNorm.normedAlgebra K₁ E₁
  let : Algebra (DVRFrac V E) E₁ := (RingHom.comp (algebraMap K₁ E₁) (algebraMap (DVRFrac V E) K₁)).toAlgebra; have : IsScalarTower (DVRFrac V E) K₁ E₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (DVRFrac V E) E₁ := Module.Finite.trans K₁ E₁
  let : NormedAlgebra (DVRFrac V E) E₁ := { norm_smul_le := fun _ _ ↦ by rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply (DVRFrac V E) K₁ E₁, norm_algebraMap', norm_algebraMap'] }
  have : CharZero E₁ := ⟨fun a b h ↦ Nat.cast_injective (R := K₁) ((algebraMap K₁ E₁).injective (by simpa using h))⟩
  have : IsCommMonObj ((Over.pullback (Spec.algebraMap K₁ E₁)).obj A) := ((Over.pullback (Spec.algebraMap K₁ E₁)).mapCommMon.obj ⟨A⟩).comm
  have hTE : ThickHomOn A u_thick δ E₁ := hT E₁
  have hb {x : Fin g → E₁ˣ} (hx : x ∈ torusPolyannulus E₁ g δ) : ∀ i, r_thick.ρ i ≤ ‖(x i : E₁)‖ ∧ ‖(x i : E₁)‖ ≤ r_thick.R i := fun i ↦ ⟨(hδ_lo i).trans (hx i).1, (hx i).2.trans (hδ_hi i)⟩
  obtain ⟨u_E₁, hu_E₁, -⟩ := existsUnique_extend_from_polyannulus_of_uniformizer hδ0 hδ1 hπE₁_lo hπE₁_hi hπE₁_val
    (fun x : torusPolyannulus E₁ g δ ↦ thickEvalPt A u_thick E₁ x.1 (hb x.2)) (fun x y hx hy hxy ↦ hTE.mul x y _ _ _ hx hy hxy)
  have hu' : ∀ (x : Fin g → E₁ˣ) (hx : ∀ i, r_thick.ρ i ≤ ‖(x i : E₁)‖ ∧ ‖(x i : E₁)‖ ≤ r_thick.R i), x ∈ torusPolyannulus E₁ g δ → u_E₁ x = thickEvalPt A u_thick E₁ x hx := fun x _ hm ↦ hu_E₁ x hm
  have hup {x : Fin g → E₁ˣ} (hx : x ∈ unitTorusSubgroup E₁ g) : x ∈ torusPolyannulus E₁ g δ := fun i ↦ ⟨(sub_le_self 1 hδ0.le).trans_eq (hx i).symm, (hx i).trans_le (le_add_of_nonneg_right hδ0.le)⟩
  have hu₁_inj : Function.Injective (u_E₁.comp (unitTorusSubgroup E₁ g).subtype) := (injective_iff_map_eq_one _).mpr fun x hx ↦ Subtype.ext (hTE.ker_unit x.1 (hb (hup x.2)) x.2 ((hu_E₁ x.1 (hup x.2)).symm.trans hx))
  have h_discr := discreteness_of_thick_hom (V := V) (E := E) A u_thick hδ0 hδ1 hT hTE π_E₁ hπE₁_lo hπE₁_hi u_E₁ hu'
  have h_fin := finiteQuotient_of_thick_hom (V := V) (E := E) A L hL hr_unit u_thick hδ0.le u_E₁ hu' hu₁_inj
  have hid : torusMap (RingHom.id E₁) g = MonoidHom.id _ := MonoidHom.ext fun x ↦ funext fun i ↦ Units.ext rfl
  obtain ⟨⟨b_E₁, hb_lin, hb_span⟩, -⟩ := exists_periodLattice_basis_of_discrete_of_finite_quotient (RingHom.id E₁) (fun _ ↦ rfl) u_E₁ (norm_pos_iff.mpr π_E₁.ne_zero) hπE₁_hi hπE₁_val
    (by rw [hid, Subgroup.comap_id]; exact h_fin) h_discr
  obtain ⟨F₁, instF₁F, instF₁A, instF₁M, instGal, hroots, hζ, hcard⟩ := exists_galois_splitting_ext_for_periods E₁ (fun j ↦ (b_E₁ j).1) hM_tor
  let : Algebra K₁ F₁ := (RingHom.comp (algebraMap E₁ F₁) (algebraMap K₁ E₁)).toAlgebra; have : IsScalarTower K₁ E₁ F₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl; have : Module.Finite K₁ F₁ := Module.Finite.trans E₁ F₁
  let : Algebra (DVRFrac V E) F₁ := (RingHom.comp (algebraMap K₁ F₁) (algebraMap (DVRFrac V E) K₁)).toAlgebra; have : IsScalarTower (DVRFrac V E) K₁ F₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (DVRFrac V E) F₁ := Module.Finite.trans K₁ F₁; have : Algebra.IsAlgebraic K₁ F₁ := Algebra.IsAlgebraic.of_finite K₁ F₁
  obtain ⟨u_F₁, hu_F₁, hker⟩ := galois_descent_of_thick_hom (V := V) (E := E) (F₁ := F₁) A u_thick hδ0 hδ1 hT π_E₁ hπE₁_lo hπE₁_hi hπE₁_val u_E₁ hu'
  have he_iso : ∀ z : E₁, @norm F₁ (spectralNorm.normedField K₁ F₁).toNorm (algebraMap E₁ F₁ z) = ‖z‖ := norm_algebraMap_spectralNorm (K₁ := K₁)
  let b : Fin g → u_F₁.ker := fun j ↦ ⟨torusMap (algebraMap E₁ F₁) g (b_E₁ j).1, hker ▸ Subgroup.mem_map_of_mem _ (b_E₁ j).2⟩
  have hlog : (fun (j : Fin g) (i : Fin g) ↦ -Real.log (@norm F₁ (spectralNorm.normedField K₁ F₁).toNorm ((b j).1 i : F₁))) = fun j i ↦ -Real.log ‖((b_E₁ j).1 i : E₁)‖ :=
    funext fun j ↦ funext fun i ↦ congrArg (fun t ↦ -Real.log t) (he_iso _)
  have hLI : LinearIndependent ℝ (fun (j : Fin g) (i : Fin g) ↦ -Real.log (@norm F₁ (spectralNorm.normedField K₁ F₁).toNorm ((b j).1 i : F₁))) := by rw [hlog]; exact hb_lin
  exact ⟨F₁, inferInstance, inferInstance, inferInstance, Units.map (algebraMap E₁ F₁).toMonoidHom π_box_E₁, u_F₁, (he_iso _).trans hπbox_E₁, fun x hx ↦ hu_F₁ x _ hx, b, hLI,
    (congrArg Subgroup.closure (Set.range_comp (torusMap (algebraMap E₁ F₁) g) (fun j ↦ (b_E₁ j).1))).trans ((MonoidHom.map_closure _ _).symm.trans ((congrArg (Subgroup.map _) hb_span).trans hker.symm)), hroots, hζ, hcard⟩

end Lib.AlgebraicGeometry.Degeneration
