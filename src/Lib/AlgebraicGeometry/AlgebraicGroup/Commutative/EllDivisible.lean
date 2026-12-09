module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.FunctorOfPoints
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Image
public import TauCeti.RingTheory.Etale.Splitting
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.Etale.IndEtale

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite WithConv TauCeti
open scoped TensorProduct CategoryTheory.MonObj AlgebraicGeometry.AbelianVariety.Hom

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative

/-! ### 1. Geometric points and functoriality -/

/-- The additive group of `AlgebraicClosure k`-points of a commutative group scheme over `Spec k`. -/
abbrev GeomPoints (k : Type) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] :=
  Additive (Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ G)

@[simp] lemma comp_isMonHom_mul {S : Scheme} {T G H : Over S} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] (x y : T ⟶ G) : (x * y) ≫ f = (x ≫ f) * (y ≫ f) := by rw [Hom.mul_def, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, lift_map, Hom.mul_def]
@[simp] lemma comp_isMonHom_one {S : Scheme} {T G H : Over S} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] : (1 : T ⟶ G) ≫ f = 1 := by rw [Hom.one_def, Category.assoc, IsMonHom.one_hom, Hom.one_def]

/-- Morphism on `GeomPoints` induced by a group-scheme homomorphism over `Spec k`. -/
def geomPointsMap (k : Type) [Field k] {G H : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] (f : G ⟶ H) [IsMonHom f] : GeomPoints k G →+ GeomPoints k H where
  toFun x := Additive.ofMul (Additive.toMul x ≫ f); map_zero' := congrArg Additive.ofMul (comp_isMonHom_one f); map_add' _ _ := congrArg Additive.ofMul (comp_isMonHom_mul f _ _)
@[simp] theorem geomPointsMap_apply (k : Type) [Field k] {G H : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] (f : G ⟶ H) [IsMonHom f] (x : GeomPoints k G) : Additive.toMul (geomPointsMap k f x) = Additive.toMul x ≫ f := rfl

/-- `GeomPoints` preserves binary products. -/
def geomPointsProdEquiv (k : Type) [Field k] (G H : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] : GeomPoints k (G ⊗ H) ≃+ GeomPoints k G × GeomPoints k H where
  toFun x := (Additive.ofMul (Additive.toMul x ≫ fst G H), Additive.ofMul (Additive.toMul x ≫ snd G H)); invFun p := Additive.ofMul (lift (Additive.toMul p.1) (Additive.toMul p.2))
  left_inv x := Additive.toMul.injective (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)); right_inv _ := Prod.ext (Additive.toMul.injective (by simp)) (Additive.toMul.injective (by simp)); map_add' _ _ := Prod.ext (Additive.toMul.injective (comp_isMonHom_mul (fst G H) _ _)) (Additive.toMul.injective (comp_isMonHom_mul (snd G H) _ _))

/-- Transport `IsCommMonObj` across an isomorphism in `Grp (Over S)`. -/
theorem isCommMonObj_of_grpIso {S : Scheme} {G H : Grp (Over S)} [IsCommMonObj G.X] (e : G ≅ H) : IsCommMonObj H.X := by
  rw [isCommMonObj_iff_isMulCommutative]; exact fun _ ↦ ⟨⟨fun x y ↦ by simpa [Category.assoc, ← Grp.comp_hom_hom] using congrArg (· ≫ e.hom.hom.hom) (mul_comm (x ≫ e.inv.hom.hom) (y ≫ e.inv.hom.hom))⟩⟩

private lemma isCommMonObj_of_tensor {S : Scheme} (G H : Over S) [GrpObj G] [GrpObj H] [IsCommMonObj (G ⊗ H)] : IsCommMonObj G ∧ IsCommMonObj H := by
  rw [isCommMonObj_iff_isMulCommutative, isCommMonObj_iff_isMulCommutative]
  exact ⟨fun _ ↦ ⟨⟨fun x y ↦ by simpa using congrArg (· ≫ fst G H) (mul_comm (lift x (1 : _ ⟶ H)) (lift y (1 : _ ⟶ H)))⟩⟩, fun _ ↦ ⟨⟨fun x y ↦ by simpa using congrArg (· ≫ snd G H) (mul_comm (lift (1 : _ ⟶ G) x) (lift (1 : _ ⟶ G) y))⟩⟩⟩

private def mulEquivToAdditive {A B : Type*} [Mul A] [Mul B] (e : A ≃* B) : Additive A ≃+ Additive B where
  toFun x := Additive.ofMul (e (Additive.toMul x)); invFun y := Additive.ofMul (e.symm (Additive.toMul y))
  left_inv _ := Additive.toMul.injective (e.left_inv _); right_inv _ := Additive.toMul.injective (e.right_inv _); map_add' _ _ := congrArg Additive.ofMul (e.map_mul _ _)

private def conjPointsMulEquiv {S : Scheme} {T₁ T₂ : Over S} {G₁ G₂ : Grp (Over S)} (eT : T₁ ≅ T₂) (eG : G₁ ≅ G₂) : (T₁ ⟶ G₁.X) ≃* (T₂ ⟶ G₂.X) where
  toFun x := eT.inv ≫ x ≫ eG.hom.hom.hom; invFun y := eT.hom ≫ y ≫ eG.inv.hom.hom
  left_inv x := by simp only [Category.assoc]; rw [← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  right_inv y := by simp only [Category.assoc]; rw [← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  map_mul' _ _ := by simp only [comp_isMonHom_mul, MonObj.comp_mul]

private def finiteTypeHopfAlgebraIso (k : Type) [Field k] (U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) :
    U.obj.obj ≅ (hopfSpec (CommRingCat.of k)).obj (op ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj U).unop.obj) :=
  let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k; let H := (E.inverse.obj U).unop; let H₀ := (forget₂ (FiniteTypeCommHopfAlgCat.{0, 0} k) (CommHopfAlgCat.{0} k)).op.obj (op H)
  ((affineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso ((finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso ((E.counitIso.app U).symm ≪≫ finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso k (op H)))) ≪≫
    ((affineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorObjIso k H₀).symm) ≪≫ (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (CommRingCat.of k)).app H₀

private def affineGroupPointsMulEquiv (k : Type) [Field k] (U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) (K : Type) [Field K] [Algebra k K] :
    (Over.mk (Spec.algebraMap k K) ⟶ U.obj.obj.X) ≃* WithConv (((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj U).unop.obj →ₐ[k] K) :=
  (conjPointsMulEquiv (Over.isoMk (Iso.refl _) (Category.id_comp (Spec.algebraMap k K))) (finiteTypeHopfAlgebraIso k U)).trans (AlgebraicGeometry.Spec.mapMulEquiv (R := k) (T := K)).symm

/-! ### 2. Smooth unipotent commutative groups -/
section Unipotent
private lemma unipotent_point_pow_eq_one_imp {k H K : Type} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    [Field K] [Algebra k K] {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) {g : WithConv (H →ₐ[k] K)} (hg : TauCeti.HopfAlgebra.IsUnipotentPoint g) (hpow : g ^ ℓ = 1) : g = 1 := by
  obtain ⟨M, _, b, hb⟩ := Comodule.exists_isClosedImmersion_coordinateGroupSchemeHom (k := k) (H := H)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k; let _ : Module.Finite k M := .of_basis b
  have hfaith := (Comodule.isFaithful_iff_isClosedImmersion_coordinateGroupSchemeHom b).mpr hb
  obtain ⟨m, hm⟩ := (TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).mp hg (FGComoduleCat.of (R := k) (C := H) M)
  set E : Module.End K (K ⊗[k] M) := Comodule.endOfPoint M g.ofConv; let Q := ∑ i ∈ Finset.range ℓ, ∑ j ∈ Finset.range i, E ^ j
  have hE : E ^ ℓ = 1 := by have h := congrArg (fun x ↦ (Comodule.pointsAction M x).toLinearMap) hpow; rwa [map_pow, map_one, ← LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, map_pow, LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, Comodule.pointsAction_toLinearMap] at h
  have hcommN : Commute (E - 1) Q := Commute.sum_right _ _ _ fun _ _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ((Commute.refl E).sub_left (Commute.one_left E)).pow_right j
  have hsum : ∑ i ∈ Finset.range ℓ, E ^ i = (ℓ : Module.End K (K ⊗[k] M)) + (E - 1) * Q := by
    calc ∑ i ∈ Finset.range ℓ, E ^ i = ∑ i ∈ Finset.range ℓ, (1 + (E - 1) * ∑ j ∈ Finset.range i, E ^ j) := Finset.sum_congr rfl fun i _ ↦ eq_add_of_sub_eq' (mul_geom_sum E i).symm
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, _root_.mul_one, ← Finset.mul_sum]
  have hu : IsUnit (∑ i ∈ Finset.range ℓ, E ^ i) := by
    rw [hsum]; exact IsNilpotent.isUnit_add_left_of_commute ⟨m, by rw [hcommN.mul_pow, hm, zero_mul]⟩ (by rw [← map_natCast (algebraMap K (Module.End K (K ⊗[k] M)))]; exact (Ne.isUnit hℓ).map _) (by rw [← map_natCast (algebraMap K (Module.End K (K ⊗[k] M)))]; exact (Algebra.commute_algebraMap_left _ _).symm)
  have hmul : (E - 1) * ∑ i ∈ Finset.range ℓ, E ^ i = 0 := by rw [mul_geom_sum, hE, sub_self]
  exact Comodule.pointsAction_injective_of_isFaithful hfaith (LinearEquiv.toLinearMap_injective (by rw [Comodule.pointsAction_toLinearMap, map_one]; exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp hmul)))

private lemma unipotent_point_surj_charP {k H K : Type} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP K p] {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) (hg : ∀ x : WithConv (H →ₐ[k] K), TauCeti.HopfAlgebra.IsUnipotentPoint x) (g : WithConv (H →ₐ[k] K)) : ∃ y : WithConv (H →ₐ[k] K), y ^ ℓ = g := by
  obtain ⟨M, _, b, hb⟩ := Comodule.exists_isClosedImmersion_coordinateGroupSchemeHom (k := k) (H := H)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k; let _ : Module.Finite k M := .of_basis b
  have hfaith := (Comodule.isFaithful_iff_isClosedImmersion_coordinateGroupSchemeHom b).mpr hb
  obtain ⟨n, hn⟩ := (TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).mp (hg g) (FGComoduleCat.of (R := k) (C := H) M)
  obtain ⟨m, hm⟩ := exists_one_add_pow_eq_one_of_natCast_eq_zero (by rw [← map_natCast (algebraMap K (Module.End K (K ⊗[k] M))), CharP.cast_eq_zero, map_zero]) ⟨n, hn⟩
  have hgpow : g ^ p ^ m = 1 := Comodule.pointsAction_injective_of_isFaithful hfaith (LinearEquiv.toLinearMap_injective (by
    rw [map_pow, map_one, ← LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, map_pow, LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, Comodule.pointsAction_toLinearMap, show Comodule.endOfPoint M g.ofConv = 1 + (Comodule.endOfPoint M g.ofConv - 1) from (add_sub_cancel 1 _).symm, hm]; simp [Module.End.one_eq_id]))
  have hcop : Nat.Coprime ℓ (p ^ m) := Nat.Coprime.pow_right m ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun ⟨c, hc⟩ ↦ hℓ (by simp [hc, CharP.cast_eq_zero])).symm
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨1, by simpa [pow_zero, pow_one] using hgpow.symm⟩
  · obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (one_lt_pow₀ (Fact.out : p.Prime).one_lt hm0); have hdiv := Nat.div_add_mod (ℓ * u) (p ^ m); rw [hu, mul_comm] at hdiv
    exact ⟨g ^ u, by rw [← pow_mul, show u * ℓ = 1 + p ^ m * (ℓ * u / p ^ m) from by linarith, pow_add, pow_mul, hgpow, one_pow, _root_.mul_one, pow_one]⟩

private lemma sum_smul_pow_tri {n m : ℕ} {R : Type*} [CommRing R] [Module ℚ R] {B : Matrix (Fin n) (Fin n) R} (hB : B.IsUpperTriangular) (hdiag : ∀ i, B i i = 0) (c : ℕ → ℚ) (hm : 0 < m) :
    (∑ k ∈ Finset.range m, c k • B ^ k).IsUpperTriangular ∧ ∀ i, (∑ k ∈ Finset.range m, c k • B ^ k) i i = c 0 • (1 : R) := by
  have hpow (k : ℕ) (hk : 1 ≤ k) : (B ^ k).IsUpperTriangular ∧ ∀ i, (B ^ k) i i = 0 := ⟨hB.pow k, fun i ↦ by rw [Matrix.pow_apply_diag_of_isUpperTriangular hB, hdiag i, zero_pow (by omega)]⟩
  refine ⟨fun {i j} hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk
    · rw [pow_zero, show (1 : Matrix (Fin n) (Fin n) R) i j = 0 from Matrix.one_apply_ne (ne_of_gt hij), smul_zero]
    · simp [(hpow k (Nat.pos_of_ne_zero hk)).1 hij]
  · simp only [Matrix.sum_apply, Matrix.smul_apply]; rw [Finset.sum_eq_single 0]; { simp }; { intro k _ hk; simp [(hpow k (Nat.pos_of_ne_zero hk)).2 i] }; { exact fun h0 ↦ absurd (Finset.mem_range.mpr hm) h0 }

private lemma unipotent_point_surj_charZero {k H : Type} [Field k] [CharZero k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
    {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) (hg : ∀ x : WithConv (H →ₐ[k] AlgebraicClosure k), TauCeti.HopfAlgebra.IsUnipotentPoint x) (g : WithConv (H →ₐ[k] AlgebraicClosure k)) : ∃ y : WithConv (H →ₐ[k] AlgebraicClosure k), y ^ ℓ = g := by
  let K := AlgebraicClosure k; let HK := CommHopfAlgCat.of K (K ⊗[k] H); have hred : IsReduced HK := TauCeti.HopfAlgebra.isReduced_of_charZero K HK
  have hgeom : geometricallyUnipotentPointsCommHopfAlgProperty K HK := (geometricallyUnipotentPointsCommHopfAlgProperty_iff K HK).mpr fun x ↦ by
    let ψ : K ≃ₐ[K] AlgebraicClosure K := AlgEquiv.ofBijective (Algebra.ofId K (AlgebraicClosure K)) IsAlgClosed.algebraMap_bijective_of_isIntegral; let _ : Algebra K K := Algebra.id K
    let x₀ : WithConv (HK →ₐ[K] K) := AlgHom.mapValue ψ.symm.toAlgHom x; have hx : x = AlgHom.mapValue ψ.toAlgHom x₀ := WithConv.ext (AlgHom.ext fun a ↦ by simp [x₀])
    rw [hx, TauCeti.HopfAlgebra.isUnipotentPoint_mapValue_iff_of_injective x₀ ψ.toAlgHom ψ.injective, ← (AlgHom.baseChangePointsMulEquiv (K := K)).apply_symm_apply x₀]
    exact TauCeti.HopfAlgebra.IsUnipotentPoint.baseChangePointsMulEquiv (hg _)
  obtain ⟨n, inj, hclosed⟩ := geometricallyUnipotentPointsCommHopfAlgProperty.exists_isClosedImmersion_upperUnitriangularGroupScheme (k := K) (H := HK) hgeom
  let φ : CommHopfAlgCat.of K (UpperUnitriangular.coordinateHopfAlgebra K (Fin n)) ⟶ HK := ((hopfSpec.fullyFaithful (R := CommRingCat.of K)).preimage (inj ≫ eqToHom (UpperUnitriangular.groupScheme_def K (Fin n)))).unop
  have hφ_surj : Function.Surjective φ.hom := by
    rw [← CommHopfAlgCat.isClosedImmersion_hopfSpec_map_iff (S := CommRingCat.of K) φ, show (hopfSpec (CommRingCat.of K)).map φ.op = inj ≫ eqToHom (UpperUnitriangular.groupScheme_def K (Fin n)) by simpa [φ] using (hopfSpec.fullyFaithful (R := CommRingCat.of K)).map_preimage _]
    simpa [Grp.comp', Mon.comp_hom', Over.comp_left, MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)] using hclosed
  let A := UpperUnitriangular.pointsMulEquiv K (Fin n) (BialgHom.mapDomain φ.hom (AlgHom.baseChangePointsMulEquiv (K := K) g))
  have hU := UpperUnitriangularGroup.isUpperUnitriangular A; have hA := hU.isNilpotent_sub_one; let M : Matrix (Fin n) (Fin n) K := (A : GL (Fin n) K); let L := IsNilpotent.log M
  have ⟨hLtri, hLdiag⟩ : L.IsUpperTriangular ∧ ∀ i, L i i = 0 := by
    obtain ⟨m, hm⟩ := hA; have h := sum_smul_pow_tri (hU.isUpperTriangular.sub (Matrix.blockTriangular_one : (1 : Matrix (Fin n) (Fin n) K).IsUpperTriangular)) (fun i ↦ by simp) (fun k ↦ (-1 : ℚ) ^ (k + 1) / (k : ℚ)) (Nat.succ_pos m)
    rw [show L = ∑ k ∈ Finset.range (m + 1), ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) • (M - 1) ^ k from IsNilpotent.log_eq_sum (pow_eq_zero_of_le (Nat.le_succ m) hm)]; exact ⟨h.1, fun i ↦ by simpa using h.2 i⟩
  have hLnil : IsNilpotent L := Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero hLtri hLdiag
  let Lp := L.map Polynomial.C; let XLp : Matrix (Fin n) (Fin n) (Polynomial K) := (Polynomial.X : Polynomial K) • Lp
  have hLpt : XLp.IsUpperTriangular := (hLtri.map Polynomial.C).smul _; have hLpd : ∀ i, XLp i i = 0 := fun i ↦ by dsimp only [XLp, Lp]; rw [Matrix.smul_apply, Matrix.map_apply, hLdiag i, map_zero, smul_zero]
  have hLpnil : IsNilpotent XLp := Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero hLpt hLpd
  have hexp_tri : (IsNilpotent.exp XLp).IsUpperUnitriangular := by
    obtain ⟨m, hm⟩ := hLpnil; rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ m) hm), Matrix.isUpperUnitriangular_def]
    have h := sum_smul_pow_tri hLpt hLpd (fun k ↦ (k.factorial : ℚ)⁻¹) (Nat.succ_pos m); exact ⟨h.1, fun i ↦ by simpa using h.2 i⟩
  let EU : upperUnitriangularGroup (Fin n) (Polynomial K) := ⟨hexp_tri.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hexp_tri⟩
  let γ : UpperUnitriangular.coordinateHopfAlgebra K (Fin n) →ₐ[K] Polynomial K := ((UpperUnitriangular.pointsMulEquiv K (Fin n)).symm EU).ofConv
  have hexp_at (t : K) : ((UpperUnitriangularGroup.map (Polynomial.aeval t).toRingHom EU : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = IsNilpotent.exp (t • L) := by
    have harg : (Polynomial.aeval t).toRingHom.mapMatrix XLp = t • L := by ext a b; simp [XLp, Lp]; exact mul_comm _ _
    have hmap := IsNilpotent.map_exp hLpnil (Polynomial.aeval t).toRingHom.mapMatrix; rw [harg] at hmap; ext i j; rw [UpperUnitriangularGroup.map_apply, Matrix.IsUpperUnitriangular.coe_toGL]; exact congrArg (fun N : Matrix (Fin n) (Fin n) K ↦ N i j) hmap
  have hker : RingHom.ker φ.hom.toAlgHom.toRingHom ≤ RingHom.ker γ.toRingHom := fun x hx ↦ by
    rw [RingHom.mem_ker] at hx ⊢; refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (γ x) (f := fun i : Fin ((γ x).natDegree + 1) ↦ (i : K)) (Nat.cast_injective.comp Fin.val_injective) (fun i ↦ ?_) (by simp)
    have hm1 : Polynomial.eval (i : K) (γ x) = ((UpperUnitriangular.pointsMulEquiv K (Fin n)).symm (UpperUnitriangularGroup.map (Polynomial.aeval (i : K)).toRingHom EU)).ofConv x := by
      rw [← Polynomial.coe_aeval_eq_eval]; simpa [γ] using AlgHom.congr_fun (congrArg WithConv.ofConv (UpperUnitriangular.mapValue_pointsMulEquiv_symm_apply K (Fin n) (Polynomial.aeval (i : K)) EU)) x
    have hm2 : UpperUnitriangularGroup.map (Polynomial.aeval (i : K)).toRingHom EU = A ^ (i : ℕ) := by
      apply UpperUnitriangularGroup.ext; intro a b _; have hu := congrArg (fun v : (Matrix (Fin n) (Fin n) K)ˣ ↦ (v : Matrix (Fin n) (Fin n) K)) (TauCeti.expSMulHom_ofAdd_natCast K hLnil i)
      rw [TauCeti.coe_expSMulHom, toAdd_ofAdd, Units.val_pow_eq_pow_val, TauCeti.coe_nilpotentExpUnit, IsNilpotent.exp_log hA] at hu; rw [hexp_at (i : K), Subgroup.coe_pow, Units.val_pow_eq_pow_val, ← hu]
    rw [hm1, hm2, ← map_pow, (UpperUnitriangular.pointsMulEquiv K (Fin n)).symm_apply_apply, ← map_pow, BialgHom.mapDomain_apply, AlgHom.comp_apply, show φ.hom.toAlgHom x = 0 from hx, map_zero]
  let s : ↑HK → UpperUnitriangular.coordinateHopfAlgebra K (Fin n) := Function.surjInv hφ_surj; have hs (z : ↑HK) : φ.hom (s z) = z := Function.surjInv_eq hφ_surj z
  have hwd {a b} (h : φ.hom a = φ.hom b) : γ a = γ b := sub_eq_zero.mp (by rw [← map_sub]; exact hker (by simp [RingHom.mem_ker, h]))
  let γ' : ↑HK →ₐ[K] Polynomial K :=
    { toFun := fun z ↦ γ (s z), map_one' := (hwd (by rw [hs, map_one])).trans γ.map_one, map_mul' := fun x y ↦ (hwd (by rw [hs, map_mul, hs, hs])).trans (γ.map_mul _ _),
      map_zero' := (hwd (by rw [hs, map_zero])).trans γ.map_zero, map_add' := fun x y ↦ (hwd (by rw [hs, map_add, hs, hs])).trans (γ.map_add _ _), commutes' := fun c ↦ (hwd (by rw [hs]; exact (φ.hom.toAlgHom.commutes c).symm)).trans (γ.commutes c) }
  let t0 : K := (ℓ : K)⁻¹; let hK : WithConv (HK →ₐ[K] K) := toConv ((Polynomial.aeval t0).comp γ'); refine ⟨(AlgHom.baseChangePointsMulEquiv (K := K)).symm hK, ?_⟩
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)).injective; rw [map_pow, MulEquiv.apply_symm_apply]
  have hinj_dom : Function.Injective (BialgHom.mapDomain (A := K) φ.hom) := fun a b hab ↦ WithConv.ext (AlgHom.ext fun z ↦ by obtain ⟨w, rfl⟩ := hφ_surj z; simpa [BialgHom.mapDomain_apply] using AlgHom.congr_fun (congrArg WithConv.ofConv hab) w)
  apply hinj_dom; rw [map_pow]; apply (UpperUnitriangular.pointsMulEquiv K (Fin n)).injective
  have hdom : BialgHom.mapDomain (A := K) φ.hom hK = (UpperUnitriangular.pointsMulEquiv K (Fin n)).symm (UpperUnitriangularGroup.map (Polynomial.aeval t0).toRingHom EU) := by
    rw [← UpperUnitriangular.mapValue_pointsMulEquiv_symm_apply K (Fin n) (Polynomial.aeval t0) EU]
    exact WithConv.ext (AlgHom.ext fun x ↦ by
      have hx : (UpperUnitriangular.upperUnitriangularToPoint K (Fin n) EU).ofConv (s (φ.hom x)) = (UpperUnitriangular.upperUnitriangularToPoint K (Fin n) EU).ofConv x := by simpa [γ] using hwd (hs (φ.hom x))
      simpa [hK, γ', γ] using congrArg (Polynomial.eval t0) hx)
  rw [map_pow, hdom, (UpperUnitriangular.pointsMulEquiv K (Fin n)).apply_symm_apply]; apply UpperUnitriangularGroup.ext; intro i j _
  have hu := congrArg (fun v : (Matrix (Fin n) (Fin n) K)ˣ ↦ (v : Matrix (Fin n) (Fin n) K)) ((TauCeti.expSMulHom K hLnil).map_pow (Multiplicative.ofAdd t0) ℓ)
  rw [Units.val_pow_eq_pow_val, TauCeti.coe_expSMulHom, TauCeti.coe_expSMulHom, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hℓ), _root_.one_smul, IsNilpotent.exp_log hA] at hu; rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, hexp_at t0, ← hu]

section PublicUnipotent
variable (k : Type) [Field k] (U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)) (hU : smoothUnipotentAffineGroupSchemeProperty k U) [IsCommMonObj U.obj.obj.X] {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0)
include hU hℓ

theorem unipotent_geomPoints_ell_bijective : Function.Bijective (nsmulAddMonoidHom ℓ : GeomPoints k U.obj.obj.X →+ GeomPoints k U.obj.obj.X) := by
  let e := mulEquivToAdditive (affineGroupPointsMulEquiv k U (AlgebraicClosure k)); have hg := ((smoothUnipotentAffineGroupSchemeProperty_iff k U).mp hU).2
  have hℓK : (ℓ : AlgebraicClosure k) ≠ 0 := fun h ↦ hℓ ((algebraMap k (AlgebraicClosure k)).injective (by simpa using h)); refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hx0 : ℓ • (x - y) = 0 := by change (nsmulAddMonoidHom ℓ) (x - y) = 0; rw [map_sub, sub_eq_zero]; exact hxy
    have hx : Additive.toMul (e (x - y)) ^ ℓ = 1 := by simpa using congrArg Additive.toMul (show ℓ • e (x - y) = 0 by rw [← map_nsmul, hx0, map_zero])
    have h1 : Additive.toMul (e (x - y)) = 1 := unipotent_point_pow_eq_one_imp hℓK (hg (Additive.toMul (e (x - y)))) hx; exact sub_eq_zero.mp (e.injective (Additive.toMul.injective (by simpa using h1)))
  · suffices ∃ z, z ^ ℓ = Additive.toMul (e y) by obtain ⟨z, hz⟩ := this; exact ⟨e.symm (Additive.ofMul z), e.injective (by rw [nsmulAddMonoidHom_apply, map_nsmul, AddEquiv.apply_symm_apply]; exact Additive.toMul.injective (by simpa using hz))⟩
    rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
    · have : Fact (ringChar k).Prime := ⟨hp⟩; have : CharP k (ringChar k) := ringChar.charP k; have : CharP (AlgebraicClosure k) (ringChar k) := charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective (ringChar k)
      exact unipotent_point_surj_charP (ringChar k) hℓK hg (Additive.toMul (e y))
    · have : CharP k 0 := (ringChar.eq_iff).mp h0; have : CharZero k := CharP.charP_to_charZero k; exact unipotent_point_surj_charZero hℓ hg (Additive.toMul (e y))

theorem unipotent_geomPoints_pow_ell_bijective (n : ℕ) : Function.Bijective (nsmulAddMonoidHom (ℓ ^ n) : GeomPoints k U.obj.obj.X →+ GeomPoints k U.obj.obj.X) := by
  rw [show (⇑(nsmulAddMonoidHom (ℓ ^ n)) : GeomPoints k U.obj.obj.X → _) = (⇑(nsmulAddMonoidHom ℓ))^[n] from funext fun x ↦ by rw [nsmulAddMonoidHom_apply]; change ℓ ^ n • x = (fun z ↦ ℓ • z)^[n] x; rw [smul_iterate]]
  exact (unipotent_geomPoints_ell_bijective k U hU hℓ).iterate n

theorem natCard_tateModuleLevel_unipotent (n : ℕ) : Nat.card (TateModuleLevel ℓ (GeomPoints k U.obj.obj.X) n) = 1 :=
  let _ : Subsingleton (TateModuleLevel ℓ (GeomPoints k U.obj.obj.X) n) := ⟨fun x y ↦ Subtype.ext ((unipotent_geomPoints_pow_ell_bijective k U hU hℓ n).1 (by simpa [← natCast_zsmul] using congrArg Subtype.val ((AddSubgroup.torsionBy.nsmul x).trans (AddSubgroup.torsionBy.nsmul y).symm)))⟩
  Nat.card_unique

theorem subsingleton_tateModule_unipotent : Subsingleton (TateModule ℓ (GeomPoints k U.obj.obj.X)) :=
  TateModule.subsingleton_of_pow_nsmul_eq_zero (N := 0) fun n _ hx ↦ by simpa using (unipotent_geomPoints_pow_ell_bijective k U hU hℓ n).1 (by simpa using hx)
end PublicUnipotent
end Unipotent

/-! ### 3. Tori -/
section Torus
variable (k : Type) [Field k] (T : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))

theorem isCommMonObj_of_torusAffineGroupSchemeProperty (hT : torusAffineGroupSchemeProperty k T) : IsCommMonObj T.obj.obj.X :=
  have := torusCommHopfAlgProperty.isCocomm k _ ((torusAffineGroupSchemeProperty_iff k T).mp hT); isCommMonObj_of_grpIso (finiteTypeHopfAlgebraIso k T).symm

theorem exists_torus_split_algClosure (hT : torusAffineGroupSchemeProperty k T) : ∃ t : ℕ, Nonempty ((Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t)) := by
  let K := AlgebraicClosure k; let H := ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k).inverse.obj T).unop; obtain ⟨t, ⟨i⟩⟩ := (torusCommHopfAlgProperty_iff k H).mp ((torusAffineGroupSchemeProperty_iff k T).mp hT)
  let e0 : Multiplicative (Fin t →₀ ℤ) ≃* Multiplicative (ULift.{0} (Fin t) →₀ ℤ) := AddEquiv.toMultiplicative (Finsupp.domCongr Equiv.ulift.symm)
  let ech : SplitTorus.characterGroup (Fin t) ≅ SplitTorus.characterGroup (ULift.{0} (Fin t)) :=
    { hom := FGCommGrpCat.ofHom e0.toMonoidHom, inv := FGCommGrpCat.ofHom e0.symm.toMonoidHom, hom_inv_id := FGCommGrpCat.hom_ext (MonoidHom.ext fun x ↦ e0.symm_apply_apply x), inv_hom_id := FGCommGrpCat.hom_ext (MonoidHom.ext fun x ↦ e0.apply_symm_apply x) }
  let e3 : (hopfSpec (CommRingCat.of K)).obj (op (CommHopfAlgCat.baseChange (K := K) H.obj)) ≅ SplitTorus.groupScheme K (ULift.{0} (Fin t)) :=
    eqToIso (by change _ = (hopfSpec (CommRingCat.of K)).obj (op ((forget₂ _ _).obj (FiniteTypeCommHopfAlgCat.baseChange (K := K) H))); rfl) ≪≫ ((hopfSpec (CommRingCat.of K)).mapIso ((forget₂ (FiniteTypeCommHopfAlgCat.{0, 0} K) (_root_.CommHopfAlgCat.{0} K)).mapIso i).op) ≪≫ eqToIso (DiagonalizableGroup.groupScheme_def K _).symm
  let e4 : SplitTorus.groupScheme K (ULift.{0} (Fin t)) ≅ SplitTorus.groupScheme K (Fin t) :=
    { hom := DiagonalizableGroup.groupSchemeMap K ech.hom, inv := DiagonalizableGroup.groupSchemeMap K ech.inv, hom_inv_id := by rw [← DiagonalizableGroup.groupSchemeMap_comp, ech.inv_hom_id, DiagonalizableGroup.groupSchemeMap_id], inv_hom_id := by rw [← DiagonalizableGroup.groupSchemeMap_comp, ech.hom_inv_id, DiagonalizableGroup.groupSchemeMap_id] }
  exact ⟨t, ⟨(Over.pullback (Spec.algebraMap k K)).mapGrp.mapIso (finiteTypeHopfAlgebraIso k T) ≪≫ AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso H.obj ≪≫ e3 ≪≫ e4⟩⟩

private def torusGeomPointsEquiv [IsCommMonObj T.obj.obj.X] {t : ℕ} (e : (Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t)) : GeomPoints k T.obj.obj.X ≃+ Additive (Fin t → (AlgebraicClosure k)ˣ) :=
  let K := AlgebraicClosure k; let s := Spec.algebraMap k K; let T₀ : Over (Spec (CommRingCat.of K)) := Over.mk (𝟙 (Spec (CommRingCat.of K))); let eOver : (Over.map s).obj T₀ ≅ Over.mk s := Over.isoMk (Iso.refl _) (Category.id_comp s)
  let e0 : (Over.mk s ⟶ T.obj.obj.X) ≃* ((Over.map s).obj T₀ ⟶ T.obj.obj.X) := { toFun := fun x ↦ eOver.hom ≫ x, invFun := fun y ↦ eOver.inv ≫ y, left_inv := fun x ↦ by simp [← Category.assoc], right_inv := fun y ↦ by simp [← Category.assoc], map_mul' := fun _ _ ↦ by simp [MonObj.comp_mul] }
  let eOverK : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ≅ T₀ := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (by change 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap K K)); simp))
  mulEquivToAdditive ((e0.trans (GroupScheme.baseChangePointMulEquiv s T.obj.obj T₀).symm).trans ((conjPointsMulEquiv eOverK.symm e).trans SplitTorus.schemePointsMulEquiv))

theorem torus_geomPoints_ell_surjective (hT : torusAffineGroupSchemeProperty k T) [IsCommMonObj T.obj.obj.X] {ℓ : ℕ} (hℓ : 0 < ℓ) : Function.Surjective (nsmulAddMonoidHom ℓ : GeomPoints k T.obj.obj.X →+ GeomPoints k T.obj.obj.X) := by
  obtain ⟨t, ⟨e⟩⟩ := exists_torus_split_algClosure k T hT; let φ := torusGeomPointsEquiv k T e; intro x
  have hex (u : (AlgebraicClosure k)ˣ) : ∃ v : (AlgebraicClosure k)ˣ, v ^ ℓ = u := by obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : AlgebraicClosure k) hℓ; exact ⟨Units.mk0 z fun h ↦ u.ne_zero (by rw [← hz, h, zero_pow hℓ.ne']), Units.ext hz⟩
  choose v hv using fun i ↦ hex (Additive.toMul (φ x) i); refine ⟨φ.symm (Additive.ofMul v), φ.injective ?_⟩
  rw [nsmulAddMonoidHom_apply, map_nsmul, AddEquiv.apply_symm_apply]; exact Additive.toMul.injective (funext fun i ↦ Units.ext (congrArg Units.val (hv i)))

theorem natCard_tateModuleLevel_torus [IsCommMonObj T.obj.obj.X] {t : ℕ} (he : Nonempty ((Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))) {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) (n : ℕ) : Nat.card (TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n) = (ℓ ^ n) ^ t := by
  obtain ⟨e⟩ := he; let φ := torusGeomPointsEquiv k T e; have : NeZero (ℓ : k) := ⟨hℓ⟩; have : NeZero ℓ := .of_neZero_natCast k; have : NeZero (ℓ ^ n) := NeZero.pow
  let eLevel : TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n ≃ (Fin t → rootsOfUnity (ℓ ^ n) (AlgebraicClosure k)) :=
    { toFun := fun x i ↦ ⟨Additive.toMul (φ x) i, (mem_rootsOfUnity _ _).mpr <| by simpa [map_nsmul] using congrArg (fun z : TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n ↦ Additive.toMul (φ z) i) (AddSubgroup.torsionBy.nsmul x)⟩
      invFun := fun f ↦ ⟨φ.symm (Additive.ofMul fun i ↦ (f i : (AlgebraicClosure k)ˣ)), by rw [AddSubgroup.torsionBy.nsmul_iff, ← φ.injective.eq_iff, map_nsmul, map_zero, AddEquiv.apply_symm_apply]; exact Additive.toMul.injective (funext fun i ↦ Units.ext (by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).mp (f i).property)))⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply _), right_inv := fun f ↦ funext fun i ↦ Subtype.ext (by change Additive.toMul (φ (φ.symm _)) i = _; simp) }
  rw [Nat.card_congr eLevel, Nat.card_fun, Nat.card_fin, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

theorem torus_tateModule_equiv [IsCommMonObj T.obj.obj.X] {t : ℕ} (he : Nonempty ((Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) : Nonempty (TateModule ℓ (GeomPoints k T.obj.obj.X) ≃ₗ[ℤ_[ℓ]] (Fin t → ℤ_[ℓ])) :=
  TateModule.nonempty_linearEquiv_of_natCard (natCard_tateModuleLevel_torus k T he hℓ)

theorem finrank_tateModule_torus [IsCommMonObj T.obj.obj.X] {t : ℕ} (he : Nonempty ((Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) : Module.finrank ℤ_[ℓ] (TateModule ℓ (GeomPoints k T.obj.obj.X)) = t :=
  TateModule.finrank_eq_of_natCard (natCard_tateModuleLevel_torus k T he hℓ)
end Torus

/-! ### 4. Abelian varieties -/
section AbelianVariety
variable (k : Type) [Field k] (B : AlgebraicGeometry.AbelianVariety k) (hMul : Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B) {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0)
include hMul hℓ

theorem natCard_tateModuleLevel_abelianVariety (n : ℕ) : Nat.card (TateModuleLevel ℓ (GeomPoints k B.toOver) n) = (ℓ ^ n) ^ (2 * Module.finrank k B.TangentSpace) := by
  obtain ⟨hfin, het, hdeg⟩ := hMul (ℓ ^ n) (by simp [hℓ]); let f : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy ((ℓ ^ n : ℕ) : ℤ)).hom.hom
  have hf_pow (m : ℕ) : AlgebraicGeometry.AbelianVariety.Hom.toOverHom ((𝟙 B : B ⟶ B) ^ m) = (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ m := by
    induction m with | zero => simp | succ m ih => rw [pow_succ, AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mul, ih, AlgebraicGeometry.AbelianVariety.Hom.toOverHom_id]; rfl
  have hf_eq : f.hom.hom = (𝟙 B.toOver : B.toOver ⟶ B.toOver) ^ (ℓ ^ n) := by change AlgebraicGeometry.AbelianVariety.Hom.toOverHom (B.mulBy ((ℓ ^ n : ℕ) : ℤ)) = _; rw [AlgebraicGeometry.AbelianVariety.mulBy_eq_zpow, zpow_natCast]; exact hf_pow (ℓ ^ n)
  have hx_comp (x : Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ B.toOver) : x ≫ f.hom.hom = x ^ (ℓ ^ n) := by
    let ψ : (B.toOver ⟶ B.toOver) →* (Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ B.toOver) := { toFun := (x ≫ ·), map_one' := comp_one x, map_mul' := fun y z ↦ comp_mul x y z }; have hx1 : ψ (𝟙 B.toOver) = x := Category.comp_id x; rw [hf_eq, ← hx1, ← ψ.map_pow]; rfl
  let _ := hfin; have : IsFinite (Limits.kernel f).X.hom := GroupScheme.isFinite_kernel_hom f; have : Etale (Limits.kernel f).X.hom := Grp.etale_kernel_hom f het
  obtain ⟨A, ⟨eA⟩⟩ := (Limits.kernel f).X.hom.exists_finiteEtale_algebra; have : Module.Finite k A.obj := Algebra.FormallyUnramified.finite_of_free k A.obj; have : Module.Free k A.obj := Module.Free.of_divisionRing k A.obj
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k A.obj))) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k A.obj))) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hrank : (Limits.kernel f).X.hom.finrank default = Module.finrank k A.obj := by
    have hw : eA.hom.left ≫ (Limits.kernel f).X.hom = Spec.algebraMap k A.obj := Over.w eA.hom
    rw [← Scheme.Hom.finrank_comp_left_of_isIso eA.hom.left _, hw, Spec.algebraMap]
    exact (congrArg _ (Subsingleton.elim (default : Spec (CommRingCat.of k)) (default : PrimeSpectrum k))).trans ((Scheme.Hom.finrank_SpecMap_algebraMap k A.obj default).trans (by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl))
  let eL := (TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk (R := .of k) (.of k (AlgebraicClosure k))).symm; let eB := (TauCeti.AlgebraicGeometry.algSpecObjIsoOverMk (R := .of k) (.of k A.obj)).symm
  have hcard_ker : Nat.card (Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ (Limits.kernel f).X) = (ℓ ^ n) ^ (2 * Module.finrank k B.TangentSpace) := by
    rw [← hdeg default, GroupScheme.degree_apply, hrank, ← TauCeti.Algebra.Etale.card_algHom_eq_finrank k A.obj (AlgebraicClosure k)]
    exact Nat.card_congr ((Iso.homCongr eL (eA.symm ≪≫ eB)).trans (TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom _ _))
  let eK := GroupScheme.kernelPointsMulEquiv f (Over.mk (Spec.algebraMap k (AlgebraicClosure k)))
  let eLevel : (Over.mk (Spec.algebraMap k (AlgebraicClosure k)) ⟶ (Limits.kernel f).X) ≃ TateModuleLevel ℓ (GeomPoints k B.toOver) n :=
    { toFun := fun x ↦ ⟨Additive.ofMul (eK x).1, by rw [AddSubgroup.torsionBy.nsmul_iff]; have h1 : (eK x).1 ^ (ℓ ^ n) = 1 := (by rw [← hx_comp]; exact (eK x).2); exact Additive.toMul.injective (by simpa using h1)⟩
      invFun := fun y ↦ eK.symm ⟨Additive.toMul (y : GeomPoints k B.toOver), by simpa [hx_comp] using congrArg Additive.toMul (Subtype.ext_iff.mp (AddSubgroup.torsionBy.nsmul y))⟩
      left_inv := fun x ↦ eK.symm_apply_apply x, right_inv := fun y ↦ Subtype.ext (Additive.toMul.injective (by simp [eK.apply_symm_apply])) }
  rw [← hcard_ker]; exact (Nat.card_congr eLevel).symm

theorem abelianVariety_tateModule_equiv [Fact ℓ.Prime] : Nonempty (TateModule ℓ (GeomPoints k B.toOver) ≃ₗ[ℤ_[ℓ]] (Fin (2 * Module.finrank k B.TangentSpace) → ℤ_[ℓ])) :=
  TateModule.nonempty_linearEquiv_of_natCard (natCard_tateModuleLevel_abelianVariety k B hMul hℓ)

theorem finrank_tateModule_abelianVariety [Fact ℓ.Prime] : Module.finrank ℤ_[ℓ] (TateModule ℓ (GeomPoints k B.toOver)) = 2 * Module.finrank k B.TangentSpace :=
  TateModule.finrank_eq_of_natCard (natCard_tateModuleLevel_abelianVariety k B hMul hℓ)
end AbelianVariety

/-! ### 5. Chevalley exactness and rank formula -/
section Chevalley
variable (k : Type) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [LocallyOfFiniteType G.hom]
  {B : AlgebraicGeometry.AbelianVariety k} {q : Grp.mk G ⟶ Grp.mk B.toOver} {T U : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)}

theorem chevalley_geomPoints_exact (hsurj : Surjective q.hom.hom.left) (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) :
    let _ : IsCommMonObj (Limits.kernel q).X := GroupScheme.isCommMonObj_kernel q; let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
    let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
    Function.Injective (geomPointsMap k inc) ∧ Function.Exact (geomPointsMap k inc) (geomPointsMap k q.hom.hom) ∧ Function.Surjective (geomPointsMap k q.hom.hom) := by
  let _ : IsCommMonObj (Limits.kernel q).X := GroupScheme.isCommMonObj_kernel q; let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
  refine ⟨fun x y hxy ↦ Additive.toMul.injective ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · have h := congrArg Additive.toMul hxy; simp only [geomPointsMap_apply, ← Category.assoc] at h; exact (cancel_mono e.inv.hom.hom).mp ((cancel_mono (Limits.kernel.ι q).hom.hom).mp h)
  · simp only [Set.mem_range]; constructor
    · intro hx; obtain ⟨w, hw⟩ := (GroupScheme.exists_comp_kernel_ι_hom_iff (f := q) (Additive.toMul x)).mpr (congrArg Additive.toMul hx)
      exact ⟨Additive.ofMul (w ≫ e.hom.hom.hom), Additive.toMul.injective (by rw [geomPointsMap_apply]; change (w ≫ e.hom.hom.hom) ≫ e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom = _; rw [Category.assoc, ← Category.assoc e.hom.hom.hom, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.id_comp, hw])⟩
    · rintro ⟨w, hw⟩; rw [← hw]; apply Additive.toMul.injective; change Additive.toMul (geomPointsMap k (e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom) w) ≫ q.hom.hom = 1
      rw [geomPointsMap_apply, Category.assoc, Category.assoc, TauCeti.GroupScheme.kernel_ι_comp_hom]; simp [Hom.one_def]
  · have : LocallyOfFiniteType (q.hom.hom.left ≫ B.toOver.hom) := (by rw [Over.w q.hom.hom]; infer_instance)
    have hq_lft : LocallyOfFiniteType q.hom.hom.left := locallyOfFiniteType_of_comp q.hom.hom.left B.toOver.hom
    obtain ⟨xl, hxl⟩ := (Scheme.Hom.exists_comp_eq_iff_mem_range q.hom.hom.left (Additive.toMul y).left).mpr (hsurj.surj _)
    exact ⟨Additive.ofMul (Over.homMk xl (by rw [← Over.w q.hom.hom, reassoc_of% hxl, Over.w (Additive.toMul y)])), Additive.toMul.injective (Over.OverMorphism.ext hxl)⟩

theorem chevalley_tateModuleLevel_exact (hsurj : Surjective q.hom.hom.left) (hT : torusAffineGroupSchemeProperty k T)
    (hU : smoothUnipotentAffineGroupSchemeProperty k U) (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) (n : ℕ) :
    let _ : IsCommMonObj (Limits.kernel q).X := GroupScheme.isCommMonObj_kernel q; let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
    let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
    let fL := TateModule.levelMap (p := ℓ) (geomPointsMap k inc) n; let gL := TateModule.levelMap (p := ℓ) (geomPointsMap k q.hom.hom) n
    Function.Injective fL ∧ Function.Exact fL gL ∧ Function.Surjective gL := by
  let _ : IsCommMonObj (Limits.kernel q).X := GroupScheme.isCommMonObj_kernel q; let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
  have ⟨_, _⟩ := isCommMonObj_of_tensor T.obj.obj.X U.obj.obj.X; obtain ⟨hinj, hex, hgsurj⟩ := chevalley_geomPoints_exact k G hsurj e
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ hℓ (by simp [h]); let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
  refine ⟨fun _ _ hxy ↦ Subtype.ext (hinj (by simpa [TateModule.levelMap_apply] using congrArg Subtype.val hxy)), fun x ↦ ?_, fun z ↦ ?_⟩
  · constructor
    · intro hx; obtain ⟨w, hw⟩ := (hex (x : GeomPoints k G)).mp (by simpa [TateModule.levelMap_apply] using congrArg Subtype.val hx)
      refine ⟨⟨w, (AddSubgroup.torsionBy.nsmul_iff).mpr (hinj (by rw [map_nsmul, hw]; simpa using congrArg Subtype.val (AddSubgroup.torsionBy.nsmul x)))⟩, Subtype.ext (by rw [TateModule.levelMap_apply]; exact hw)⟩
    · rintro ⟨w, hw⟩; rw [← hw]; exact Subtype.ext (by simp only [TateModule.levelMap_apply]; exact (hex _).mpr ⟨w.1, rfl⟩)
  · obtain ⟨y, hy⟩ := hgsurj (z : GeomPoints k B.toOver); obtain ⟨w, hw⟩ := (hex ((ℓ ^ n) • y)).mp (by rw [map_nsmul, hy]; exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul z))
    let p := geomPointsProdEquiv k T.obj.obj.X U.obj.obj.X; obtain ⟨a, ha⟩ := ((torus_geomPoints_ell_surjective k T hT hℓpos).iterate n) (p w).1
    obtain ⟨b, hb⟩ := (unipotent_geomPoints_pow_ell_bijective k U hU hℓ n).2 (p w).2; let w' := p.symm (a, b)
    have hw' : (ℓ ^ n) • w' = w := p.injective (by rw [map_nsmul, AddEquiv.apply_symm_apply]; exact Prod.ext (by have h1 : (fun z : GeomPoints k T.obj.obj.X ↦ ℓ • z)^[n] a = (p w).1 := ha; rwa [smul_iterate] at h1) (by simpa [nsmulAddMonoidHom_apply] using hb))
    refine ⟨⟨y - geomPointsMap k inc w', by rw [AddSubgroup.torsionBy.nsmul_iff, smul_sub, ← map_nsmul, hw', hw, sub_self]⟩, Subtype.ext (by rw [TateModule.levelMap_apply, map_sub, hy, (hex _).mpr ⟨w', rfl⟩, sub_zero])⟩

theorem natCard_tateModuleLevel_chevalley (hsurj : Surjective q.hom.hom.left) (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U) (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) (hMul : Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B) {t : ℕ} (ht : Nonempty ((Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))) {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) (n : ℕ) : Nat.card (TateModuleLevel ℓ (GeomPoints k G) n) = (ℓ ^ n) ^ (t + 2 * Module.finrank k B.TangentSpace) := by
  let _ : IsCommMonObj (Limits.kernel q).X := GroupScheme.isCommMonObj_kernel q; let _ : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
  have ⟨_, _⟩ := isCommMonObj_of_tensor T.obj.obj.X U.obj.obj.X; obtain ⟨hinj, hex, hgsurj⟩ := chevalley_tateModuleLevel_exact k G hsurj hT hU e hℓ n
  let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
  let fL := TateModule.levelMap (p := ℓ) (geomPointsMap k inc) n; let gL := TateModule.levelMap (p := ℓ) (geomPointsMap k q.hom.hom) n
  have hker : fL.range = gL.ker := SetLike.ext fun x ↦ (hex x).symm.trans (AddMonoidHom.mem_ker (f := gL) (x := x)).symm
  let qEquiv := (QuotientAddGroup.quotientAddEquivOfEq hker).trans (QuotientAddGroup.quotientKerEquivOfSurjective gL hgsurj); let p := geomPointsProdEquiv k T.obj.obj.X U.obj.obj.X
  have hP : TateModuleLevel ℓ (GeomPoints k (T.obj.obj.X ⊗ U.obj.obj.X)) n ≃+ TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n × TateModuleLevel ℓ (GeomPoints k U.obj.obj.X) n :=
    { toFun := fun x ↦
        (⟨(p x).1, by rw [AddSubgroup.torsionBy.nsmul_iff, show ℓ ^ n • (p (x : GeomPoints k _)).1 = (p (ℓ ^ n • (x : GeomPoints k _))).1 from (by rw [map_nsmul]; rfl)]; exact (congrArg (fun z ↦ (p z).1) ((AddSubgroup.torsionBy.nsmul_iff).mp x.property)).trans (by simp)⟩,
         ⟨(p x).2, by rw [AddSubgroup.torsionBy.nsmul_iff, show ℓ ^ n • (p (x : GeomPoints k _)).2 = (p (ℓ ^ n • (x : GeomPoints k _))).2 from (by rw [map_nsmul]; rfl)]; exact (congrArg (fun z ↦ (p z).2) ((AddSubgroup.torsionBy.nsmul_iff).mp x.property)).trans (by simp)⟩)
      invFun := fun y ↦ ⟨p.symm (y.1, y.2), by rw [AddSubgroup.torsionBy.nsmul_iff, ← p.injective.eq_iff, map_nsmul, map_zero, AddEquiv.apply_symm_apply]; exact Prod.ext (Subtype.ext_iff.mp (AddSubgroup.torsionBy.nsmul y.1)) (Subtype.ext_iff.mp (AddSubgroup.torsionBy.nsmul y.2))⟩
      left_inv := fun _ ↦ Subtype.ext (p.symm_apply_apply _), right_inv := fun _ ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)), map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  have hcardK := (Nat.card_congr hP.toEquiv).trans (Nat.card_prod _ _); rw [natCard_tateModuleLevel_torus k T ht hℓ n, natCard_tateModuleLevel_unipotent k U hU hℓ n, _root_.mul_one] at hcardK
  have hcardG := AddSubgroup.card_mul_index fL.range
  rw [Nat.card_congr (Equiv.ofBijective fL.rangeRestrict ⟨fun _ _ h ↦ hinj (Subtype.ext_iff.mp h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).symm, hcardK, AddSubgroup.index, Nat.card_congr qEquiv.toEquiv, natCard_tateModuleLevel_abelianVariety k B hMul hℓ n, ← pow_add] at hcardG; exact hcardG.symm

theorem chevalley_tateModule_equiv (hsurj : Surjective q.hom.hom.left) (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U) (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) (hMul : Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B) {t : ℕ} (ht : Nonempty ((Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) : Nonempty (TateModule ℓ (GeomPoints k G) ≃ₗ[ℤ_[ℓ]] (Fin (t + 2 * Module.finrank k B.TangentSpace) → ℤ_[ℓ])) :=
  TateModule.nonempty_linearEquiv_of_natCard (natCard_tateModuleLevel_chevalley k G hsurj hT hU e hMul ht hℓ)

theorem chevalley_tateModule_finrank (hsurj : Surjective q.hom.hom.left) (hT : torusAffineGroupSchemeProperty k T) (hU : smoothUnipotentAffineGroupSchemeProperty k U) (e : Limits.kernel q ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X)) (hMul : Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B) {t : ℕ} (ht : Nonempty ((Over.pullback (Spec.algebraMap k (AlgebraicClosure k))).mapGrp.obj T.obj.obj ≅ SplitTorus.groupScheme (AlgebraicClosure k) (Fin t))) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) : Module.finrank ℤ_[ℓ] (TateModule ℓ (GeomPoints k G)) = t + 2 * Module.finrank k B.TangentSpace :=
  TateModule.finrank_eq_of_natCard (natCard_tateModuleLevel_chevalley k G hsurj hT hU e hMul ht hℓ)
end Chevalley

/-! ### 6. Finite-index subgroup invariance -/
section FiniteIndex
private lemma exists_backward_hom_of_finite_quotient {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (hf : Function.Injective f) (hfin : Finite (N ⧸ f.range)) :
    ∃ (c : ℕ) (g : N →+ M), c ≠ 0 ∧ (∀ x, g (f x) = c • x) ∧ (∀ y, f (g y) = c • y) := by
  let _ := Fintype.ofFinite (N ⧸ f.range); let c := Fintype.card (N ⧸ f.range); have hmem (y : N) : c • y ∈ f.range := (QuotientAddGroup.eq_zero_iff _).mp (card_nsmul_eq_zero (x := (y : N ⧸ f.range)))
  choose gfun hg using hmem; let g : N →+ M := { toFun := gfun, map_zero' := hf (by simp [hg]), map_add' := fun _ _ ↦ hf (by simp [hg, smul_add]) }
  exact ⟨c, g, Fintype.card_pos.ne', fun x ↦ hf (by dsimp [g]; rw [hg, map_nsmul]), hg⟩

theorem padic_tateModule_equiv_of_finite_quotient {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (hf : Function.Injective f) (hfin : Finite (N ⧸ f.range)) (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ M ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ N) := by
  obtain ⟨c, g, hc, hgf, hfg⟩ := exists_backward_hom_of_finite_quotient f hf hfin; let F := TateModule.mapLinearMap (p := ℓ) f; let G := TateModule.mapLinearMap (p := ℓ) g
  have hGF : G ∘ₗ F = (c : ℤ_[ℓ]) • LinearMap.id := by ext x n; simp [F, G, hgf, Nat.cast_smul_eq_nsmul]
  have hFG : F ∘ₗ G = (c : ℤ_[ℓ]) • LinearMap.id := by ext y n; simp [F, G, hfg, Nat.cast_smul_eq_nsmul]
  have hcQ : (c : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hc; refine ⟨LinearEquiv.ofLinearMap (F.baseChange ℚ_[ℓ]) ((c : ℚ_[ℓ])⁻¹ • G.baseChange ℚ_[ℓ]) ?_ ?_⟩
  · rw [LinearMap.comp_smul, ← LinearMap.baseChange_comp, hFG, LinearMap.baseChange_smul, LinearMap.baseChange_id, ← IsScalarTower.algebraMap_smul ℚ_[ℓ] (c : ℤ_[ℓ]), map_natCast, smul_smul, inv_mul_cancel₀ hcQ, one_smul]
  · rw [LinearMap.smul_comp, ← LinearMap.baseChange_comp, hGF, LinearMap.baseChange_smul, LinearMap.baseChange_id, ← IsScalarTower.algebraMap_smul ℚ_[ℓ] (c : ℤ_[ℓ]), map_natCast, smul_smul, inv_mul_cancel₀ hcQ, one_smul]

theorem finrank_tateModule_eq_of_finite_quotient {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (hf : Function.Injective f) (hfin : Finite (N ⧸ f.range)) (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℤ_[ℓ] (TateModule ℓ M) = Module.finrank ℤ_[ℓ] (TateModule ℓ N) := by
  obtain ⟨c, g, hc, _, hfg⟩ := exists_backward_hom_of_finite_quotient f hf hfin; let F := TateModule.mapLinearMap (p := ℓ) f; let G := TateModule.mapLinearMap (p := ℓ) g
  have hGinj : Function.Injective G := fun y₁ y₂ hy ↦ by
    have hFG (y : TateModule ℓ N) : F (G y) = (c : ℤ_[ℓ]) • y := TateModule.ext fun n ↦ Subtype.ext (by simp [F, G, hfg, Nat.cast_smul_eq_nsmul])
    have h1 : (c : ℤ_[ℓ]) • (y₁ - y₂) = 0 := by rw [smul_sub, ← hFG y₁, ← hFG y₂, hy, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hc))
  have hrank := le_antisymm (F.lift_rank_le_of_injective (TateModule.mapLinearMap_injective hf)) (G.lift_rank_le_of_injective hGinj)
  rw [Module.finrank, Module.finrank]; simpa only [Cardinal.toNat_lift] using congrArg Cardinal.toNat hrank
end FiniteIndex
end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
