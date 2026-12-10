module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Borel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Normal
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.DiagonalTorus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.SmoothConnected
import TauCeti.Algebra.Coalgebra.Comodule.Abelian

/-!
# `GL₂`, upper-triangular Borel `B`, torus `T`, unipotent radical `U`, and core comodules

Specializes TauCeti's `GeneralLinear` and `UpperTriangular` group schemes to `GL₂` over any
commutative ring `R` (esp. `ℤ` and `𝔽_p`), exports smoothness/flatness of `O(GL₂)` and `O(B)`,
defines weight characters `χ(a, b)` and twist characters `χ(j, -j)`, and packages `std`, `std∨`,
`Ad = std ⊗ std∨`, and the `B`-module `𝒱 = std|_B ⊗ χ(-1, 0)` (BS2 §7.4–§7.5).
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- Coordinate Hopf algebra `O(GL₂)` over `R`. -/
noncomputable abbrev OGL2 : _root_.CommHopfAlgCat.{u} R :=
  TauCeti.GeneralLinear.coordinateHopfAlgebra R 2

/-- Coordinate Hopf algebra `O(B)` of the upper-triangular Borel of `GL₂`. -/
noncomputable abbrev OB : _root_.CommHopfAlgCat.{u} R :=
  TauCeti.GeneralLinear.Borel.coordinateHopfAlgebra R

/-- Coordinate Hopf algebra `O(T)` of the diagonal torus of `GL₂`. -/
noncomputable abbrev OT : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)))

/-- Coordinate Hopf algebra `O(U)` of the unipotent radical of `B`. -/
noncomputable abbrev OU : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.quotient (OB R)
    (TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R
      TauCeti.GeneralLinear.Borel.weights)

/-- Restriction `O(GL₂) ⟶ O(B)`. -/
noncomputable abbrev gl2ToB : OGL2 R ⟶ OB R :=
  TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2

/-- Restriction `O(B) ⟶ O(T)`. -/
noncomputable abbrev bToT : OB R ⟶ OT R :=
  TauCeti.GeneralLinear.UpperTriangular.diagonalTorusCoordinateMap R 2

/-- Restriction `O(B) ⟶ O(U)`. -/
noncomputable abbrev bToU : OB R ⟶ OU R :=
  _root_.CommHopfAlgCat.mkQuotient (OB R)
    (TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R
      TauCeti.GeneralLinear.Borel.weights)

instance instSmooth_OGL2 : Algebra.Smooth R (OGL2 R) :=
  TauCeti.GeneralLinear.instSmoothCoordinateHopfAlgebra R 2

instance instFlat_OGL2 : Module.Flat R (OGL2 R) := Algebra.Smooth.flat R (OGL2 R)

instance instSmooth_OB : Algebra.Smooth R (OB R) :=
  (TauCeti.smoothCommHopfAlgProperty_iff _).mp
    (TauCeti.GeneralLinear.UpperTriangular.smoothCommHopfAlgProperty_coordinateHopfAlgebra 2 R)

instance instFlat_OB : Module.Flat R (OB R) := Algebra.Smooth.flat R (OB R)

instance instFlat_OT : Module.Flat R (OT R) := by
  change Module.Flat R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)))
  infer_instance

/-- Upper-triangular `B` is a Borel subgroup of `GL₂` over every commutative ring. -/
theorem isBorelOver_B :
    TauCeti.HopfIdeal.IsBorelOver R (OGL2 R) (TauCeti.GeneralLinear.Borel.definingHopfIdeal R) :=
  TauCeti.GeneralLinear.UpperTriangular.isBorelOver_definingHopfIdeal R 2

/-- The `(i, j)` generic matrix entry in `O(GL₂)`. -/
noncomputable def matEntry (i j : Fin 2) : OGL2 R :=
  TauCeti.GeneralLinear.genericMatrix R 2 i j

/-- The `(i, j)` matrix entry restricted to `O(B)`. -/
noncomputable def borelEntry (i j : Fin 2) : OB R :=
  (gl2ToB R).hom (matEntry R i j)

/-- The lower-left entry `X₁₀` vanishes in `O(B)`. -/
lemma borelEntry_one_zero : borelEntry R 1 0 = 0 := by
  rw [borelEntry, matEntry, TauCeti.GeneralLinear.genericMatrix_apply,
    gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]
  have hmem :
      TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2
        (TauCeti.GeneralLinear.coordinateRingMap R 2 (MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)))) ∈
      (TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal R 2) := by
    rw [← TauCeti.HopfIdeal.mem_toIdeal,
      TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
    exact Ideal.subset_span
      ((TauCeti.GeneralLinear.UpperTriangular.mem_definingRelationSet_iff R 2 _).mpr
        ⟨1, 0, by decide, rfl⟩)
  exact (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff _ _ _).mpr hmem

/-- The diagonal entries of the generic matrix are group-like in `O(B)`. -/
theorem isGroupLike_borelEntry_diag (i : Fin 2) : IsGroupLikeElem R (borelEntry R i i) := by
  constructor
  · have hcounit := congrFun (congrFun (TauCeti.GeneralLinear.map_counit_genericMatrix R 2) i) i
    simp only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply_eq] at hcounit
    have hmap : Coalgebra.counit (R := R) (borelEntry R i i) =
        Coalgebra.counit (R := R) (matEntry R i i) := by simp [borelEntry]
    rw [hmap, matEntry, hcounit]
  · have hcomul := congrFun (congrFun (TauCeti.GeneralLinear.map_comul_genericMatrix R 2) i) i
    simp only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one] at hcomul
    have hmap : Coalgebra.comul (R := R) (borelEntry R i i) =
        TensorProduct.map (gl2ToB R).hom.toLinearMap (gl2ToB R).hom.toLinearMap
          (Coalgebra.comul (R := R) (matEntry R i i)) :=
      (LinearMap.congr_fun (gl2ToB R).hom.toCoalgHom.map_comp_comul (matEntry R i i)).symm
    rw [hmap, matEntry, hcomul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    fin_cases i
    · have h10 : borelEntry R 1 0 = 0 := borelEntry_one_zero R
      simp only [Fin.zero_eta, Fin.isValue] at h10 ⊢
      change borelEntry R 0 0 ⊗ₜ[R] borelEntry R 0 0 +
          borelEntry R 0 1 ⊗ₜ[R] borelEntry R 1 0 = _
      rw [h10, TensorProduct.tmul_zero, add_zero]
    · have h10 : borelEntry R 1 0 = 0 := borelEntry_one_zero R
      simp only [Fin.mk_one, Fin.isValue] at h10 ⊢
      change borelEntry R 1 0 ⊗ₜ[R] borelEntry R 0 1 +
          borelEntry R 1 1 ⊗ₜ[R] borelEntry R 1 1 = _
      rw [h10, TensorProduct.zero_tmul, zero_add]

/-- The `i`-th diagonal character `x_{ii}` in `GroupLike R (OB R)`. -/
noncomputable def borelDiagGroupLike (i : Fin 2) : GroupLike R (OB R) :=
  ⟨borelEntry R i i, isGroupLike_borelEntry_diag R i⟩

/-- Weight character `χ(a, b) = x₀₀^a x₁₁^b` on `B`. -/
noncomputable def weightChar (a b : ℤ) : GroupLike R (OB R) :=
  (borelDiagGroupLike R 0) ^ a * (borelDiagGroupLike R 1) ^ b

/-- Twist character `χ(j, -j) = (x₀₀ / x₁₁)^j`, matching `ℤ(j)` in BS2 §7.4. -/
noncomputable def twistChar (j : ℤ) : GroupLike R (OB R) := weightChar R j (-j)

/-- Determinant character of `GL₂`. -/
noncomputable abbrev detGroupLike : GroupLike R (OGL2 R) :=
  TauCeti.GeneralLinear.determinantGroupLike R 2

lemma weightChar_zero : weightChar R 0 0 = 1 := by simp [weightChar]

lemma weightChar_add (a₁ b₁ a₂ b₂ : ℤ) :
    weightChar R (a₁ + a₂) (b₁ + b₂) = weightChar R a₁ b₁ * weightChar R a₂ b₂ := by
  simp only [weightChar, zpow_add]; ac_rfl

lemma twistChar_zero : twistChar R 0 = 1 := by simp [twistChar, weightChar_zero]

lemma twistChar_add (j₁ j₂ : ℤ) :
    twistChar R (j₁ + j₂) = twistChar R j₁ * twistChar R j₂ := by
  simp only [twistChar, neg_add, weightChar_add]

/-- Restricting `det` to `B` gives `χ(1, 1) = x₀₀ x₁₁`. -/
lemma map_detGroupLike_gl2ToB :
    (gl2ToB R).hom (detGroupLike R : OGL2 R) = (weightChar R 1 1 : OB R) := by
  rw [detGroupLike, ← TauCeti.GeneralLinear.det_genericMatrix, Matrix.det_fin_two]
  change (gl2ToB R).hom (matEntry R 0 0 * matEntry R 1 1 - matEntry R 0 1 * matEntry R 1 0) = _
  rw [map_sub, map_mul, map_mul]
  change borelEntry R 0 0 * borelEntry R 1 1 - borelEntry R 0 1 * borelEntry R 1 0 = _
  rw [borelEntry_one_zero, mul_zero, sub_zero]
  simp [weightChar, borelDiagGroupLike]

/-- Category of rational `GL₂`-modules over `R`. -/
abbrev GL2Mod : Type (u + 1) := TauCeti.ComoduleCat.{u, u, u} R (OGL2 R)

/-- Category of rational `B`-modules over `R`. -/
abbrev BMod : Type (u + 1) := TauCeti.ComoduleCat.{u, u, u} R (OB R)

/-- Underlying `R`-linear map of a `GL₂`-module morphism (avoids `ℤ`-module diamonds). -/
def toGL2LinearMap {V W : GL2Mod R} (f : V ⟶ W) : V →ₗ[R] W := f.toLinearMap

/-- Underlying `R`-linear map of a `B`-module morphism (avoids `ℤ`-module diamonds). -/
def toBLinearMap {M N : BMod R} (f : M ⟶ N) : M →ₗ[R] N := f.toLinearMap

/-- Restriction functor `Res_B^{GL₂} : GL2Mod R ⥤ BMod R`. -/
noncomputable abbrev resB : GL2Mod R ⥤ BMod R :=
  TauCeti.ComoduleCat.corestrict (gl2ToB R).hom.toCoalgHom

/-- Tensor product of rational `GL₂`-modules. -/
noncomputable def tensorGL2 (V W : GL2Mod R) : GL2Mod R :=
  letI : TauCeti.Comodule R (OGL2 R) (V ⊗[R] W) := TauCeti.Comodule.tensor R (OGL2 R) V W
  TauCeti.ComoduleCat.of R (OGL2 R) (V ⊗[R] W)

/-- Tensor product of rational `B`-modules. -/
noncomputable def tensorB (M N : BMod R) : BMod R :=
  letI : TauCeti.Comodule R (OB R) (M ⊗[R] N) := TauCeti.Comodule.tensor R (OB R) M N
  TauCeti.ComoduleCat.of R (OB R) (M ⊗[R] N)

/-- Trivial rank-1 `GL₂`-module. -/
noncomputable def trivialGL2 : GL2Mod R :=
  letI : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.trivial (R := R) (C := OGL2 R) (M := R)
  TauCeti.ComoduleCat.of R (OGL2 R) R

/-- Trivial rank-1 `B`-module. -/
noncomputable def trivialB : BMod R :=
  letI : TauCeti.Comodule R (OB R) R := TauCeti.Comodule.trivial (R := R) (C := OB R) (M := R)
  TauCeti.ComoduleCat.of R (OB R) R

/-- Rank-1 `B`-module `R_{χ(a, b)}`. -/
noncomputable def charModule (a b : ℤ) : BMod R :=
  letI : TauCeti.Comodule R (OB R) R := TauCeti.Comodule.groupLike (weightChar R a b)
  TauCeti.ComoduleCat.of R (OB R) R

/-- Rank-1 `GL₂`-module `det^m`. -/
noncomputable def detPowModule (m : ℤ) : GL2Mod R :=
  letI : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.groupLike ((detGroupLike R) ^ m)
  TauCeti.ComoduleCat.of R (OGL2 R) R

/-- The `B`-module twist `V(j) := V|_B ⊗ R_{χ(j, -j)}` (BS2 §7.4). -/
noncomputable def twistBModule (V : GL2Mod R) (j : ℤ) : BMod R :=
  tensorB R ((resB R).obj V) (charModule R j (-j))

/-- Functoriality of `V ↦ V(j)` on `GL₂`-module morphisms. -/
noncomputable def twistBModuleMap {V W : GL2Mod R} (f : V ⟶ W) (j : ℤ) :
    twistBModule R V j ⟶ twistBModule R W j :=
  letI : TauCeti.Comodule R (OB R) (((resB R).obj V) ⊗[R] (charModule R j (-j))) :=
    (twistBModule R V j).instComodule
  letI : TauCeti.Comodule R (OB R) (((resB R).obj W) ⊗[R] (charModule R j (-j))) :=
    (twistBModule R W j).instComodule
  TauCeti.Comodule.Hom.tensorMap ((resB R).map f) (𝟙 (charModule R j (-j)))

abbrev Std : Type u := Fin 2 → R

@[instance_reducible]
noncomputable def stdComodule : TauCeti.Comodule R (OGL2 R) (Std R) :=
  TauCeti.GeneralLinear.standardComodule R 2

noncomputable def stdObj : GL2Mod R :=
  letI := stdComodule R; TauCeti.ComoduleCat.of R (OGL2 R) (Std R)

abbrev StdDual : Type u := Module.Dual R (Std R)

@[instance_reducible]
noncomputable def stdDualComodule : TauCeti.Comodule R (OGL2 R) (StdDual R) :=
  letI := stdComodule R; TauCeti.Comodule.dual R (OGL2 R) (Std R)

noncomputable def stdDualObj : GL2Mod R :=
  letI := stdDualComodule R; TauCeti.ComoduleCat.of R (OGL2 R) (StdDual R)

/-- Adjoint representation `Ad = std ⊗ std∨`. -/
noncomputable def adObj : GL2Mod R := tensorGL2 R (stdObj R) (stdDualObj R)

/-- The rank-2 `B`-module `𝒱 = std|_B ⊗ χ(-1, 0)` (BS2 §7.5). -/
noncomputable def stdBTwist : BMod R :=
  tensorB R ((resB R).obj (stdObj R)) (charModule R (-1) 0)

/-- The dual `B`-module `𝒱∨ = std∨|_B ⊗ χ(1, 0)`. -/
noncomputable def stdBTwistDual : BMod R :=
  tensorB R ((resB R).obj (stdDualObj R)) (charModule R 1 0)

private lemma weightChar_mul_eq (a₁ b₁ a₂ b₂ : ℤ) : (weightChar R a₁ b₁ : OB R) * (weightChar R a₂ b₂ : OB R) = (weightChar R (a₁ + a₂) (b₁ + b₂) : OB R) := by
  change ((weightChar R a₁ b₁ * weightChar R a₂ b₂ : GroupLike R (OB R)) : OB R) = _; rw [← weightChar_add]

private lemma coact_tensorB_tmul {M N : BMod R} (m : M) (n : N) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := tensorB R M N) (m ⊗ₜ[R] n) = TauCeti.Comodule.tensorCombine (R := R) (C := OB R) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OB R) (M := N) n) :=
  (LinearMap.congr_fun (TauCeti.Comodule.tensor_coact (R := R) (C := OB R) (M := M) (N := N)) (m ⊗ₜ[R] n)).trans (TauCeti.Comodule.tensorCoact_tmul m n)

private lemma coact_resB_std (j : Fin 2) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (stdObj R)) (Pi.single j (1 : R)) = (Pi.single 0 (1 : R) : (resB R).obj (stdObj R)) ⊗ₜ[R] borelEntry R 0 j + (Pi.single 1 (1 : R) : (resB R).obj (stdObj R)) ⊗ₜ[R] borelEntry R 1 j := by
  let _ := stdComodule R; refine (TauCeti.Comodule.corestrict_coact_apply (M := Std R) (gl2ToB R).hom.toCoalgHom (Pi.single j 1)).trans ?_
  rw [TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun]; simp only [Fin.sum_univ_two, borelEntry, matEntry, TauCeti.GeneralLinear.genericMatrix_apply]; rfl

private lemma tensorCombine_twist_cancel {A B : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] {g h : GroupLike R (OB R)} (hgh : (g : OB R) * (h : OB R) = 1) (r₁ r₂ : R) (x : A ⊗[R] OB R) (y : B ⊗[R] OB R) :
    TensorProduct.map (TensorProduct.congr (TensorProduct.rid R A) (TensorProduct.rid R B)).toLinearMap LinearMap.id (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
      (TauCeti.Comodule.tensorCombine (R := R) (C := OB R) (x ⊗ₜ[R] (r₁ ⊗ₜ[R] (g : OB R))) ⊗ₜ[R] TauCeti.Comodule.tensorCombine (R := R) (C := OB R) (y ⊗ₜ[R] (r₂ ⊗ₜ[R] (h : OB R))))) = (r₁ * r₂) • TauCeti.Comodule.tensorCombine (R := R) (C := OB R) (x ⊗ₜ[R] y) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx₁ hx₂ => simp only [TensorProduct.add_tmul, LinearMap.map_add, TensorProduct.smul_add, hx₁, hx₂]
  | tmul a c => induction y using TensorProduct.inductionOn with
    | add _ _ hy₁ hy₂ => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, LinearMap.map_add, TensorProduct.smul_add, hy₁, hy₂]
    | tmul b d => simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]; rw [mul_mul_mul_comm, hgh, mul_one, mul_comm r₁ r₂]

/-- `std∨ ≅ std ⊗ det⁻¹` as `GL₂`-modules. -/
theorem stdDualObj_iso_std_tensor_detInv : Nonempty (stdDualObj R ≅ tensorGL2 R (stdObj R) (detPowModule R (-1))) := by
  let b := Pi.basisFun R (Fin 2)
  let symp : Std R →ₗ[R] StdDual R := LinearMap.mk₂ R (fun v w => v 0 * w 1 - v 1 * w 0) (fun _ _ _ => by simp only [Pi.add_apply]; ring) (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring) (fun _ _ _ => by simp only [Pi.add_apply]; ring) (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let invSymp : StdDual R →ₗ[R] Std R := { toFun φ := ![φ (b 1), -φ (b 0)], map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm], map_smul' _ _ := by ext i; fin_cases i <;> simp }
  let e0 : Std R ≃ₗ[R] StdDual R := LinearEquiv.ofLinearMap symp invSymp
    (LinearMap.ext fun φ => LinearMap.ext fun w => by
      have hw : w = w 0 • b 0 + w 1 • b 1 := by ext i; fin_cases i <;> simp [b]
      conv_rhs => rw [hw]
      simp only [map_add, map_smul, smul_eq_mul, symp, invSymp, LinearMap.comp_apply, LinearMap.mk₂_apply]; simp [b]; ring)
    (LinearMap.ext fun v => by ext i; fin_cases i <;> simp [symp, invSymp, b])
  let eRaw : Std R ⊗[R] R ≃ₗ[R] StdDual R := (TensorProduct.rid R (Std R)).trans e0
  let _ := stdComodule R; let _ : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.groupLike ((detGroupLike R) ^ (-1 : ℤ)); let _ := TauCeti.Comodule.tensor R (OGL2 R) (Std R) R
  have hraw : TensorProduct.map eRaw.toLinearMap LinearMap.id ∘ₗ TauCeti.Comodule.tensorCoact (R := R) (C := OGL2 R) (M := Std R) (N := R) = TauCeti.Comodule.dualCoact (R := R) (H := OGL2 R) (M := Std R) ∘ₗ eRaw.toLinearMap := by
    refine TensorProduct.ext' fun v r => ?_; have hv : v = v 0 • b 0 + v 1 • b 1 := by ext i; fin_cases i <;> simp [b]
    have hb (j : Fin 2) : (TensorProduct.map eRaw.toLinearMap LinearMap.id) (TauCeti.Comodule.tensorCoact (R := R) (C := OGL2 R) (M := Std R) (N := R) (b j ⊗ₜ[R] 1)) = TauCeti.Comodule.dualCoact (R := R) (H := OGL2 R) (M := Std R) (eRaw (b j ⊗ₜ[R] 1)) := by
      have h1 : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := Std R) (b j) = ∑ i : Fin 2, b i ⊗ₜ[R] matEntry R i j := by
        rw [TauCeti.GeneralLinear.standardComodule_coact, Pi.basisFun_apply, TauCeti.GeneralLinear.standardCoact_apply_basisFun]; simp only [← TauCeti.GeneralLinear.genericMatrix_apply, ← Pi.basisFun_apply]; rfl
      have hL : TauCeti.Comodule.tensorCoact (R := R) (C := OGL2 R) (M := Std R) (N := R) (b j ⊗ₜ[R] 1) = ∑ i : Fin 2, (b i ⊗ₜ[R] (1 : R)) ⊗ₜ[R] (matEntry R i j * ((detGroupLike R ^ (-1 : ℤ) : GroupLike R (OGL2 R)) : OGL2 R)) := by
        rw [TauCeti.Comodule.tensorCoact_tmul, h1, TauCeti.Comodule.groupLike_coact_apply, TensorProduct.sum_tmul, map_sum]; exact Finset.sum_congr rfl fun i _ => TauCeti.Comodule.tensorCombine_tmul_tmul _ _ _ _
      have he (i : Fin 2) : (eRaw : Std R ⊗[R] R →ₗ[R] StdDual R) (b i ⊗ₜ[R] 1) = symp (b i) := by simp [eRaw, e0]
      have hs0 : symp (b 0) = b.dualBasis 1 := b.ext fun m => by fin_cases m <;> simp [symp, b]
      have hs1 : symp (b 1) = -b.dualBasis 0 := b.ext fun m => by fin_cases m <;> simp [symp, b]
      have hmc (k : Fin 2) : TauCeti.Comodule.matrixCoefficient (R := R) (C := OGL2 R) (M := Std R) (symp (b j)) (b k) = if j = 0 then matEntry R 1 k else -(matEntry R 0 k) := by
        rw [TauCeti.Comodule.matrixCoefficient_def, TauCeti.GeneralLinear.standardComodule_coact]
        simp only [b, Pi.basisFun_apply, TauCeti.GeneralLinear.standardCoact_apply_basisFun, Fin.sum_univ_two, map_add, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, ← TauCeti.GeneralLinear.genericMatrix_apply]; fin_cases j <;> simp [symp, matEntry]
      have hant (i k : Fin 2) : HopfAlgebra.antipode R (TauCeti.GeneralLinear.genericMatrix R 2 i k) = ((detGroupLike R ^ (-1 : ℤ) : GroupLike R (OGL2 R)) : OGL2 R) * (TauCeti.GeneralLinear.genericMatrix R 2).adjugate i k := by
        have hSdet : HopfAlgebra.antipode R (detGroupLike R : OGL2 R) = ((detGroupLike R ^ (-1 : ℤ) : GroupLike R (OGL2 R)) : OGL2 R) := by rw [zpow_neg_one, GroupLike.val_inv]
        simpa [detGroupLike, hSdet] using TauCeti.GeneralLinear.antipode_genericMatrix R 2 i k
      rw [hL, show eRaw (b j ⊗ₜ[R] 1) = symp (b j) from he j, TauCeti.Comodule.dualCoact_eq_sum b (symp (b j)), map_sum]; simp only [TensorProduct.map_tmul, LinearMap.id_apply, he, hs0, hs1, hmc, Fin.sum_univ_two]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, map_neg, matEntry, hant, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg, mul_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, mul_comm] <;> ac_rfl
    rw [← mul_one r, ← smul_eq_mul, TensorProduct.tmul_smul, map_smul, map_smul, hv, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_add, map_add, map_smul, map_smul, map_smul, map_smul]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hb ⊢; rw [hb 0, hb 1]
  let e : tensorGL2 R (stdObj R) (detPowModule R (-1)) ≃ₗ[R] stdDualObj R := eRaw
  have hcoact : TensorProduct.map e.toLinearMap LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R (stdObj R) (detPowModule R (-1))) = TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := stdDualObj R) ∘ₗ e.toLinearMap :=
    LinearMap.ext fun x => (congrArg (TensorProduct.map eRaw.toLinearMap LinearMap.id) (LinearMap.congr_fun (TauCeti.Comodule.tensor_coact (R := R) (C := OGL2 R) (M := Std R) (N := R)) x)).trans ((LinearMap.congr_fun hraw x).trans (LinearMap.congr_fun TauCeti.Comodule.dual_coact (eRaw x)).symm)
  exact ⟨(TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) e hcoact).symm⟩

/-- `𝒱 ⊗ 𝒱∨ ≅ Ad|_B` as `B`-modules (BS2 §7.5). -/
theorem stdBTwist_tensor_dual_iso_ad : Nonempty (tensorB R (stdBTwist R) (stdBTwistDual R) ≅ (resB R).obj (adObj R)) := by
  let e : tensorB R (stdBTwist R) (stdBTwistDual R) ≃ₗ[R] (resB R).obj (adObj R) := TensorProduct.congr (TensorProduct.rid R (Std R)) (TensorProduct.rid R (StdDual R))
  have hmap : ∀ (v : (resB R).obj (stdObj R)) (r₁ : charModule R (-1) 0) (φ : (resB R).obj (stdDualObj R)) (r₂ : charModule R 1 0),
      TensorProduct.map e.toLinearMap LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OB R) (M := tensorB R (stdBTwist R) (stdBTwistDual R)) ((v ⊗ₜ[R] r₁) ⊗ₜ[R] (φ ⊗ₜ[R] r₂))) = TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (adObj R)) (e ((v ⊗ₜ[R] r₁) ⊗ₜ[R] (φ ⊗ₜ[R] r₂))) := by
    intro v r₁ φ r₂; let c₁ : R := r₁; let c₂ : R := r₂; let x := TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (stdObj R)) v; let y := TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (stdDualObj R)) φ
    have hL := (coact_tensorB_tmul R (M := stdBTwist R) (N := stdBTwistDual R) (v ⊗ₜ[R] r₁) (φ ⊗ₜ[R] r₂)).trans (congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)) (congrArg₂ (· ⊗ₜ[R] ·)
      ((coact_tensorB_tmul R (M := (resB R).obj (stdObj R)) (N := charModule R (-1) 0) v r₁).trans (congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)) (congrArg (x ⊗ₜ[R] ·) (TauCeti.Comodule.groupLike_coact_apply _ _))))
      ((coact_tensorB_tmul R (M := (resB R).obj (stdDualObj R)) (N := charModule R 1 0) φ r₂).trans (congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)) (congrArg (y ⊗ₜ[R] ·) (TauCeti.Comodule.groupLike_coact_apply _ _))))))
    have he : e ((v ⊗ₜ[R] r₁) ⊗ₜ[R] (φ ⊗ₜ[R] r₂)) = (c₁ * c₂) • ((v : stdObj R) ⊗ₜ[R] (φ : stdDualObj R)) := by
      change (c₁ • (v : Std R)) ⊗ₜ[R] (c₂ • (φ : StdDual R)) = (c₁ * c₂) • ((v : Std R) ⊗ₜ[R] (φ : StdDual R)); rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm c₁ c₂]
    have hR0 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (adObj R)) ((v : stdObj R) ⊗ₜ[R] (φ : stdDualObj R)) = TauCeti.Comodule.tensorCombine (R := R) (C := OB R) (x ⊗ₜ[R] y) :=
      (LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := adObj R) (gl2ToB R).hom.toCoalgHom) _).trans ((congrArg ((gl2ToB R).hom.toLinearMap.lTensor (adObj R)) ((LinearMap.congr_fun (TauCeti.Comodule.tensor_coact (R := R) (C := OGL2 R) (M := stdObj R) (N := stdDualObj R)) _).trans (TauCeti.Comodule.tensorCoact_tmul _ _))).trans
        ((LinearMap.congr_fun (TauCeti.Comodule.lTensor_comp_tensorCombine (M := stdObj R) (N := stdDualObj R) (gl2ToB R).hom.toAlgHom) _).trans (congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)) (congrArg₂ (· ⊗ₜ[R] ·)
          (LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := stdObj R) (gl2ToB R).hom.toCoalgHom) v).symm (LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := stdDualObj R) (gl2ToB R).hom.toCoalgHom) φ).symm))))
    exact (congrArg (TensorProduct.map e.toLinearMap LinearMap.id) hL).trans ((tensorCombine_twist_cancel R ((weightChar_mul_eq R (-1) 0 1 0).trans (by simp [weightChar_zero])) c₁ c₂ x y).trans
      ((congrArg ((c₁ * c₂) • ·) hR0.symm).trans ((LinearMap.map_smul (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (adObj R))) (c₁ * c₂) _).symm.trans (congrArg (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (adObj R))) he.symm))))
  exact ⟨TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) e (TensorProduct.ext_fourfold' hmap)⟩

/-- `𝒱` sits in a short exact sequence `0 → R → 𝒱 → R_{χ(-1, 1)} → 0` of `B`-modules. -/
theorem exists_shortExact_stdBTwist : ∃ (f : trivialB R ⟶ stdBTwist R) (g : stdBTwist R ⟶ charModule R (-1) 1) (h : f ≫ g = 0), (ShortComplex.mk f g h).ShortExact := by
  let b0 : (resB R).obj (stdObj R) := Pi.single 0 (1 : R); let b1 : (resB R).obj (stdObj R) := Pi.single 1 (1 : R)
  have hb00 : borelEntry R 0 0 * (weightChar R (-1) 0 : OB R) = 1 := (congrArg (· * (weightChar R (-1) 0 : OB R)) (by simp [weightChar, borelDiagGroupLike] : borelEntry R 0 0 = (weightChar R 1 0 : OB R))).trans ((weightChar_mul_eq R 1 0 (-1) 0).trans (by simp [weightChar_zero]))
  have hb11 : borelEntry R 1 1 * (weightChar R (-1) 0 : OB R) = (weightChar R (-1) 1 : OB R) := (congrArg (· * (weightChar R (-1) 0 : OB R)) (by simp [weightChar, borelDiagGroupLike] : borelEntry R 1 1 = (weightChar R 0 1 : OB R))).trans ((weightChar_mul_eq R 0 1 (-1) 0).trans (by simp))
  have hco0 (s : charModule R (-1) 0) : TauCeti.Comodule.coact (R := R) (C := OB R) (M := stdBTwist R) (b0 ⊗ₜ[R] s) = (b0 ⊗ₜ[R] s) ⊗ₜ[R] (1 : OB R) :=
    (coact_tensorB_tmul R (M := (resB R).obj (stdObj R)) (N := charModule R (-1) 0) b0 s).trans ((congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R))
      (congrArg₂ (· ⊗ₜ[R] ·) ((coact_resB_std R 0).trans (by rw [borelEntry_one_zero, TensorProduct.tmul_zero, add_zero]; rfl)) (TauCeti.Comodule.groupLike_coact_apply (weightChar R (-1) 0) s))).trans ((TauCeti.Comodule.tensorCombine_tmul_tmul _ _ _ _).trans (congrArg (_ ⊗ₜ[R] ·) hb00)))
  let fLin : trivialB R →ₗ[R] stdBTwist R := (TensorProduct.mk R ((resB R).obj (stdObj R)) (charModule R (-1) 0)) b0
  let f : trivialB R ⟶ stdBTwist R := { toLinearMap := fLin, map_coact := LinearMap.ext fun r =>
    (congrArg (TensorProduct.map fLin LinearMap.id) (LinearMap.congr_fun (TauCeti.Comodule.trivial_coact (R := R) (C := OB R) (M := R)) r)).trans ((TensorProduct.map_tmul fLin LinearMap.id r 1).trans (hco0 (r : R)).symm) }
  let gLin : stdBTwist R →ₗ[R] charModule R (-1) 1 := (LinearMap.proj (R := R) (1 : Fin 2)).comp (TensorProduct.rid R (Std R)).toLinearMap
  have hg0 (s : charModule R (-1) 0) : gLin (b0 ⊗ₜ[R] s) = 0 := by let s' : R := s; change LinearMap.proj (R := R) (1 : Fin 2) ((TensorProduct.rid R (Std R)) ((Pi.single 0 (1 : R) : Std R) ⊗ₜ[R] s')) = 0; simp
  have hg1 (s : charModule R (-1) 0) : gLin (b1 ⊗ₜ[R] s) = s := by let s' : R := s; change LinearMap.proj (R := R) (1 : Fin 2) ((TensorProduct.rid R (Std R)) ((Pi.single 1 (1 : R) : Std R) ⊗ₜ[R] s')) = s'; simp
  have g_coact : ∀ (v : (resB R).obj (stdObj R)) (r : charModule R (-1) 0), TensorProduct.map gLin LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OB R) (M := stdBTwist R) (v ⊗ₜ[R] r)) = TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R (-1) 1) (gLin (v ⊗ₜ[R] r)) := by
    intro v r; let v' : Std R := v; let r' : R := r; let o1 : charModule R (-1) 0 := (1 : R); let z0 : stdBTwist R := b0 ⊗ₜ[R] o1; let z1 : stdBTwist R := b1 ⊗ₜ[R] o1
    let lhs := (TensorProduct.map gLin LinearMap.id).comp (TauCeti.Comodule.coact (R := R) (C := OB R) (M := stdBTwist R)); let rhs := (TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R (-1) 1)).comp gLin
    have hv : v = v' 0 • b0 + v' 1 • b1 := show v' = v' 0 • (Pi.single 0 (1 : R) : Std R) + v' 1 • (Pi.single 1 (1 : R) : Std R) by ext i; fin_cases i <;> simp
    have hr : r = r' • o1 := (smul_eq_mul r' (1 : R)).trans (mul_one r') |>.symm
    have h0 : lhs z0 = rhs z0 := (congrArg (TensorProduct.map gLin LinearMap.id) (hco0 o1)).trans ((TensorProduct.map_tmul gLin LinearMap.id z0 (1 : OB R)).trans (by rw [show gLin z0 = 0 from hg0 o1, TensorProduct.zero_tmul]; dsimp only [rhs, LinearMap.comp_apply]; rw [show gLin z0 = 0 from hg0 o1, map_zero]))
    have h1 : lhs z1 = rhs z1 := by
      have hcoB1 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (stdObj R)) b1 = b0 ⊗ₜ[R] borelEntry R 0 1 + b1 ⊗ₜ[R] borelEntry R 1 1 := coact_resB_std R 1
      have hL : TauCeti.Comodule.coact (R := R) (C := OB R) (M := stdBTwist R) z1 = z0 ⊗ₜ[R] (borelEntry R 0 1 * (weightChar R (-1) 0 : OB R)) + z1 ⊗ₜ[R] (weightChar R (-1) 1 : OB R) :=
        (coact_tensorB_tmul R (M := (resB R).obj (stdObj R)) (N := charModule R (-1) 0) b1 o1).trans ((congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)) (congrArg₂ (· ⊗ₜ[R] ·) hcoB1 (TauCeti.Comodule.groupLike_coact_apply (weightChar R (-1) 0) o1))).trans
          (by rw [TensorProduct.add_tmul, map_add, TauCeti.Comodule.tensorCombine_tmul_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul, hb11]; rfl))
      exact (congrArg (TensorProduct.map gLin LinearMap.id) hL).trans ((LinearMap.map_add (TensorProduct.map gLin LinearMap.id) (z0 ⊗ₜ[R] _) (z1 ⊗ₜ[R] _)).trans ((congrArg₂ (· + ·) ((TensorProduct.map_tmul gLin LinearMap.id z0 _).trans (by rw [show gLin z0 = 0 from hg0 o1, TensorProduct.zero_tmul]))
        ((TensorProduct.map_tmul gLin LinearMap.id z1 _).trans (by rw [LinearMap.id_apply]))).trans ((zero_add _).trans (TauCeti.Comodule.groupLike_coact_apply (weightChar R (-1) 1) (gLin z1)).symm)))
    have hsplit : (v ⊗ₜ[R] r : stdBTwist R) = (r' * v' 0) • z0 + (r' * v' 1) • z1 := by
      change v ⊗ₜ[R] r = (r' * v' 0) • (b0 ⊗ₜ[R] o1) + (r' * v' 1) • (b1 ⊗ₜ[R] o1); rw [hv, hr, TensorProduct.tmul_smul, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_add, smul_smul, smul_smul]
    refine (congrArg lhs hsplit).trans (Eq.trans ?_ (congrArg rhs hsplit.symm)); simp only [map_add, map_smul, h0, h1]
  let g : stdBTwist R ⟶ charModule R (-1) 1 := { toLinearMap := gLin, map_coact := TensorProduct.ext' g_coact }
  have hfg : f ≫ g = 0 := by ext r; exact hg0 (r : R)
  refine ⟨f, g, hfg, TauCeti.ComoduleCat.shortComplex_shortExact (ShortComplex.mk f g hfg) ?_ ?_ ?_⟩
  · intro x; let x0 : Std R ⊗[R] R := x; let v : Std R := TensorProduct.rid R (Std R) x0; have hx : x0 = v ⊗ₜ[R] (1 : R) := ((TensorProduct.rid R (Std R)).symm_apply_apply x0).symm
    refine ⟨fun hgx => ⟨v 0, ?_⟩, fun ⟨r, hr⟩ => by rw [← hr]; exact hg0 _⟩
    have hv1 : v 1 = 0 := hgx; have hv0 : v = v 0 • (Pi.single 0 (1 : R) : Std R) := by ext i; fin_cases i <;> simp [hv1]
    change (Pi.single 0 (1 : R) : Std R) ⊗ₜ[R] v 0 = x0; conv_rhs => rw [hx, hv0, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  · intro r₁ r₂ hr; let p0 : stdBTwist R →ₗ[R] R := (LinearMap.proj (R := R) (0 : Fin 2)).comp (TensorProduct.rid R (Std R)).toLinearMap
    have hp0 (s : R) : p0 (f s) = s := by change LinearMap.proj (R := R) (0 : Fin 2) ((TensorProduct.rid R (Std R)) ((Pi.single 0 (1 : R) : Std R) ⊗ₜ[R] s)) = s; simp
    exact (hp0 r₁).symm.trans ((congrArg p0 hr).trans (hp0 r₂))
  · intro r; exact ⟨b1 ⊗ₜ[R] (r : charModule R (-1) 0), hg1 _⟩

end RationalGL2
