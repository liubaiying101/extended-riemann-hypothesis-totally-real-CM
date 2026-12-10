module

public import Lib.BrumerStark.DyadicRibet.RelationMatrixDefs
public import Lib.General.Groups.RationalGL2.RPolyDef
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper 1 for `FormalMatrices`: Parameterized Formal Elements & Borel Coaction Setup

Defines the formal polynomial ring `hRPoly sh R₀`, matrix generators, ideals `hIdealJ' ⊆ hIdealJ`
parameterized over an arbitrary base ring `(R₀ : Type) [CommRing R₀]` and tuples `(nu, coeff, x)`,
together with the Borel coaction ring homomorphism `coactHom` and conjugation `conjEnd`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

section FormalElements

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (nu : Fin sh.r → R₀)
variable (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)

/-- Generic formal polynomial ring `R₀[M₂ʳ] / (b_τ : τ ∈ B₀)`. -/
abbrev hRPoly : Type := RationalGL2.rPolyRing R₀ sh.r sh.B0

/-- Embedding of `R₀` into `hRPoly`, and formal generators `ν, C, x, a, b, c, d, ρ, b'`. -/
def hOfR0 : R₀ →ₐ[R₀] hRPoly sh R₀ := Algebra.ofId R₀ (hRPoly sh R₀)
def hFNu (i : Fin sh.r) : hRPoly sh R₀ := hOfR0 sh R₀ (nu i)
def hFCoeff (u : Fin (sh.k + sh.s)) (l : Fin sh.r) : hRPoly sh R₀ :=
  hOfR0 sh R₀ (coeff u l)
def hFX (p : (v : Fin sh.s) × Fin (sh.m v)) : hRPoly sh R₀ := hOfR0 sh R₀ (x p)
def hFA (i : Fin sh.r) : hRPoly sh R₀ := RationalGL2.rPolyMk R₀ sh.B0 (RationalGL2.matA _ i)
def hFB (i : Fin sh.r) : hRPoly sh R₀ := RationalGL2.rPolyMk R₀ sh.B0 (RationalGL2.matB _ i)
def hFC (i : Fin sh.r) : hRPoly sh R₀ := RationalGL2.rPolyMk R₀ sh.B0 (RationalGL2.matC _ i)
def hFD (i : Fin sh.r) : hRPoly sh R₀ := RationalGL2.rPolyMk R₀ sh.B0 (RationalGL2.matD _ i)
def hFRho (i : Fin sh.r) : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀) :=
  (RationalGL2.coordMat R₀ i).map (RationalGL2.rPolyMk R₀ sh.B0)
def hFB' (p : (v : Fin sh.s) × Fin (sh.m v)) : hRPoly sh R₀ :=
  hFX sh R₀ x p - hFA sh R₀ (sh.colL p)

/-- Formal relation matrix `D_form ∈ M_{r+s}(R_poly)`. -/
def hMatDForm : Matrix sh.ColIdx sh.ColIdx (hRPoly sh R₀) :=
  open Classical in
  Matrix.of fun rIdx cIdx ↦
    match sh.rowColEquiv.symm rIdx with
    | Sum.inl u => match cIdx with | Sum.inl l => hFCoeff sh R₀ coeff u l | Sum.inr _ => 0
    | Sum.inr (Sum.inl τ) =>
      match cIdx with | Sum.inl l => if l = sh.colB0 τ then 1 else 0 | Sum.inr _ => 0
    | Sum.inr (Sum.inr p) =>
      match cIdx with
      | Sum.inl l => if l = sh.colL p then 1 else 0
      | Sum.inr v => if v = p.1 then hFNu sh R₀ nu (sh.colL p) else 0

/-- Formal deformed matrix `D'_form ∈ M_{r+s}(R_poly)`. -/
def hMatD'Form : Matrix sh.ColIdx sh.ColIdx (hRPoly sh R₀) :=
  open Classical in
  Matrix.of fun rIdx cIdx ↦
    match sh.rowColEquiv.symm rIdx with
    | Sum.inl u =>
      match cIdx with
      | Sum.inl l =>
        match sh.rowKind u with
        | none => hFCoeff sh R₀ coeff u l
        | some (i, j) =>
          hFCoeff sh R₀ coeff u l -
            (if l = j then hFA sh R₀ i + hFNu sh R₀ nu i else 0) -
            (if l = i then hFD sh R₀ j else 0)
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl τ) =>
      match cIdx with | Sum.inl l => if l = sh.colB0 τ then 1 else 0 | Sum.inr _ => 0
    | Sum.inr (Sum.inr p) =>
      match cIdx with
      | Sum.inl l => if l = sh.colL p then 1 else 0
      | Sum.inr v => if v = p.1 then hFB' sh R₀ x p else 0

/-- `e_form := det(D'_form) - det(D_form)`. -/
def hEForm : hRPoly sh R₀ := (hMatD'Form sh R₀ nu coeff x).det - (hMatDForm sh R₀ nu coeff).det

/-- The `u`-th Type-I/II matrix relation and its `(0, 1)`-entry `L_u`. -/
def hRelMatForm (u : Fin (sh.k + sh.s)) : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀) :=
  match sh.rowKind u with
  | none => ∑ l : Fin sh.r, hFCoeff sh R₀ coeff u l • hFRho sh R₀ l
  | some (i, j) =>
    (hFRho sh R₀ i + hFNu sh R₀ nu i • 1) * hFRho sh R₀ j -
      ∑ l : Fin sh.r, hFCoeff sh R₀ coeff u l • hFRho sh R₀ l
def hLForm (u : Fin (sh.k + sh.s)) : hRPoly sh R₀ := hRelMatForm sh R₀ nu coeff u 0 1

/-- The `2 × 2` matrix `M(σ, τ)` and its `(0, 1)`-entry `B(σ, τ)`. -/
def hMForm (v : Fin sh.s) (σ τ : Fin (sh.m v)) : Matrix (Fin 2) (Fin 2) (hRPoly sh R₀) :=
  -(hFRho sh R₀ (sh.colL ⟨v, σ⟩) - hFX sh R₀ x ⟨v, σ⟩ • 1) *
    (hFRho sh R₀ (sh.colL ⟨v, τ⟩) - hFX sh R₀ x ⟨v, τ⟩ • 1).adjugate
def hBForm (v : Fin sh.s) (σ τ : Fin (sh.m v)) : hRPoly sh R₀ :=
  hFB sh R₀ (sh.colL ⟨v, σ⟩) * hFB' sh R₀ x ⟨v, τ⟩ -
    hFB sh R₀ (sh.colL ⟨v, τ⟩) * hFB' sh R₀ x ⟨v, σ⟩

/-- Ideals `J₀, J_v, J = J₀ + ∑ J_v` and `J'₀, J'_v, J' = J'₀ + ∑ J'_v`. -/
def hIdealJ0 : Ideal (hRPoly sh R₀) :=
  Ideal.span { p | ∃ (u : Fin (sh.k + sh.s)) (a b : Fin 2), p = hRelMatForm sh R₀ nu coeff u a b }
def hIdealJv (v : Fin sh.s) : Ideal (hRPoly sh R₀) :=
  Ideal.span { p | ∃ (σ τ : Fin (sh.m v)) (_ : σ ≠ τ) (a b : Fin 2), p = hMForm sh R₀ x v σ τ a b }
def hIdealJ : Ideal (hRPoly sh R₀) :=
  hIdealJ0 sh R₀ nu coeff ⊔ ⨆ v : Fin sh.s, hIdealJv sh R₀ x v
def hIdealJ'0 : Ideal (hRPoly sh R₀) := Ideal.span (Set.range (hLForm sh R₀ nu coeff))
def hIdealJ'v (v : Fin sh.s) : Ideal (hRPoly sh R₀) :=
  Ideal.span { p | ∃ (σ τ : Fin (sh.m v)) (_ : σ ≠ τ), p = hBForm sh R₀ x v σ τ }
def hIdealJ' : Ideal (hRPoly sh R₀) :=
  hIdealJ'0 sh R₀ nu coeff ⊔ ⨆ v : Fin sh.s, hIdealJ'v sh R₀ x v

lemma hMForm_apply_zero_one (v : Fin sh.s) (σ τ : Fin (sh.m v)) :
    hMForm sh R₀ x v σ τ 0 1 = hBForm sh R₀ x v σ τ := by
  simp only [hMForm, hBForm, hFB', hFRho, hFA, hFB, Matrix.neg_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RationalGL2.coordMat, RationalGL2.matA, RationalGL2.matB,
    Fin.sum_univ_two, Fin.isValue, smul_eq_mul, mul_one, mul_zero, sub_zero,
    one_ne_zero, ↓reduceIte, zero_ne_one]
  ring

theorem hIdealJ'_le_idealJ :
    hIdealJ' sh R₀ nu coeff x ≤ hIdealJ sh R₀ nu coeff x := by
  refine sup_le ?_ (iSup_le fun v ↦ Ideal.span_le.mpr ?_)
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨u, 0, 1, rfl⟩)
  · rintro _ ⟨σ, τ, hne, rfl⟩
    exact Ideal.mem_sup_right
      (Submodule.mem_iSup_of_mem v
        (Ideal.subset_span ⟨σ, τ, hne, 0, 1, (hMForm_apply_zero_one sh R₀ x v σ τ).symm⟩))

end FormalElements

section CoactionSetup

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀] (R : Type) [CommRing R]

/-- Borel coaction as a ring homomorphism on `hRPoly`. -/
def coactHom [Algebra R R₀] :
    hRPoly sh R₀ →+* hRPoly sh R₀ ⊗[R] RationalGL2.OB R where
  toFun z := TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
    (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0) z
  map_one' := by
    change TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
      (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
      (RationalGL2.rPolyMk R₀ sh.B0 1) = (1 : hRPoly sh R₀ ⊗[R] RationalGL2.OB R)
    rw [RationalGL2.rPolyBMod_coact_mk]
    change (Algebra.TensorProduct.map
      ((RationalGL2.rPolyMk R₀ sh.B0).restrictScalars R)
      (AlgHom.id R (RationalGL2.OB R)))
      ((RationalGL2.matrixCoordBorelCoact R R₀ sh.r) 1) = 1
    rw [map_one, map_one]
  map_mul' a b := by
    induction a using Submodule.Quotient.induction_on with | _ p =>
    induction b using Submodule.Quotient.induction_on with | _ q =>
    let lhs : hRPoly sh R₀ ⊗[R] RationalGL2.OB R :=
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
        (RationalGL2.rPolyMk R₀ sh.B0 (p * q))
    let rhs₁ : hRPoly sh R₀ ⊗[R] RationalGL2.OB R :=
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
        (RationalGL2.rPolyMk R₀ sh.B0 p)
    let rhs₂ : hRPoly sh R₀ ⊗[R] RationalGL2.OB R :=
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
        (RationalGL2.rPolyMk R₀ sh.B0 q)
    change lhs = rhs₁ * rhs₂
    dsimp [lhs, rhs₁, rhs₂]
    rw [RationalGL2.rPolyBMod_coact_mk, RationalGL2.rPolyBMod_coact_mk,
      RationalGL2.rPolyBMod_coact_mk]
    change (Algebra.TensorProduct.map
      ((RationalGL2.rPolyMk R₀ sh.B0).restrictScalars R)
      (AlgHom.id R (RationalGL2.OB R)))
      ((RationalGL2.matrixCoordBorelCoact R R₀ sh.r) (p * q)) = _
    rw [map_mul, map_mul]
    rfl
  map_zero' := map_zero _
  map_add' := map_add _

lemma coactHom_ofR0 [Algebra R R₀] (c : R₀) :
    coactHom sh R₀ R (hOfR0 sh R₀ c) = hOfR0 sh R₀ c ⊗ₜ[R] (1 : RationalGL2.OB R) := by
  change TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
    (M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0)
    (RationalGL2.rPolyMk R₀ sh.B0 (MvPolynomial.C c)) = _
  rw [RationalGL2.rPolyBMod_coact_mk]
  simp only [RationalGL2.matrixCoordBorelCoact, AlgHom.comp_apply,
    RationalGL2.matrixCoordCoactAlgHom_C, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, map_one]
  rfl

/-- Generic `2 × 2` upper-triangular Borel matrix and its inverse in `O(B)`. -/
def borelMat : Matrix (Fin 2) (Fin 2) (RationalGL2.OB R) :=
  Matrix.of fun i j ↦ RationalGL2.borelEntry R i j

def borelMatInv : Matrix (Fin 2) (Fin 2) (RationalGL2.OB R) :=
  Matrix.of fun i j ↦
    (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R i j))

lemma weightChar_neg_one_mul :
    ((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) :
        RationalGL2.OB R) *
      (RationalGL2.weightChar R 1 1 : RationalGL2.OB R) = 1 := by
  change ((RationalGL2.weightChar R (-1) (-1) * RationalGL2.weightChar R 1 1 :
    GroupLike R (RationalGL2.OB R)) : RationalGL2.OB R) = 1
  rw [← RationalGL2.weightChar_add, neg_add_cancel, RationalGL2.weightChar_zero, GroupLike.val_one]

lemma borelMatInv_eq :
    borelMatInv R =
      ((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) :
        RationalGL2.OB R) • (borelMat R).adjugate := by
  ext i j
  have hant := TauCeti.GeneralLinear.antipode_genericMatrix R 2 i j
  have hSdet :
      HopfAlgebra.antipode R (RationalGL2.detGroupLike R : RationalGL2.OGL2 R) =
        ((RationalGL2.detGroupLike R ^ (-1 : ℤ) : GroupLike R (RationalGL2.OGL2 R)) :
          RationalGL2.OGL2 R) := by
    rw [zpow_neg_one, GroupLike.val_inv]
  have hdet_inv :
      (RationalGL2.gl2ToB R).hom
          ((RationalGL2.detGroupLike R ^ (-1 : ℤ) : GroupLike R (RationalGL2.OGL2 R)) :
            RationalGL2.OGL2 R) =
        ((RationalGL2.weightChar R (-1) (-1) : GroupLike R (RationalGL2.OB R)) :
          RationalGL2.OB R) := by
    have hmul :
        (RationalGL2.gl2ToB R).hom
            ((RationalGL2.detGroupLike R ^ (-1 : ℤ) : GroupLike R (RationalGL2.OGL2 R)) :
              RationalGL2.OGL2 R) *
          (RationalGL2.weightChar R 1 1 : RationalGL2.OB R) = 1 := by
      rw [← RationalGL2.map_detGroupLike_gl2ToB, ← map_mul]
      have h1 :
          ((RationalGL2.detGroupLike R ^ (-1 : ℤ) : GroupLike R (RationalGL2.OGL2 R)) :
              RationalGL2.OGL2 R) *
            (RationalGL2.detGroupLike R : RationalGL2.OGL2 R) = 1 := by
        rw [zpow_neg_one]
        exact congrArg GroupLike.val (inv_mul_cancel (RationalGL2.detGroupLike R))
      rw [h1, map_one]
    calc
      _ = _ * ((RationalGL2.weightChar R (-1) (-1) : RationalGL2.OB R) *
          (RationalGL2.weightChar R 1 1 : RationalGL2.OB R)) := by
            rw [weightChar_neg_one_mul, mul_one]
      _ = (_ * (RationalGL2.weightChar R 1 1 : RationalGL2.OB R)) *
          (RationalGL2.weightChar R (-1) (-1) : RationalGL2.OB R) := by ring
      _ = _ := by rw [hmul, one_mul]
  change (RationalGL2.gl2ToB R).hom
    (HopfAlgebra.antipode R (TauCeti.GeneralLinear.genericMatrix R 2 i j)) = _
  rw [hant]
  change (RationalGL2.gl2ToB R).hom
      (HopfAlgebra.antipode R (RationalGL2.detGroupLike R : RationalGL2.OGL2 R) *
        (TauCeti.GeneralLinear.genericMatrix R 2).adjugate i j) = _
  rw [hSdet, map_mul, hdet_inv]
  fin_cases i <;> fin_cases j <;>
    simp [borelMat, RationalGL2.borelEntry, RationalGL2.matEntry, Matrix.adjugate_fin_two]

lemma borelMat_det :
    (borelMat R).det = (RationalGL2.weightChar R 1 1 : RationalGL2.OB R) := by
  rw [Matrix.det_fin_two]
  change RationalGL2.borelEntry R 0 0 * RationalGL2.borelEntry R 1 1 -
    RationalGL2.borelEntry R 0 1 * RationalGL2.borelEntry R 1 0 = _
  rw [RationalGL2.borelEntry_one_zero, mul_zero, sub_zero]
  simp [RationalGL2.weightChar, RationalGL2.borelDiagGroupLike]

lemma borelMat_mul_inv : borelMat R * borelMatInv R = 1 := by
  rw [borelMatInv_eq, Matrix.mul_smul, Matrix.mul_adjugate, borelMat_det, smul_smul,
    weightChar_neg_one_mul, one_smul]

lemma borelMatInv_mul : borelMatInv R * borelMat R = 1 := by
  rw [borelMatInv_eq, Matrix.smul_mul, Matrix.adjugate_mul, borelMat_det, smul_smul,
    weightChar_neg_one_mul, one_smul]

/-- Conjugation matrices and endomorphism in `M₂(hRPoly ⊗ OB)`. -/
def conjMat [Algebra R R₀] :
    Matrix (Fin 2) (Fin 2) (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) :=
  (borelMat R)ᵀ.map (Algebra.TensorProduct.includeRight (R := R) (A := hRPoly sh R₀)).toRingHom

def conjMatInv [Algebra R R₀] :
    Matrix (Fin 2) (Fin 2) (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) :=
  (borelMatInv R)ᵀ.map (Algebra.TensorProduct.includeRight (R := R) (A := hRPoly sh R₀)).toRingHom

lemma conjMat_mul_inv [Algebra R R₀] : conjMat sh R₀ R * conjMatInv sh R₀ R = 1 := by
  rw [conjMat, conjMatInv, ← Matrix.map_mul, ← Matrix.transpose_mul, borelMatInv_mul,
    Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]

lemma conjMatInv_mul [Algebra R R₀] : conjMatInv sh R₀ R * conjMat sh R₀ R = 1 := by
  rw [conjMat, conjMatInv, ← Matrix.map_mul, ← Matrix.transpose_mul, borelMat_mul_inv,
    Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]

def conjEnd [Algebra R R₀] :
    Matrix (Fin 2) (Fin 2) (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) →+*
      Matrix (Fin 2) (Fin 2) (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) where
  toFun A := conjMat sh R₀ R * A * conjMatInv sh R₀ R
  map_one' := by rw [Matrix.mul_one, conjMat_mul_inv]
  map_mul' A B := by
    calc
      conjMat sh R₀ R * (A * B) * conjMatInv sh R₀ R
        = conjMat sh R₀ R * A * (conjMatInv sh R₀ R * conjMat sh R₀ R) * B *
            conjMatInv sh R₀ R := by
            rw [conjMatInv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (conjMat sh R₀ R * A * conjMatInv sh R₀ R) *
            (conjMat sh R₀ R * B * conjMatInv sh R₀ R) := by
            simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]

lemma ringHom_map_sum {α β ι : Type*} [NonAssocSemiring α] [NonAssocSemiring β]
    (f : α →+* β) (s : Finset ι) (g : ι → α) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [f.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, f.map_add, ih]

lemma ringHom_map_add {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β)
    (a b : α) : f (a + b) = f a + f b := map_add f a b

lemma ringHom_map_sub {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β)
    (a b : α) : f (a - b) = f a - f b := map_sub f a b

lemma ringHom_map_neg {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β)
    (a : α) : f (-a) = -f a := map_neg f a

lemma ringHom_map_mul {α β : Type*} [CommRing α] [CommRing β] (f : α →+* β)
    (a b : α) : f (a * b) = f a * f b := map_mul f a b

lemma matMap_add {α β : Type*} [Ring α] [Ring β] (f : α →+* β) {m n : Type*}
    (A B : Matrix m n α) : (A + B).map f = A.map f + B.map f := by ext i j; simp

lemma matMap_sub {α β : Type*} [Ring α] [Ring β] (f : α →+* β) {m n : Type*}
    (A B : Matrix m n α) : (A - B).map f = A.map f - B.map f := by ext i j; simp

lemma matMap_neg {α β : Type*} [Ring α] [Ring β] (f : α →+* β) {m n : Type*}
    (A : Matrix m n α) : (-A).map f = -(A.map f) := by ext i j; simp

lemma matMap_mul {α β : Type*} [Ring α] [Ring β] (f : α →+* β) {m n p : Type*}
    [Fintype n] (A : Matrix m n α) (B : Matrix n p α) :
    (A * B).map f = A.map f * B.map f := by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

lemma matMap_sum {α β : Type*} [Ring α] [Ring β] (f : α →+* β) {m n ι : Type*}
    (s : Finset ι) (g : ι → Matrix m n α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  ext i j; simp [Matrix.sum_apply, map_sum]

end CoactionSetup

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
