module

public import Lib.BrumerStark.DyadicRibet.CascadeLemma
public import Lib.BrumerStark.DyadicRibet.RelationMatrixDefs
public import Lib.General.Groups.RationalGL2.RPolyDef
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper7
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper8

/-!
# BS2 §7.3: Formal Polynomial Ring `R_poly`, Ideals `J' ⊆ J`, and Lemmas 7.6–7.7

Instantiates `R₀ := ℤ[ν_i, C_{u,l}, x_{v,σ}]` and `R_poly := R₀[M₂ʳ] / (b_τ : τ ∈ B₀)` via
`RationalGL2.rPolyRing`, defines `D_form, D'_form`, `e_form = det D' - det D`, specialization
`π : R_poly →+* K`, the `B`-stable ideals `J' ⊆ J`, and proves Lemmas 7.6–7.7.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet

/-- Formal base variables of `R₀` (`BS2` L584). -/
inductive R0Var (sh : MatrixShape) : Type
  | nu (i : Fin sh.r) : R0Var sh
  | coeff (u : Fin (sh.k + sh.s)) (l : Fin sh.r) : R0Var sh
  | x (p : (v : Fin sh.s) × Fin (sh.m v)) : R0Var sh

abbrev R0Ring (sh : MatrixShape) : Type := MvPolynomial (R0Var sh) ℤ
abbrev R1Ring (sh : MatrixShape) : Type := RationalGL2.matrixCoordRing (R0Ring sh) sh.r
abbrev RPoly (sh : MatrixShape) : Type := RationalGL2.rPolyRing (R0Ring sh) sh.r sh.B0
abbrev RPolyBMod (sh : MatrixShape) : RationalGL2.BMod ℤ :=
  RationalGL2.rPolyBMod ℤ (R0Ring sh) sh.r sh.B0

section FormalElements

variable (sh : MatrixShape)

/-- Embedding of `R₀` into `R_poly`, and formal generators `ν, C, x, a, b, c, d, ρ, b'`. -/
def ofR0 : R0Ring sh →ₐ[R0Ring sh] RPoly sh := Algebra.ofId (R0Ring sh) (RPoly sh)
def fNu (i : Fin sh.r) : RPoly sh := ofR0 sh (MvPolynomial.X (R0Var.nu i))
def fCoeff (u : Fin (sh.k + sh.s)) (l : Fin sh.r) : RPoly sh :=
  ofR0 sh (MvPolynomial.X (R0Var.coeff u l))
def fX (p : (v : Fin sh.s) × Fin (sh.m v)) : RPoly sh := ofR0 sh (MvPolynomial.X (R0Var.x p))
def fA (i : Fin sh.r) : RPoly sh := RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matA _ i)
def fB (i : Fin sh.r) : RPoly sh := RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matB _ i)
def fC (i : Fin sh.r) : RPoly sh := RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matC _ i)
def fD (i : Fin sh.r) : RPoly sh := RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matD _ i)
def fRho (i : Fin sh.r) : Matrix (Fin 2) (Fin 2) (RPoly sh) :=
  (RationalGL2.coordMat (R0Ring sh) i).map (RationalGL2.rPolyMk (R0Ring sh) sh.B0)
def fB' (p : (v : Fin sh.s) × Fin (sh.m v)) : RPoly sh := fX sh p - fA sh (sh.colL p)

/-- Formal relation matrix `D_form ∈ M_{r+s}(R_poly)` (`BS2` L588–592). -/
def matDForm : Matrix sh.ColIdx sh.ColIdx (RPoly sh) :=
  open Classical in
  Matrix.of fun rIdx cIdx ↦
    match sh.rowColEquiv.symm rIdx with
    | Sum.inl u => match cIdx with | Sum.inl l => fCoeff sh u l | Sum.inr _ => 0
    | Sum.inr (Sum.inl τ) =>
      match cIdx with | Sum.inl l => if l = sh.colB0 τ then 1 else 0 | Sum.inr _ => 0
    | Sum.inr (Sum.inr p) =>
      match cIdx with
      | Sum.inl l => if l = sh.colL p then 1 else 0
      | Sum.inr v => if v = p.1 then fNu sh (sh.colL p) else 0

/-- Formal deformed matrix `D'_form ∈ M_{r+s}(R_poly)` (`BS2` L588–592). -/
def matD'Form : Matrix sh.ColIdx sh.ColIdx (RPoly sh) :=
  open Classical in
  Matrix.of fun rIdx cIdx ↦
    match sh.rowColEquiv.symm rIdx with
    | Sum.inl u =>
      match cIdx with
      | Sum.inl l =>
        match sh.rowKind u with
        | none => fCoeff sh u l
        | some (i, j) =>
          fCoeff sh u l - (if l = j then fA sh i + fNu sh i else 0) - (if l = i then fD sh j else 0)
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl τ) =>
      match cIdx with | Sum.inl l => if l = sh.colB0 τ then 1 else 0 | Sum.inr _ => 0
    | Sum.inr (Sum.inr p) =>
      match cIdx with
      | Sum.inl l => if l = sh.colL p then 1 else 0
      | Sum.inr v => if v = p.1 then fB' sh p else 0

/-- `e_form := det(D'_form) - det(D_form) ∈ R_poly` (`BS2` L595). -/
def eForm : RPoly sh := (matD'Form sh).det - (matDForm sh).det

/-- The `u`-th Type-I/II matrix relation and its `(0, 1)`-entry `L_u` (`BS2` L601, L606). -/
def relMatForm (u : Fin (sh.k + sh.s)) : Matrix (Fin 2) (Fin 2) (RPoly sh) :=
  match sh.rowKind u with
  | none => ∑ l : Fin sh.r, fCoeff sh u l • fRho sh l
  | some (i, j) => (fRho sh i + fNu sh i • 1) * fRho sh j - ∑ l : Fin sh.r, fCoeff sh u l • fRho sh l
def LForm (u : Fin (sh.k + sh.s)) : RPoly sh := relMatForm sh u 0 1

/-- The `2 × 2` matrix `M(σ, τ)` (`BS2` eq. (7.4), L603) and its `(0, 1)`-entry `B(σ, τ)` (`L608`). -/
def MForm (v : Fin sh.s) (σ τ : Fin (sh.m v)) : Matrix (Fin 2) (Fin 2) (RPoly sh) :=
  -(fRho sh (sh.colL ⟨v, σ⟩) - fX sh ⟨v, σ⟩ • 1) *
    (fRho sh (sh.colL ⟨v, τ⟩) - fX sh ⟨v, τ⟩ • 1).adjugate
def BForm (v : Fin sh.s) (σ τ : Fin (sh.m v)) : RPoly sh :=
  fB sh (sh.colL ⟨v, σ⟩) * fB' sh ⟨v, τ⟩ - fB sh (sh.colL ⟨v, τ⟩) * fB' sh ⟨v, σ⟩

/-- Ideals `J₀, J_v, J = J₀ + ∑ J_v` and `J'₀, J'_v, J' = J'₀ + ∑ J'_v` in `R_poly` (`BS2` L600–608). -/
def idealJ0 : Ideal (RPoly sh) :=
  Ideal.span { p | ∃ (u : Fin (sh.k + sh.s)) (a b : Fin 2), p = relMatForm sh u a b }
def idealJv (v : Fin sh.s) : Ideal (RPoly sh) :=
  Ideal.span { p | ∃ (σ τ : Fin (sh.m v)) (_ : σ ≠ τ) (a b : Fin 2), p = MForm sh v σ τ a b }
def idealJ : Ideal (RPoly sh) := idealJ0 sh ⊔ ⨆ v : Fin sh.s, idealJv sh v
def idealJ'0 : Ideal (RPoly sh) := Ideal.span (Set.range (LForm sh))
def idealJ'v (v : Fin sh.s) : Ideal (RPoly sh) :=
  Ideal.span { p | ∃ (σ τ : Fin (sh.m v)) (_ : σ ≠ τ), p = BForm sh v σ τ }
def idealJ' : Ideal (RPoly sh) := idealJ'0 sh ⊔ ⨆ v : Fin sh.s, idealJ'v sh v

theorem idealJ'_le_idealJ : idealJ' sh ≤ idealJ sh :=
  FormalMatricesHelper.hIdealJ'_le_idealJ sh (R0Ring sh)
    (fun i ↦ MvPolynomial.X (R0Var.nu i))
    (fun u l ↦ MvPolynomial.X (R0Var.coeff u l))
    (fun p ↦ MvPolynomial.X (R0Var.x p))

/-- **BS2 Lemma 7.6 (`L610–616`)**: `J` and `J'` are `B`-subcomodules of `R_poly`. -/
theorem idealJ_isBSubcomodule :
    IsBSubcomodule ℤ (M := RPolyBMod sh) ((idealJ sh).restrictScalars ℤ) :=
  FormalMatricesHelper.idealJ_isBSubcomodule_poly sh (R0Ring sh)
    (fun i ↦ MvPolynomial.X (R0Var.nu i))
    (fun u l ↦ MvPolynomial.X (R0Var.coeff u l))
    (fun p ↦ MvPolynomial.X (R0Var.x p)) ℤ
theorem idealJ'_isBSubcomodule :
    IsBSubcomodule ℤ (M := RPolyBMod sh) ((idealJ' sh).restrictScalars ℤ) :=
  FormalMatricesHelper.idealJ'_isBSubcomodule_poly sh (R0Ring sh)
    (fun i ↦ MvPolynomial.X (R0Var.nu i))
    (fun u l ↦ MvPolynomial.X (R0Var.coeff u l))
    (fun p ↦ MvPolynomial.X (R0Var.x p)) ℤ

/-- `J` and `J'` as `B`-subcomodules of `RPolyBMod sh`, and quotient `B`-modules. -/
def subcomoduleJ : BSubcomodule ℤ (RPolyBMod sh) :=
  mkBSubcomodule ℤ ((idealJ sh).restrictScalars ℤ) (idealJ_isBSubcomodule sh)
def subcomoduleJ' : BSubcomodule ℤ (RPolyBMod sh) :=
  mkBSubcomodule ℤ ((idealJ' sh).restrictScalars ℤ) (idealJ'_isBSubcomodule sh)
theorem subcomoduleJ'_le_subcomoduleJ : subcomoduleJ' sh ≤ subcomoduleJ sh :=
  idealJ'_le_idealJ sh
def RPolyModJ'BMod : RationalGL2.BMod ℤ := bQuotientObj ℤ (subcomoduleJ' sh)
def RPolyModJBMod : RationalGL2.BMod ℤ := bQuotientObj ℤ (subcomoduleJ sh)

/-- **BS2 Lemma 7.7 (`L618–636`)**: `e_form mod J'` is `B`-invariant in `R_poly / J'`. -/
theorem lemma77_eForm_mem_borelFixed :
    (Submodule.Quotient.mk (eForm sh) : RPolyModJ'BMod sh) ∈
      RationalGL2.borelFixed ℤ (RPolyModJ'BMod sh) :=
  FormalMatricesHelper.lemma77_eForm_mem_borelFixed_poly sh (R0Ring sh)
    (fun i ↦ MvPolynomial.X (R0Var.nu i))
    (fun u l ↦ MvPolynomial.X (R0Var.coeff u l))
    (fun p ↦ MvPolynomial.X (R0Var.x p)) ℤ

end FormalElements

section Specialization

/-- Base specialization `R₀ →+* K = FractionRing 𝕋` and lift `R₁ →+* K`, `R_poly →+* K`. -/
def specR0Hom {S : RibetInput} (A : AugRelData S) : R0Ring A.shape →+* FractionRing S.𝕋 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (FractionRing S.𝕋)) fun
    | R0Var.nu i => algebraMap S.𝕋 (FractionRing S.𝕋) (A.nu i)
    | R0Var.coeff u l => algebraMap S.𝕋 (FractionRing S.𝕋) (A.coeff u l)
    | R0Var.x p => algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal p)

def specR1Hom {S : RibetInput} (A : AugRelData S) : R1Ring A.shape →+* FractionRing S.𝕋 :=
  MvPolynomial.eval₂Hom (specR0Hom A) fun ⟨i, a, b⟩ ↦ A.rhoMat i a b

theorem bIdeal_le_ker_specR1Hom {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S) :
    ∀ p ∈ RationalGL2.bIdeal (R0Ring A.shape) A.shape.B0, specR1Hom A p = 0 := by
  intro p hp
  change p ∈ RingHom.ker (specR1Hom A)
  refine Ideal.span_le.mpr ?_ hp
  rintro _ ⟨i, hi, rfl⟩
  rw [MatrixShape.B0, Finset.mem_coe, Finset.mem_image] at hi
  rcases hi with ⟨τ, _, rfl⟩
  simp only [specR1Hom, RationalGL2.matB]
  have hloc := (S.hloc S.v₀ ⟨A.g (A.shape.colB0 τ), A.hB0 τ⟩).2.1
  rw [hM0, inv_one, one_mul, mul_one] at hloc
  simp [AugRelData.rhoMat, ribetDeltaGen, hloc]

def specHom {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S) :
    RPoly A.shape →+* FractionRing S.𝕋 :=
  Ideal.Quotient.lift (RationalGL2.bIdeal (R0Ring A.shape) A.shape.B0)
    (specR1Hom A) (bIdeal_le_ker_specR1Hom hM0 A)

/-- `π(e_form) = -det(D)` in `K` (using Lemma 7.4, `BS2` L595). -/
theorem specHom_eForm {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S) :
    specHom hM0 A (eForm A.shape) = algebraMap S.𝕋 (FractionRing S.𝕋) (-A.matD.det) :=
  FormalMatricesHelper.specHom_eForm_helper hM0 A (R0Ring A.shape)
    (fun i ↦ MvPolynomial.X (R0Var.nu i))
    (fun u l ↦ MvPolynomial.X (R0Var.coeff u l))
    (fun p ↦ MvPolynomial.X (R0Var.x p))
    (specHom hM0 A)
    (fun i ↦ by
      change specR1Hom A (MvPolynomial.C (MvPolynomial.X (R0Var.nu i))) = _
      simp [specR1Hom, specR0Hom])
    (fun u l ↦ by
      change specR1Hom A (MvPolynomial.C (MvPolynomial.X (R0Var.coeff u l))) = _
      simp [specR1Hom, specR0Hom])
    (fun p ↦ by
      change specR1Hom A (MvPolynomial.C (MvPolynomial.X (R0Var.x p))) = _
      simp [specR1Hom, specR0Hom])
    (fun i ↦ by
      ext a b
      change specR1Hom A (MvPolynomial.X (i, a, b)) = _
      simp [specR1Hom])

/-- **BS2 Lemma 7.6(1) (`L611, L615`)**: `π(J) = 0`. -/
theorem specHom_eq_zero_of_mem_J {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    {f : RPoly A.shape} (hf : f ∈ idealJ A.shape) : specHom hM0 A f = 0 :=
  FormalMatricesHelper.specHom_eq_zero_of_mem_J_helper A (R0Ring A.shape)
    (fun i ↦ MvPolynomial.X (R0Var.nu i))
    (fun u l ↦ MvPolynomial.X (R0Var.coeff u l))
    (fun p ↦ MvPolynomial.X (R0Var.x p))
    (specHom hM0 A)
    (fun i ↦ by
      change specR1Hom A (MvPolynomial.C (MvPolynomial.X (R0Var.nu i))) = _
      simp [specR1Hom, specR0Hom])
    (fun u l ↦ by
      change specR1Hom A (MvPolynomial.C (MvPolynomial.X (R0Var.coeff u l))) = _
      simp [specR1Hom, specR0Hom])
    (fun p ↦ by
      change specR1Hom A (MvPolynomial.C (MvPolynomial.X (R0Var.x p))) = _
      simp [specR1Hom, specR0Hom])
    (fun i ↦ by
      ext a b
      change specR1Hom A (MvPolynomial.X (i, a, b)) = _
      simp [specR1Hom])
    hf

end Specialization

end Lib.BrumerStark.DyadicRibet
