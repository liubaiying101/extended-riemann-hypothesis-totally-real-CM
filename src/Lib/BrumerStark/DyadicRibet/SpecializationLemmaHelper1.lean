module

public import Lib.BrumerStark.DyadicRibet.FormalMatrices
public import Lib.General.Groups.RationalGL2.BorelInvariantsRPoly
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper 1 for `SpecializationLemma`

Defines `HelperR0PrimeVar`, `thetaHom`, `idealIA`, `idealJ0Prime`, and proves
`exists_decomp_subalgA`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.SpecializationLemmaHelper

section Defs

variable (sh : MatrixShape)

inductive HelperR0PrimeVar : Type
  | nu (i : Fin sh.r) : HelperR0PrimeVar
  | coeff (u : Fin (sh.k + sh.s)) (l : Fin sh.r) : HelperR0PrimeVar

abbrev HelperR0PrimeRing : Type := MvPolynomial (HelperR0PrimeVar sh) ℤ

def r0PrimeToR0 : HelperR0PrimeRing sh →+* R0Ring sh :=
  MvPolynomial.eval₂Hom (Int.castRingHom (R0Ring sh)) fun
    | HelperR0PrimeVar.nu i => MvPolynomial.X (R0Var.nu i)
    | HelperR0PrimeVar.coeff u l => MvPolynomial.X (R0Var.coeff u l)

def r0PrimeToRPoly : HelperR0PrimeRing sh →+* RPoly sh :=
  (ofR0 sh).toRingHom.comp (r0PrimeToR0 sh)

def thetaR0Hom : R0Ring sh →+* HelperR0PrimeRing sh :=
  MvPolynomial.eval₂Hom (Int.castRingHom (HelperR0PrimeRing sh)) fun
    | R0Var.nu i => MvPolynomial.X (HelperR0PrimeVar.nu i)
    | R0Var.coeff u l => MvPolynomial.X (HelperR0PrimeVar.coeff u l)
    | R0Var.x _ => 0

def thetaR1Hom : R1Ring sh →+* HelperR0PrimeRing sh :=
  MvPolynomial.eval₂Hom (thetaR0Hom sh) fun
    | ⟨i, 0, 0⟩ => -MvPolynomial.X (HelperR0PrimeVar.nu i)
    | _ => 0

theorem bIdeal_le_ker_thetaR1Hom :
    ∀ p ∈ RationalGL2.bIdeal (R0Ring sh) sh.B0, thetaR1Hom sh p = 0 := by
  intro p hp
  change p ∈ RingHom.ker (thetaR1Hom sh)
  refine Ideal.span_le.mpr ?_ hp
  rintro _ ⟨τ, _, rfl⟩
  simp [RingHom.mem_ker, thetaR1Hom, RationalGL2.matB]

def thetaHom : RPoly sh →+* HelperR0PrimeRing sh :=
  Ideal.Quotient.lift (RationalGL2.bIdeal (R0Ring sh) sh.B0)
    (thetaR1Hom sh) (bIdeal_le_ker_thetaR1Hom sh)

abbrev subalgA : Subalgebra (R0Ring sh) (RPoly sh) :=
  RationalGL2.rPolySubalgebraA (R0Ring sh) sh.B0

theorem mem_subalgA_fX (p : (v : Fin sh.s) × Fin (sh.m v)) : fX sh p ∈ subalgA sh :=
  (subalgA sh).algebraMap_mem (MvPolynomial.X (R0Var.x p))

theorem mem_subalgA_fD_B0 (τ : Fin sh.m₀) : fD sh (sh.colB0 τ) ∈ subalgA sh :=
  Algebra.subset_adjoin (Or.inr ⟨sh.colB0 τ, Finset.mem_image_of_mem _ (Finset.mem_univ τ), rfl⟩)

theorem mem_subalgA_matDet (i : Fin sh.r) :
    RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matDet (R0Ring sh) i) ∈ subalgA sh :=
  Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), rfl⟩)

theorem mem_subalgA_matTrWord (w : List (Fin sh.r)) :
    RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) -
      (w.map fun i ↦ -fNu sh i).prod ∈ subalgA sh := by
  have h1 : RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) ∈
      subalgA sh :=
    Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr ⟨w, rfl⟩), rfl⟩)
  have h2 : (w.map fun i ↦ -fNu sh i).prod ∈ subalgA sh :=
    list_prod_mem fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact neg_mem ((subalgA sh).algebraMap_mem (MvPolynomial.X (R0Var.nu i)))
  exact sub_mem h1 h2

def idealIA : Ideal (subalgA sh) :=
  Ideal.span
    ({ a : subalgA sh | ∃ p, a = ⟨fX sh p, mem_subalgA_fX sh p⟩ } ∪
     { a : subalgA sh | ∃ τ : Fin sh.m₀, a = ⟨fD sh (sh.colB0 τ), mem_subalgA_fD_B0 sh τ⟩ } ∪
     { a : subalgA sh | ∃ i : Fin sh.r,
         a = ⟨RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matDet (R0Ring sh) i),
           mem_subalgA_matDet sh i⟩ } ∪
     { a : subalgA sh | ∃ (w : List (Fin sh.r)), w ≠ [] ∧
         a = ⟨RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) -
           (w.map fun i ↦ -fNu sh i).prod, mem_subalgA_matTrWord sh w⟩ })

def idealJ0Prime : Ideal (HelperR0PrimeRing sh) :=
  Ideal.span (Set.range fun u : Fin (sh.k + sh.s) ↦
    ∑ l : Fin sh.r, MvPolynomial.X (HelperR0PrimeVar.coeff u l) *
      MvPolynomial.X (HelperR0PrimeVar.nu l))

end Defs

lemma matrix_map_mul {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    (M N : Matrix (Fin 2) (Fin 2) A) : (M * N).map φ = M.map φ * N.map φ := by
  ext a b; simp [Matrix.mul_apply, Fin.sum_univ_two, φ.map_add, φ.map_mul]

lemma matrix_map_list_prod {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (l : List (Matrix (Fin 2) (Fin 2) A)) : l.prod.map φ = (l.map (Matrix.map · φ)).prod := by
  induction l with
  | nil => ext a b; fin_cases a <;> fin_cases b <;> simp
  | cons x xs ih => rw [List.map_cons, List.prod_cons, List.prod_cons, matrix_map_mul, ih]

lemma ringHom_map_list_prod {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (l : List A) : φ l.prod = (l.map φ).prod := by
  induction l with
  | nil => exact φ.map_one
  | cons x xs ih => rw [List.map_cons, List.prod_cons, List.prod_cons, φ.map_mul, ih]

lemma ringHom_map_sum {A B ι : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (s : Finset ι) (f : ι → A) : φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact φ.map_zero
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, φ.map_add, ih]

lemma thetaHom_mk (sh : MatrixShape) (p : R1Ring sh) :
    thetaHom sh (RationalGL2.rPolyMk (R0Ring sh) sh.B0 p) = thetaR1Hom sh p :=
  Ideal.Quotient.lift_mk _ _ _

lemma thetaHom_ofR0 (sh : MatrixShape) (c : R0Ring sh) :
    thetaHom sh (ofR0 sh c) = thetaR0Hom sh c := by
  change thetaHom sh (RationalGL2.rPolyMk (R0Ring sh) sh.B0 (MvPolynomial.C c)) = thetaR0Hom sh c
  rw [thetaHom_mk, thetaR1Hom, MvPolynomial.eval₂Hom_C]

lemma thetaHom_fNu (sh : MatrixShape) (i : Fin sh.r) :
    thetaHom sh (fNu sh i) = MvPolynomial.X (HelperR0PrimeVar.nu i) := by
  rw [fNu, thetaHom_ofR0, thetaR0Hom, MvPolynomial.eval₂Hom_X']

lemma thetaHom_fX (sh : MatrixShape) (p : (v : Fin sh.s) × Fin (sh.m v)) :
    thetaHom sh (fX sh p) = 0 := by
  rw [fX, thetaHom_ofR0, thetaR0Hom, MvPolynomial.eval₂Hom_X']

lemma r0PrimeToRPoly_X_nu (sh : MatrixShape) (i : Fin sh.r) :
    r0PrimeToRPoly sh (MvPolynomial.X (HelperR0PrimeVar.nu i)) = fNu sh i := by
  simp [r0PrimeToRPoly, r0PrimeToR0, fNu]

lemma thetaHom_fRho (sh : MatrixShape) (i : Fin sh.r) :
    (fRho sh i).map (thetaHom sh) =
      Matrix.diagonal ![-MvPolynomial.X (HelperR0PrimeVar.nu i), 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [fRho, RationalGL2.coordMat, thetaHom_mk, thetaR1Hom]

lemma thetaHom_fA (sh : MatrixShape) (i : Fin sh.r) :
    thetaHom sh (fA sh i) = -MvPolynomial.X (HelperR0PrimeVar.nu i) := by
  simpa [fRho, fA, RationalGL2.coordMat, RationalGL2.matA] using
    congr_fun (congr_fun (thetaHom_fRho sh i) 0) 0

lemma thetaHom_fD (sh : MatrixShape) (i : Fin sh.r) : thetaHom sh (fD sh i) = 0 := by
  simpa [fRho, fD, RationalGL2.coordMat, RationalGL2.matD] using
    congr_fun (congr_fun (thetaHom_fRho sh i) 1) 1

lemma list_prod_diagonal_fin_two {R : Type*} [CommRing R] (w : List R) :
    (w.map fun x ↦ Matrix.diagonal ![x, (0 : R)]).prod =
      Matrix.diagonal ![w.prod, if w = [] then (1 : R) else 0] := by
  induction w with
  | nil => ext a b; fin_cases a <;> fin_cases b <;> simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal,
      List.cons_ne_nil, ↓reduceIte]
    congr 1; ext a; fin_cases a <;> simp

lemma thetaHom_matTrWord (sh : MatrixShape) (w : List (Fin sh.r)) (hw : w ≠ []) :
    thetaHom sh (RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w)) =
      (w.map fun i ↦ -MvPolynomial.X (HelperR0PrimeVar.nu i)).prod := by
  let φ : R1Ring sh →+* HelperR0PrimeRing sh :=
    (thetaHom sh).comp (RationalGL2.rPolyMk (R0Ring sh) sh.B0).toRingHom
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) (R1Ring sh), φ M.trace = (M.map φ).trace :=
    fun M ↦ by simp only [Matrix.trace_fin_two, Matrix.map_apply]; exact φ.map_add _ _
  change φ (RationalGL2.matTrWord (R0Ring sh) w) = _
  rw [RationalGL2.matTrWord, htr, matrix_map_list_prod, List.map_map]
  have hmap : w.map (fun i ↦ (RationalGL2.coordMat (R0Ring sh) i).map φ) =
      (w.map fun i ↦ -MvPolynomial.X (HelperR0PrimeVar.nu i)).map
        (fun x ↦ Matrix.diagonal ![x, 0]) := by
    rw [List.map_map]; exact List.map_inj_left.mpr fun i _ ↦ by
      simpa [φ, fRho, Matrix.map_map] using thetaHom_fRho sh i
  change ((w.map fun i ↦ (RationalGL2.coordMat (R0Ring sh) i).map φ).prod).trace = _
  rw [hmap, list_prod_diagonal_fin_two]
  simp [show w.map (fun i ↦ -MvPolynomial.X (HelperR0PrimeVar.nu i)) ≠ [] by simp [hw]]

theorem exists_decomp_subalgA (sh : MatrixShape) (a : subalgA sh) :
    ∃ (a₀ : HelperR0PrimeRing sh) (a₁ : subalgA sh),
      a₁ ∈ idealIA sh ∧ (a : RPoly sh) = r0PrimeToRPoly sh a₀ + (a₁ : RPoly sh) := by
  let ψ : subalgA sh →+* subalgA sh :=
    { toFun := fun x ↦ ⟨r0PrimeToRPoly sh (thetaHom sh (x : RPoly sh)),
        (subalgA sh).algebraMap_mem _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp only [Subalgebra.coe_mul]; rw [(thetaHom sh).map_mul, map_mul])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp only [Subalgebra.coe_add]; rw [(thetaHom sh).map_add, map_add]) }
  let q : subalgA sh →+* subalgA sh ⧸ idealIA sh := Ideal.Quotient.mk (idealIA sh)
  let L : Subring (subalgA sh) := RingHom.eqLocus q (q.comp ψ)
  have mem_L_zero (x : subalgA sh) (hθ : thetaHom sh (x : RPoly sh) = 0) (hxI : x ∈ idealIA sh) :
      x ∈ L := by
    change q x = q (ψ x)
    rw [show ψ x = 0 from Subtype.ext (by change r0PrimeToRPoly sh (thetaHom sh (x : RPoly sh)) = 0; rw [hθ, map_zero]),
      map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hxI
  have hL_alg : ∀ c : R0Ring sh, algebraMap (R0Ring sh) (subalgA sh) c ∈ L := fun c ↦ by
    induction c using MvPolynomial.induction_on with
    | C n => exact intCast_mem L n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]; refine mul_mem hp ?_
      cases v with
      | nu i =>
        change q _ = q (ψ _)
        rw [show ψ (algebraMap (R0Ring sh) (subalgA sh) (MvPolynomial.X (R0Var.nu i))) =
            algebraMap (R0Ring sh) (subalgA sh) (MvPolynomial.X (R0Var.nu i)) from Subtype.ext
          (by change r0PrimeToRPoly sh (thetaHom sh (fNu sh i)) = fNu sh i
              rw [thetaHom_fNu, r0PrimeToRPoly_X_nu])]
      | coeff u l =>
        change q _ = q (ψ _)
        rw [show ψ (algebraMap (R0Ring sh) (subalgA sh) (MvPolynomial.X (R0Var.coeff u l))) =
            algebraMap (R0Ring sh) (subalgA sh) (MvPolynomial.X (R0Var.coeff u l)) from Subtype.ext
          (by change r0PrimeToRPoly sh (thetaHom sh (fCoeff sh u l)) = fCoeff sh u l
              simp [fCoeff, thetaHom_ofR0, thetaR0Hom, r0PrimeToRPoly, r0PrimeToR0])]
      | x p => exact mem_L_zero _ (thetaHom_fX sh p) (Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩))))
  let A_sub : Subalgebra (R0Ring sh) (RPoly sh) :=
    { carrier := { x | ∃ hx : x ∈ subalgA sh, (⟨x, hx⟩ : subalgA sh) ∈ L }
      zero_mem' := ⟨zero_mem _, zero_mem L⟩, one_mem' := ⟨one_mem _, one_mem L⟩
      add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ ⟨add_mem ‹_› ‹_›, add_mem ha hb⟩
      mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ ⟨mul_mem ‹_› ‹_›, mul_mem ha hb⟩
      algebraMap_mem' := fun c ↦ ⟨(subalgA sh).algebraMap_mem c, hL_alg c⟩ }
  have hle : subalgA sh ≤ A_sub := by
    refine Algebra.adjoin_le ?_; rintro x (⟨y, hy, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · refine (Algebra.adjoin_le ?_ : RationalGL2.traceDetSubalgebra (R0Ring sh) sh.r ≤
        A_sub.comap (RationalGL2.rPolyMk (R0Ring sh) sh.B0)) hy
      rintro _ (⟨i, rfl⟩ | ⟨w, rfl⟩)
      · refine ⟨mem_subalgA_matDet sh i, mem_L_zero ⟨_, mem_subalgA_matDet sh i⟩ ?_
          (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))⟩
        change thetaHom sh ((fRho sh i).det) = 0; rw [RingHom.map_det]
        change ((fRho sh i).map (thetaHom sh)).det = 0; rw [thetaHom_fRho]; simp
      · by_cases hw : w = []
        · subst hw
          have h2 : RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) []) =
              (1 : RPoly sh) + 1 := by
            rw [RationalGL2.matTrWord, List.map_nil, List.prod_nil, Matrix.trace_one,
              Fintype.card_fin, Nat.cast_ofNat,
              ← (one_add_one_eq_two : (1 : R1Ring sh) + 1 = 2), map_add, map_one]
          have h2_mem : (1 : RPoly sh) + 1 ∈ subalgA sh := add_mem (one_mem _) (one_mem _)
          refine ⟨h2 ▸ h2_mem, ?_⟩
          convert add_mem (one_mem L) (one_mem L); exact Subtype.ext h2
        · have hmem : RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) ∈
              subalgA sh := Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr ⟨w, rfl⟩), rfl⟩)
          refine ⟨hmem, ?_⟩; change q ⟨_, hmem⟩ = q (ψ ⟨_, hmem⟩)
          rw [← sub_eq_zero, ← q.map_sub, Ideal.Quotient.eq_zero_iff_mem]
          have hsub : ⟨_, hmem⟩ - ψ ⟨_, hmem⟩ =
              ⟨RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) -
                (w.map fun i ↦ -fNu sh i).prod, mem_subalgA_matTrWord sh w⟩ := Subtype.ext (by
            change _ - r0PrimeToRPoly sh (thetaHom sh _) = _
            rw [thetaHom_matTrWord sh w hw, map_list_prod, List.map_map]
            congr 2; ext i; simp [r0PrimeToRPoly_X_nu])
          rw [hsub]; exact Ideal.subset_span (Or.inr ⟨w, hw, rfl⟩)
    · obtain ⟨τ₀, _, rfl⟩ := Finset.mem_image.mp hτ
      exact ⟨mem_subalgA_fD_B0 sh τ₀, mem_L_zero ⟨fD sh (sh.colB0 τ₀), mem_subalgA_fD_B0 sh τ₀⟩
        (thetaHom_fD sh _) (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨τ₀, rfl⟩))))⟩
  obtain ⟨_, haL⟩ := hle a.2
  have ha_sub : a - ψ a ∈ idealIA sh := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, q.map_sub, sub_eq_zero]; exact haL
  exact ⟨thetaHom sh (a : RPoly sh), a - ψ a, ha_sub, by simp [ψ]⟩

end Lib.BrumerStark.DyadicRibet.SpecializationLemmaHelper
