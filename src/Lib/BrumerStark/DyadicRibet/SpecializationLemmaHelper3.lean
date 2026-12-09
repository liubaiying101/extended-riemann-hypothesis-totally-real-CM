module

public import Lib.BrumerStark.DyadicRibet.FormalMatrices
public import Lib.General.Groups.RationalGL2.BorelInvariantsRPoly
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper 3 for `SpecializationLemma`

Proves `specHom_mem_I_of_mem_idealIA` and `lemma711_exists_yPoly`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.SpecializationLemmaHelper

lemma matrix_map_mul' {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    (M N : Matrix (Fin 2) (Fin 2) A) : (M * N).map φ = M.map φ * N.map φ := by
  ext a b; simp [Matrix.mul_apply, Fin.sum_univ_two, φ.map_add, φ.map_mul]

lemma matrix_map_list_prod' {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (l : List (Matrix (Fin 2) (Fin 2) A)) : l.prod.map φ = (l.map (Matrix.map · φ)).prod := by
  induction l with
  | nil => ext a b; fin_cases a <;> fin_cases b <;> simp
  | cons x xs ih => rw [List.map_cons, List.prod_cons, List.prod_cons, matrix_map_mul', ih]

lemma ringHom_map_list_prod' {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (l : List A) : φ l.prod = (l.map φ).prod := by
  induction l with
  | nil => exact φ.map_one
  | cons x xs ih => rw [List.map_cons, List.prod_cons, List.prod_cons, φ.map_mul, ih]

abbrev subalgA' (sh : MatrixShape) : Subalgebra (R0Ring sh) (RPoly sh) :=
  RationalGL2.rPolySubalgebraA (R0Ring sh) sh.B0

theorem mem_subalgA_fX' (sh : MatrixShape) (p : (v : Fin sh.s) × Fin (sh.m v)) :
    fX sh p ∈ subalgA' sh :=
  (subalgA' sh).algebraMap_mem (MvPolynomial.X (R0Var.x p))

theorem mem_subalgA_fD_B0' (sh : MatrixShape) (τ : Fin sh.m₀) :
    fD sh (sh.colB0 τ) ∈ subalgA' sh :=
  Algebra.subset_adjoin (Or.inr ⟨sh.colB0 τ, Finset.mem_image_of_mem _ (Finset.mem_univ τ), rfl⟩)

theorem mem_subalgA_matDet' (sh : MatrixShape) (i : Fin sh.r) :
    RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matDet (R0Ring sh) i) ∈ subalgA' sh :=
  Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), rfl⟩)

theorem mem_subalgA_matTrWord' (sh : MatrixShape) (w : List (Fin sh.r)) :
    RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) -
      (w.map fun i ↦ -fNu sh i).prod ∈ subalgA' sh := by
  have h1 : RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) ∈
      subalgA' sh :=
    Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr ⟨w, rfl⟩), rfl⟩)
  have h2 : (w.map fun i ↦ -fNu sh i).prod ∈ subalgA' sh :=
    list_prod_mem fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact neg_mem ((subalgA' sh).algebraMap_mem (MvPolynomial.X (R0Var.nu i)))
  exact sub_mem h1 h2

def idealIA' (sh : MatrixShape) : Ideal (subalgA' sh) :=
  Ideal.span
    ({ a : subalgA' sh | ∃ p, a = ⟨fX sh p, mem_subalgA_fX' sh p⟩ } ∪
     { a : subalgA' sh | ∃ τ : Fin sh.m₀, a = ⟨fD sh (sh.colB0 τ), mem_subalgA_fD_B0' sh τ⟩ } ∪
     { a : subalgA' sh | ∃ i : Fin sh.r,
         a = ⟨RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matDet (R0Ring sh) i),
           mem_subalgA_matDet' sh i⟩ } ∪
     { a : subalgA' sh | ∃ (w : List (Fin sh.r)), w ≠ [] ∧
         a = ⟨RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) -
           (w.map fun i ↦ -fNu sh i).prod, mem_subalgA_matTrWord' sh w⟩ })

def r0ToT {S : RibetInput} (A : AugRelData S) : R0Ring A.shape →+* S.𝕋 :=
  MvPolynomial.eval₂Hom (Int.castRingHom S.𝕋) fun
    | R0Var.nu i => A.nu i | R0Var.coeff u l => A.coeff u l | R0Var.x p => A.xVal p

lemma specHom_mk {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    (p : R1Ring A.shape) :
    specHom hM0 A (RationalGL2.rPolyMk (R0Ring A.shape) A.shape.B0 p) = specR1Hom A p :=
  Ideal.Quotient.lift_mk _ _ _

lemma specHom_ofR0 {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    (c : R0Ring A.shape) :
    specHom hM0 A (ofR0 A.shape c) = algebraMap S.𝕋 (FractionRing S.𝕋) (r0ToT A c) := by
  have h1 : specHom hM0 A (ofR0 A.shape c) = specR0Hom A c := by
    change specHom hM0 A (RationalGL2.rPolyMk (R0Ring A.shape) A.shape.B0 (MvPolynomial.C c)) = _
    rw [specHom_mk, specR1Hom, MvPolynomial.eval₂Hom_C]
  have h2 : specR0Hom A = (algebraMap S.𝕋 (FractionRing S.𝕋)).comp (r0ToT A) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun v ↦ by cases v <;> simp [specR0Hom, r0ToT]
  rw [h1, h2, RingHom.comp_apply]

lemma specHom_matDet_mem_I {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    (i : Fin A.shape.r) :
    ∃ d : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) d =
      specHom hM0 A (RationalGL2.rPolyMk (R0Ring A.shape) A.shape.B0
        (RationalGL2.matDet (R0Ring A.shape) i)) ∧ d ∈ S.I := by
  obtain ⟨d, hd1, hd2⟩ := lemma75_det S
    ⟨ribetDeltaGen S.ρ S.ψ (A.g i), Submodule.subset_span ⟨A.g i, rfl⟩⟩
  dsimp only at hd1; refine ⟨d, ?_, hd2⟩
  let φ : R1Ring A.shape →+* FractionRing S.𝕋 :=
    (specHom hM0 A).comp (RationalGL2.rPolyMk (R0Ring A.shape) A.shape.B0).toRingHom
  change algebraMap S.𝕋 (FractionRing S.𝕋) d = φ (RationalGL2.coordMat (R0Ring A.shape) i).det
  rw [hd1, RingHom.map_det]; congr 1; ext a b
  simp [φ, RationalGL2.coordMat, specHom_mk, specR1Hom, AugRelData.rhoMat]

lemma specHom_matTrWord_mem {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    (w : List (Fin A.shape.r)) (hw : w ≠ []) :
    ∃ t : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) t =
      specHom hM0 A (RationalGL2.rPolyMk (R0Ring A.shape) A.shape.B0
        (RationalGL2.matTrWord (R0Ring A.shape) w)) ∧
      t - (w.map fun i ↦ -A.nu i).prod ∈ S.I := by
  let f : FreeAlgebra S.𝕋 (Fin A.shape.r) := (w.map (FreeAlgebra.ι S.𝕋)).prod
  have hf0 : FreeAlgebra.lift S.𝕋 (fun _ : Fin A.shape.r ↦ (0 : S.𝕋)) f = 0 := by
    obtain ⟨i, ws, rfl⟩ := List.exists_cons_of_ne_nil hw; simp [f, map_list_prod]
  obtain ⟨t, ht1, ht2⟩ := lemma75_trace_freeAlgebra S A.g f hf0
  refine ⟨t, ?_, ?_⟩
  · let φ : R1Ring A.shape →+* FractionRing S.𝕋 :=
      (specHom hM0 A).comp (RationalGL2.rPolyMk (R0Ring A.shape) A.shape.B0).toRingHom
    have htrMap (M : Matrix (Fin 2) (Fin 2) (R1Ring A.shape)) : φ M.trace = (M.map φ).trace := by
      simp only [Matrix.trace_fin_two, Matrix.map_apply]; exact φ.map_add _ _
    have htr : φ (RationalGL2.matTrWord (R0Ring A.shape) w) =
        (FreeAlgebra.lift S.𝕋 (fun i ↦ ribetDeltaGen S.ρ S.ψ (A.g i)) f).trace := by
      rw [RationalGL2.matTrWord, htrMap, matrix_map_list_prod', List.map_map]
      have hmap : w.map (fun i ↦ (RationalGL2.coordMat (R0Ring A.shape) i).map φ) =
          w.map (fun i ↦ ribetDeltaGen S.ρ S.ψ (A.g i)) :=
        List.map_inj_left.mpr fun i _ ↦ by
          ext a b; simp [φ, RationalGL2.coordMat, specHom_mk, specR1Hom, AugRelData.rhoMat]
      change ((w.map fun i ↦ (RationalGL2.coordMat (R0Ring A.shape) i).map φ).prod).trace = _
      rw [hmap]; simp [f, map_list_prod, List.map_map]
    exact ht1.trans htr.symm
  · have hprod : FreeAlgebra.lift S.𝕋
        (fun i ↦ ((S.χ (A.g i) : S.𝕋ˣ) : S.𝕋) - ((S.ψ (A.g i) : S.𝕋ˣ) : S.𝕋)) f =
        (w.map fun i ↦ -A.nu i).prod := by simp [f, map_list_prod, List.map_map, AugRelData.nu]
    rwa [hprod] at ht2

lemma specHom_fD_B0_mem_I {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    (τ : Fin A.shape.m₀) :
    ∃ t : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) t =
      specHom hM0 A (fD A.shape (A.shape.colB0 τ)) ∧ t ∈ S.I := by
  let σ := A.g (A.shape.colB0 τ)
  have hσ : σ ∈ S.𝒢v S.v₀ := A.hB0 τ
  refine ⟨((S.ξ S.v₀ ⟨σ, hσ⟩ : S.𝕋ˣ) : S.𝕋) - ((S.ψ σ : S.𝕋ˣ) : S.𝕋), ?_, S.hξ S.v₀ ⟨σ, hσ⟩⟩
  have hloc := (S.hloc S.v₀ ⟨σ, hσ⟩).2.2
  rw [hM0, inv_one, one_mul, mul_one] at hloc
  rw [fD, specHom_mk, specR1Hom, RationalGL2.matD, MvPolynomial.eval₂Hom_X', map_sub, ← hloc]
  simp [AugRelData.rhoMat, ribetDeltaGen, σ, Algebra.smul_def, Matrix.algebraMap_matrix_apply]

theorem specHom_mem_I_of_mem_idealIA {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    {a : subalgA' A.shape} (ha : a ∈ idealIA' A.shape) :
    ∃ t : S.𝕋, algebraMap S.𝕋 (FractionRing S.𝕋) t = specHom hM0 A (a : RPoly A.shape) ∧
      t ∈ S.I := by
  let S_alg : Subalgebra (R0Ring A.shape) (RPoly A.shape) :=
    { (algebraMap S.𝕋 (FractionRing S.𝕋)).range.comap (specHom hM0 A) with
      algebraMap_mem' := fun c ↦ ⟨r0ToT A c, (specHom_ofR0 hM0 A c).symm⟩ }
  have hrange : subalgA' A.shape ≤ S_alg := by
    refine Algebra.adjoin_le ?_; rintro x (⟨y, hy, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · refine (Algebra.adjoin_le ?_ : RationalGL2.traceDetSubalgebra (R0Ring A.shape) A.shape.r ≤
        S_alg.comap (RationalGL2.rPolyMk (R0Ring A.shape) A.shape.B0)) hy
      rintro _ (⟨i, rfl⟩ | ⟨w, rfl⟩)
      · obtain ⟨d, hd, _⟩ := specHom_matDet_mem_I hM0 A i; exact ⟨d, hd⟩
      · by_cases hw : w = []
        · subst hw; refine ⟨2, ?_⟩
          change algebraMap S.𝕋 (FractionRing S.𝕋) (2 : S.𝕋) =
            specHom hM0 A (RationalGL2.rPolyMk _ _ (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) _)))
          rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, map_ofNat, map_ofNat, map_ofNat]
        · obtain ⟨t, ht, _⟩ := specHom_matTrWord_mem hM0 A w hw; exact ⟨t, ht⟩
    · obtain ⟨τ₀, _, rfl⟩ := Finset.mem_image.mp hτ
      obtain ⟨t, ht, _⟩ := specHom_fD_B0_mem_I hM0 A τ₀; exact ⟨t, ht⟩
  refine Submodule.span_induction (fun x hx ↦ ?_) ⟨0, by simp, (S.I).zero_mem⟩
    (fun _ _ _ _ ⟨t₁, ht₁, hI₁⟩ ⟨t₂, ht₂, hI₂⟩ ↦
      ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂, Subalgebra.coe_add, (specHom hM0 A).map_add],
        (S.I).add_mem hI₁ hI₂⟩)
    (fun r x _ ⟨tx, htx, hIx⟩ ↦ ?_) ha
  · rcases hx with ((⟨p, rfl⟩ | ⟨τ, rfl⟩) | ⟨i, rfl⟩) | ⟨w, hw, rfl⟩
    · refine ⟨A.xVal p, ?_, S.hξ (A.placeEquiv p.1).1 ⟨A.g (A.shape.colL p), A.hL p⟩⟩
      change _ = specHom hM0 A (fX A.shape p); rw [fX, specHom_ofR0, r0ToT, MvPolynomial.eval₂Hom_X']
    · exact specHom_fD_B0_mem_I hM0 A τ
    · exact specHom_matDet_mem_I hM0 A i
    · obtain ⟨t, ht1, ht2⟩ := specHom_matTrWord_mem hM0 A w hw
      refine ⟨t - (w.map fun i ↦ -A.nu i).prod, ?_, ht2⟩
      change algebraMap S.𝕋 (FractionRing S.𝕋) (t - _) =
        specHom hM0 A (RationalGL2.rPolyMk _ _ _ - (w.map fun i ↦ -fNu A.shape i).prod)
      rw [map_sub, (specHom hM0 A).map_sub, ← ht1, ringHom_map_list_prod',
        ringHom_map_list_prod', List.map_map, List.map_map]
      congr 3; funext i
      rw [Function.comp_apply, Function.comp_apply, (specHom hM0 A).map_neg, map_neg, fNu,
        specHom_ofR0, r0ToT, MvPolynomial.eval₂Hom_X']
  · obtain ⟨tr, htr⟩ := hrange r.2
    refine ⟨tr * tx, ?_, (S.I).mul_mem_left tr hIx⟩
    rw [map_mul, htr, htx, smul_eq_mul, Subalgebra.coe_mul, (specHom hM0 A).map_mul]

def polyShortComplex (R : Type) [CommRing R] {M : RationalGL2.BMod R}
    (N : BSubcomodule R M) : ShortComplex (RationalGL2.BMod R) :=
  letI := N.instComoduleQuotient
  ShortComplex.mk
    (TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R) N.subtype)
    (TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R) N.mkQ)
    (TauCeti.Comodule.Hom.ext fun x ↦ by
      change N.mkQ (N.subtype x) = 0
      rw [N.mkQ_eq_zero_iff, TauCeti.Subcomodule.subtype_apply]; exact x.2)

lemma polyShortComplex_shortExact (R : Type) [CommRing R] [Module.Flat R (RationalGL2.OB R)]
    {M : RationalGL2.BMod R} (N : BSubcomodule R M) :
    (polyShortComplex R N).ShortExact :=
  letI := N.instComoduleQuotient
  TauCeti.ComoduleCat.shortComplex_shortExact _
    (fun x ↦ by
      let x' : M := x
      change N.mkQ x' = 0 ↔ x' ∈ Set.range N.subtype
      rw [N.mkQ_eq_zero_iff]
      exact ⟨fun hx ↦ ⟨⟨x', hx⟩, TauCeti.Subcomodule.subtype_apply N ⟨x', hx⟩⟩,
        fun ⟨a, ha⟩ ↦ ha ▸ (TauCeti.Subcomodule.subtype_apply N a ▸ a.2)⟩)
    (TauCeti.Subcomodule.subtype_injective N) (TauCeti.Subcomodule.mkQ_surjective N)

def polyShortComplexMap (R : Type) [CommRing R] {M : RationalGL2.BMod R}
    {N₁ N₂ : BSubcomodule R M} (h : N₁ ≤ N₂) :
    polyShortComplex R N₁ ⟶ polyShortComplex R N₂ :=
  letI := N₁.instComoduleQuotient; letI := N₂.instComoduleQuotient
  { τ₁ := bSubcomoduleIncl R h, τ₂ := 𝟙 M
    τ₃ := TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R)
      (N₁.liftQ N₂.mkQ fun _ hx ↦ (N₂.mkQ_eq_zero_iff _).mpr (h hx))
    comm₁₂ := TauCeti.Comodule.Hom.ext fun x ↦ by
      let x' : N₁ := x
      change N₂.subtype (TauCeti.Subcomodule.inclusion h x') = N₁.subtype x'
      rw [TauCeti.Subcomodule.subtype_apply, TauCeti.Subcomodule.inclusion_apply,
        Submodule.coe_inclusion, TauCeti.Subcomodule.subtype_apply]
    comm₂₃ := TauCeti.Comodule.Hom.ext fun x ↦ (N₁.liftQ_apply _ _ x).symm }

def polyFixedMap (R : Type) [CommRing R] {M N : RationalGL2.BMod R} (f : M ⟶ N) :
    RationalGL2.borelFixed R M → RationalGL2.borelFixed R N :=
  f.fixedMap

lemma polyFixedMap_val (R : Type) [CommRing R] {M N : RationalGL2.BMod R} (f : M ⟶ N)
    (x : RationalGL2.borelFixed R M) : (polyFixedMap R f x).1 = f x.1 :=
  TauCeti.Comodule.Hom.fixedMap_apply f x

lemma polyQuotIncl_mk (R : Type) [CommRing R] {M : RationalGL2.BMod R}
    {N₁ N₂ : BSubcomodule R M} (h : N₁ ≤ N₂) (x : M) :
    (polyShortComplexMap R h).τ₃ (Submodule.Quotient.mk x : bQuotientObj R N₁) =
      (Submodule.Quotient.mk x : bQuotientObj R N₂) := by
  let _ := N₁.instComoduleQuotient; let _ := N₂.instComoduleQuotient
  exact N₁.liftQ_apply N₂.mkQ _ x

def subcomoduleToSubmodule (R : Type) [CommRing R] {M : RationalGL2.BMod R}
    (N : BSubcomodule R M) : Submodule R M :=
  N.toSubmodule

lemma bQuotient_mk_eq_addHom (R : Type) [CommRing R] {M : RationalGL2.BMod R}
    {X : Type} [AddCommGroup X] (f : M →+ X)
    (N : BSubcomodule R M) (S : Set X) (hNS : ∀ m : M, m ∈ subcomoduleToSubmodule R N → f m ∈ S)
    {x y : M}
    (h : (Submodule.Quotient.mk x : bQuotientObj R N) = Submodule.Quotient.mk y) :
    f x - f y ∈ S := by
  rw [← f.map_sub]
  exact hNS _ ((Submodule.Quotient.eq N.toSubmodule).mp h)

lemma mem_idealJ_of_subcomoduleToSubmodule (sh : MatrixShape) (m : RPolyBMod sh)
    (hm : m ∈ subcomoduleToSubmodule ℤ (subcomoduleJ sh)) :
    (m : RPoly sh) ∈ idealJ sh :=
  hm

theorem lemma711_exists_yPoly (sh : MatrixShape)
    (hzero : (RationalGL2.borelCohomologyFunctor ℤ 1).map
      (bSubcomoduleIncl ℤ (subcomoduleJ'_le_subcomoduleJ sh)) = 0) :
    ∃ yPoly : RPoly sh, yPoly ∈ subalgA' sh ∧ yPoly - eForm sh ∈ idealJ sh := by
  have hS' := polyShortComplex_shortExact ℤ (subcomoduleJ' sh)
  have hSJ := polyShortComplex_shortExact ℤ (subcomoduleJ sh)
  let F := polyShortComplexMap ℤ (subcomoduleJ'_le_subcomoduleJ sh)
  have hnat := TauCeti.Comodule.Cohomology.δ_naturality hS' hSJ F 0 1 rfl
  have hmap0 : (RationalGL2.borelCohomologyFunctor ℤ 1).map F.τ₁ = 0 := hzero
  let z' : RationalGL2.borelFixed ℤ (RPolyModJ'BMod sh) :=
    ⟨Submodule.Quotient.mk (eForm sh), lemma77_eForm_mem_borelFixed sh⟩
  let z : RationalGL2.borelFixed ℤ (RPolyModJBMod sh) := polyFixedMap ℤ F.τ₃ z'
  let u := (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
    (RPolyModJ'BMod sh)).inv.hom z'
  have hz_eq : ((RationalGL2.borelCohomologyFunctor ℤ 0).map F.τ₃).hom u =
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJBMod sh)).inv.hom z := by
    apply (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
      (RPolyModJBMod sh)).toLinearEquiv.injective
    have hL := congrArg (fun m ↦ m.hom u)
      (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom F.τ₃)
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hL
    have hinv1 : (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJ'BMod sh)).hom.hom u = z' :=
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJ'BMod sh)).inv_hom_id_apply z'
    have hinv2 : (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJBMod sh)).hom.hom
        ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
          (RPolyModJBMod sh)).inv.hom z) = z :=
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJBMod sh)).inv_hom_id_apply z
    change (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJBMod sh)).hom.hom
        (((RationalGL2.borelCohomologyFunctor ℤ 0).map F.τ₃).hom u) =
      (TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJBMod sh)).hom.hom
        ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
          (RPolyModJBMod sh)).inv.hom z)
    erw [hL]
    change polyFixedMap ℤ F.τ₃ ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ
        (RationalGL2.OB ℤ) (RPolyModJ'BMod sh)).hom.hom u) = _
    rw [hinv1]; exact hinv2.symm
  have hδz : (TauCeti.Comodule.Cohomology.δ hSJ 0 1 rfl).hom
      ((TauCeti.Comodule.Cohomology.cohomologyZeroIso ℤ (RationalGL2.OB ℤ)
        (RPolyModJBMod sh)).inv.hom z) = 0 := by
    rw [← hz_eq]
    have h0 := congrArg (fun m ↦ m.hom u) hnat
    erw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h0
    change ((RationalGL2.borelCohomologyFunctor ℤ 1).map F.τ₁).hom
        ((TauCeti.Comodule.Cohomology.δ hS' 0 1 rfl).hom u) =
      (TauCeti.Comodule.Cohomology.δ hSJ 0 1 rfl).hom
        (((RationalGL2.borelCohomologyFunctor ℤ 0).map F.τ₃).hom u) at h0
    rw [hmap0, ModuleCat.hom_zero] at h0
    erw [LinearMap.zero_apply] at h0
    exact h0.symm
  obtain ⟨y, hy⟩ := (TauCeti.Comodule.Cohomology.δ_zero_eq_zero_iff hSJ z).mp hδz
  let y0 : RationalGL2.borelFixed ℤ (RPolyBMod sh) := y
  let yPoly : RPoly sh := y0.1
  have : Module.Free ℤ (R0Ring sh) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials (R0Var sh) ℤ)
  have hyA : yPoly ∈ subalgA' sh :=
    (RationalGL2.borelInvariants_rPoly_eq (R0Ring sh) sh.r sh.B0 yPoly).mp y0.2
  have hyJ : yPoly - eForm sh ∈ idealJ sh := by
    have hy' : polyFixedMap ℤ (polyShortComplex ℤ (subcomoduleJ sh)).g y =
        polyFixedMap ℤ F.τ₃ z' := hy
    have h1 := congrArg Subtype.val hy'
    erw [polyFixedMap_val, polyFixedMap_val] at h1
    have h2 : F.τ₃ z'.1 =
        (Submodule.Quotient.mk (eForm sh) : bQuotientObj ℤ (subcomoduleJ sh)) :=
      polyQuotIncl_mk ℤ (subcomoduleJ'_le_subcomoduleJ sh) (eForm sh)
    have h3 : (polyShortComplex ℤ (subcomoduleJ sh)).g y.1 =
        (Submodule.Quotient.mk yPoly : bQuotientObj ℤ (subcomoduleJ sh)) := rfl
    have hyval : (Submodule.Quotient.mk yPoly : bQuotientObj ℤ (subcomoduleJ sh)) =
        (Submodule.Quotient.mk (eForm sh) : bQuotientObj ℤ (subcomoduleJ sh)) :=
      h3.symm.trans (h1.trans h2)
    let idAdd : RPolyBMod sh →+ RPoly sh :=
      { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact bQuotient_mk_eq_addHom ℤ idAdd (subcomoduleJ sh) (idealJ sh)
      (mem_idealJ_of_subcomoduleToSubmodule sh) hyval
  exact ⟨yPoly, hyA, hyJ⟩

end Lib.BrumerStark.DyadicRibet.SpecializationLemmaHelper
