module

public import Lib.General.Groups.RationalGL2.CohomologyBaseChange
public import Lib.General.Groups.RationalGL2.ExtCohomology
public import Lib.General.Groups.RationalGL2.MatrixDetQuotient
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Lib.General.Groups.RationalGL2.MatrixCoordProps
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Helper part 1 for `DonkinFFT`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace DonkinFFTHelper

universe u

section

variable (R₀ : Type u) [CommRing R₀]

/-- Evaluation of a noncommutative polynomial `p ∈ R₀⟨X₀, ..., X_{r-1}⟩` at the generic `2 × 2`
matrices `ρ₀, ..., ρ_{r-1}`. -/
noncomputable def evalCoordMat {r : ℕ} :
    FreeAlgebra R₀ (Fin r) →ₐ[R₀] Matrix (Fin 2) (Fin 2) (matrixCoordRing R₀ r) :=
  FreeAlgebra.lift R₀ (coordMat R₀)

lemma freeAlgebra_mem_span_words {r : ℕ} (p : FreeAlgebra R₀ (Fin r)) :
    p ∈ Submodule.span R₀ (Set.range fun l : List (Fin r) ↦ (l.map (FreeAlgebra.ι R₀)).prod) := by
  let M : Submodule R₀ (FreeAlgebra R₀ (Fin r)) :=
    Submodule.span R₀ (Set.range fun l : List (Fin r) ↦ (l.map (FreeAlgebra.ι R₀)).prod)
  have h1 : (1 : FreeAlgebra R₀ (Fin r)) ∈ M :=
    Submodule.subset_span ⟨[], by simp⟩
  have hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := fun a ha b hb ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact M.add_mem hx hy)
      (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact M.smul_mem c hx) ha
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [mul_add]; exact M.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact M.smul_mem c hu) hb
    rcases hx with ⟨l₁, rfl⟩; rcases hy with ⟨l₂, rfl⟩
    exact Submodule.subset_span ⟨l₁ ++ l₂, by simp⟩
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem c h1
  | grade1 i => exact Submodule.subset_span ⟨[i], by simp⟩
  | add _ _ ha hb => exact M.add_mem ha hb
  | mul _ _ ha hb => exact hmul _ ha _ hb

/-- `tr(p(ρ₁, ..., ρᵣ))` lies in `traceDetSubalgebra R₀ r` for every noncommutative polynomial `p`. -/
theorem trace_evalCoordMat_mem_traceDetSubalgebra {r : ℕ} (p : FreeAlgebra R₀ (Fin r)) :
    (evalCoordMat R₀ p).trace ∈ traceDetSubalgebra R₀ r := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by
      rw [map_add, Matrix.trace_add]
      exact (traceDetSubalgebra R₀ r).add_mem hx hy)
    (fun c x _ hx ↦ by
      rw [map_smul, Matrix.trace_smul]
      exact (traceDetSubalgebra R₀ r).smul_mem hx c)
    (freeAlgebra_mem_span_words R₀ p)
  rcases hx with ⟨l, rfl⟩
  have heval : evalCoordMat R₀ ((l.map (FreeAlgebra.ι R₀)).prod) = (l.map (coordMat R₀)).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    ext i
    simp [evalCoordMat]
  rw [heval]
  exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

lemma matrix_fin_two_det_add {S : Type*} [CommRing S] (A B : Matrix (Fin 2) (Fin 2) S) :
    (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- `det(p(ρ₁, ..., ρᵣ))` lies in `traceDetSubalgebra R₀ r` for every noncommutative polynomial `p`
(via `det(A + B) = det A + det B + tr(A) tr(B) - tr(AB)` and `det(AB) = det A · det B`). -/
theorem det_evalCoordMat_mem_traceDetSubalgebra {r : ℕ} (p : FreeAlgebra R₀ (Fin r)) :
    (evalCoordMat R₀ p).det ∈ traceDetSubalgebra R₀ r := by
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    have hdet : (algebraMap R₀ (Matrix (Fin 2) (Fin 2) (matrixCoordRing R₀ r)) c).det =
        algebraMap R₀ (matrixCoordRing R₀ r) (c ^ 2) := by
      simp [Matrix.algebraMap_matrix_apply, Matrix.det_fin_two, sq]
    rw [hdet]
    exact (traceDetSubalgebra R₀ r).algebraMap_mem (c ^ 2)
  | grade1 i =>
    rw [evalCoordMat, FreeAlgebra.lift_ι_apply]
    exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  | add a b ha hb =>
    rw [map_add, matrix_fin_two_det_add]
    have hta := trace_evalCoordMat_mem_traceDetSubalgebra R₀ a
    have htb := trace_evalCoordMat_mem_traceDetSubalgebra R₀ b
    have htab := trace_evalCoordMat_mem_traceDetSubalgebra R₀ (a * b)
    rw [map_mul] at htab
    exact (traceDetSubalgebra R₀ r).sub_mem
      ((traceDetSubalgebra R₀ r).add_mem ((traceDetSubalgebra R₀ r).add_mem ha hb)
        ((traceDetSubalgebra R₀ r).mul_mem hta htb)) htab
  | mul a b ha hb =>
    rw [map_mul, Matrix.det_mul]
    exact (traceDetSubalgebra R₀ r).mul_mem ha hb

end

abbrev degToPoly {R : Type u} [CommRing R] {r d : ℕ} (p : matrixCoordDegObj R r d) :
    matrixCoordRing R r := p.1

lemma mem_gl2Fixed_matrixCoordExtObj_iff (R : Type u) [CommRing R] (R₀ : Type u)
    [CommRing R₀] [Algebra R R₀] {r : ℕ} (f : matrixCoordRing R₀ r) :
    (f : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r) ↔
      matrixCoordCoactAlgHom R R₀ r f =
        (f : matrixCoordExtObj R R₀ r) ⊗ₜ[R] (1 : OGL2 R) :=
  TauCeti.Comodule.mem_fixedSubcomodule (M := matrixCoordExtObj R R₀ r)

/-- Every element of `traceDetSubalgebra R₀ r` is `GL₂`-invariant in `R₀[M₂ʳ]`. -/
theorem traceDetSubalgebra_le_fixed (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) {f : matrixCoordRing R₀ r} (hf : f ∈ traceDetSubalgebra R₀ r) :
    (f : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r) := by
  let F : Subalgebra R₀ (matrixCoordRing R₀ r) :=
    { carrier := { x : matrixCoordRing R₀ r |
        (x : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r) }
      mul_mem' := fun {x y} hx hy ↦ by
        change (x : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r) at hx
        change (y : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r) at hy
        change (x * y : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r)
        rw [mem_gl2Fixed_matrixCoordExtObj_iff] at hx hy ⊢
        rw [map_mul, hx, hy]
        exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one])
      one_mem' := by
        change ((1 : matrixCoordRing R₀ r) : matrixCoordExtObj R R₀ r) ∈
          gl2Fixed R (matrixCoordExtObj R R₀ r)
        rw [mem_gl2Fixed_matrixCoordExtObj_iff, map_one]
        rfl
      add_mem' := fun {x y} hx hy ↦
        (gl2Fixed R (matrixCoordExtObj R R₀ r)).toSubmodule.add_mem hx hy
      zero_mem' := (gl2Fixed R (matrixCoordExtObj R R₀ r)).toSubmodule.zero_mem
      algebraMap_mem' := fun c ↦ by
        change (MvPolynomial.C c : matrixCoordExtObj R R₀ r) ∈
          gl2Fixed R (matrixCoordExtObj R R₀ r)
        rw [mem_gl2Fixed_matrixCoordExtObj_iff]
        exact matrixCoordCoactAlgHom_C R R₀ r c }
  refine (Algebra.adjoin_le (A := matrixCoordRing R₀ r) (S := F) ?_) hf
  rintro x (⟨i, rfl⟩ | ⟨w, rfl⟩)
  · exact mem_fixedSubcomodule_matDet R R₀ i
  · exact mem_fixedSubcomodule_matTrWord R R₀ w

lemma homogeneousComponent_mem_gl2Fixed (R : Type u) [CommRing R] (R₀ : Type u)
    [CommRing R₀] [Algebra R R₀] {r : ℕ} {f : matrixCoordRing R₀ r}
    (hf : (f : matrixCoordExtObj R R₀ r) ∈ gl2Fixed R (matrixCoordExtObj R R₀ r)) (d : ℕ) :
    (MvPolynomial.homogeneousComponent d f : matrixCoordExtObj R R₀ r) ∈
      gl2Fixed R (matrixCoordExtObj R R₀ r) := by
  rw [mem_gl2Fixed_matrixCoordExtObj_iff] at hf ⊢
  let π : matrixCoordRing R₀ r →ₗ[R] matrixCoordRing R₀ r :=
    (MvPolynomial.homogeneousComponent d : matrixCoordRing R₀ r →ₗ[R₀] _).restrictScalars R
  have hpi : ∀ (e : ℕ) (z : matrixCoordRing R₀ r ⊗[R] OGL2 R),
      z ∈ LinearMap.range (((MvPolynomial.homogeneousSubmodule (Fin r × Fin 2 × Fin 2) R₀ e).restrictScalars R).subtype.rTensor (OGL2 R)) →
      π.rTensor (OGL2 R) z = if e = d then z else 0 := by
    rintro e _ ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | add _ _ ha hb =>
      rw [map_add, map_add, ha, hb]
      split_ifs <;> simp
    | tmul q g =>
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, LinearMap.coe_restrictScalars, π]
      have hq : MvPolynomial.homogeneousComponent d q.1 = if e = d then q.1 else 0 := by
        have hq' : q.1 ∈ MvPolynomial.homogeneousSubmodule (Fin r × Fin 2 × Fin 2) R₀ e := q.2
        simpa [eq_comm] using
          (MvPolynomial.homogeneousComponent_of_mem hq' :
            MvPolynomial.homogeneousComponent d q.1 = if d = e then q.1 else 0)
      rw [hq]
      split_ifs <;> simp
  let N := max d f.totalDegree + 1
  have hsum : f = ∑ e ∈ Finset.range N, MvPolynomial.homogeneousComponent e f := by
    have h := MvPolynomial.sum_homogeneousComponent f
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right d f.totalDegree)))
      (fun e _ he ↦ MvPolynomial.homogeneousComponent_eq_zero _ _ (by
        rw [Finset.mem_range, not_lt] at he; exact he))] at h
    exact h.symm
  have hL : π.rTensor (OGL2 R) (matrixCoordCoactAlgHom R R₀ r f) =
      matrixCoordCoactAlgHom R R₀ r (MvPolynomial.homogeneousComponent d f) := by
    conv_lhs => rw [hsum]
    rw [map_sum, map_sum, Finset.sum_eq_single d]
    · simp [hpi d _ (matrixCoordCoact_mem_deg R R₀ r d _
        (MvPolynomial.homogeneousComponent_isHomogeneous d f))]
    · intro e _ hed
      simp [hpi e _ (matrixCoordCoact_mem_deg R R₀ r e _
        (MvPolynomial.homogeneousComponent_isHomogeneous e f)), hed]
    · intro hd
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left d f.totalDegree))) hd
  have hR := congrArg (π.rTensor (OGL2 R)) hf
  rw [hL, LinearMap.rTensor_tmul] at hR
  exact hR

lemma detPrefixDegSubcomodule_zero_eq_bot (k : Type u) [Field k] (r d : ℕ) :
    detPrefixDegSubcomodule k r 0 d = ⊥ := by
  cases d with
  | zero => rfl
  | succ d₁ =>
    cases d₁ with
    | zero => rfl
    | succ d' =>
      ext x
      change x ∈ (detPrefixDegSubcomodule k r 0 (d' + 2)).toSubmodule ↔
        x ∈ (⊥ : TauCeti.Subcomodule k (OGL2 k) (matrixCoordDegObj k r (d' + 2))).toSubmodule
      simp only [detPrefixDegSubcomodule, TauCeti.Subcomodule.iSup_toSubmodule,
        TauCeti.Subcomodule.bot_toSubmodule]
      rw [iSup₂_eq_bot.mpr fun i hi ↦ absurd hi (Nat.not_lt_zero _)]

lemma stepProj_mk (k : Type u) [Field k] (r m d : ℕ) (p : matrixCoordDegObj k r d) :
    matrixCoordQuotDetStepProj k r m d (Submodule.Quotient.mk p) =
      (Submodule.Quotient.mk p : matrixCoordQuotDetDegObj k r (m + 1) d) := by
  dsimp only [matrixCoordQuotDetStepProj]
  erw [TauCeti.Subcomodule.liftQ_apply]
  rfl

lemma stepProj_fixedMap_surj_of_bot (k : Type u) [Field k] (r m d : ℕ)
    (h1 : detPrefixDegSubcomodule k r m d = ⊥)
    (h2 : detPrefixDegSubcomodule k r (m + 1) d = ⊥) :
    Function.Surjective (matrixCoordQuotDetStepProj k r m d).fixedMap := by
  let _ := (detPrefixDegSubcomodule k r m d).instComoduleQuotient
  let _ := (detPrefixDegSubcomodule k r (m + 1) d).instComoduleQuotient
  intro y
  obtain ⟨p, hp⟩ := (detPrefixDegSubcomodule k r (m + 1) d).mkQ_surjective y.1
  have hinj : Function.Injective (matrixCoordQuotDetStepProj k r m d) := fun a b hab ↦ by
    obtain ⟨pa, rfl⟩ := (detPrefixDegSubcomodule k r m d).mkQ_surjective a
    obtain ⟨pb, rfl⟩ := (detPrefixDegSubcomodule k r m d).mkQ_surjective b
    change (matrixCoordQuotDetStepProj k r m d) (Submodule.Quotient.mk pa) =
      (matrixCoordQuotDetStepProj k r m d) (Submodule.Quotient.mk pb) at hab
    rw [stepProj_mk, stepProj_mk] at hab
    erw [Submodule.Quotient.eq] at hab ⊢
    rwa [h2, ← h1] at hab
  have hmk : (matrixCoordQuotDetStepProj k r m d) (Submodule.Quotient.mk p) = y.1 := by
    rw [stepProj_mk]; exact hp
  exact ⟨⟨_, (TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective
      (matrixCoordQuotDetStepProj k r m d) hinj _).mp (hmk ▸ y.2)⟩,
    Subtype.ext (by rw [TauCeti.Comodule.Hom.fixedMap_apply]; exact hmk)⟩

lemma stepProj_fixedMap_surjective (k : Type u) [Field k] (r m d : ℕ) (hm : m < r) :
    Function.Surjective (matrixCoordQuotDetStepProj k r m d).fixedMap := by
  cases d with
  | zero => exact stepProj_fixedMap_surj_of_bot k r m 0 rfl rfl
  | succ d₁ =>
    cases d₁ with
    | zero => exact stepProj_fixedMap_surj_of_bot k r m 1 rfl rfl
    | succ d' =>
      obtain ⟨f, hcomp, hS, _⟩ := exists_shortExact_matrixCoordQuotDet k r m d' hm
      let S := ShortComplex.mk f (matrixCoordQuotDetStepProj k r m (d' + 2)) hcomp
      have hH1 := gl2Cohomology_isZero_of_hasGoodFiltration k
        (hasGoodFiltration_matrixCoordQuotDet k r m d') Nat.one_pos
      have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        (TauCeti.Comodule.Cohomology.mapShortComplex₃_exact (R := k) (H := OGL2 k) hS (i := 0) (j := 1) rfl)
      intro y
      let yH : gl2Cohomology k S.X₃ 0 :=
        (TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) S.X₃).inv.hom y
      have hy0 : (TauCeti.Comodule.Cohomology.δ (R := k) (H := OGL2 k) hS 0 1 rfl).hom yH = 0 := by
        simpa using LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 ((Limits.IsZero.iff_id_eq_zero _).1 hH1))
          ((TauCeti.Comodule.Cohomology.δ (R := k) (H := OGL2 k) hS 0 1 rfl).hom yH)
      obtain ⟨xH, hxH⟩ := (hex yH).mp hy0
      let xH' : gl2Cohomology k S.X₂ 0 := xH
      refine ⟨(TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) S.X₂).hom.hom xH', ?_⟩
      have hnat := (congrArg (fun φ : gl2Cohomology k S.X₂ 0 ⟶ _ ↦ φ.hom xH')
        (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom
          (R := k) (H := OGL2 k) (matrixCoordQuotDetStepProj k r m (d' + 2)))).symm
      change (matrixCoordQuotDetStepProj k r m (d' + 2)).fixedMap
        ((TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) S.X₂).hom.hom xH') =
        (TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) S.X₃).hom.hom
          (((gl2CohomologyFunctor k 0).map (matrixCoordQuotDetStepProj k r m (d' + 2))).hom xH') at hnat
      rw [hnat, show ((gl2CohomologyFunctor k 0).map (matrixCoordQuotDetStepProj k r m (d' + 2))).hom xH' = yH from hxH]
      change ((TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) S.X₃).inv ≫
        (TauCeti.Comodule.Cohomology.cohomologyZeroIso k (OGL2 k) S.X₃).hom).hom y = y
      rw [Iso.inv_hom_id, ModuleCat.id_apply]

lemma lift_gl2Fixed_matrixCoordQuotDet (k : Type u) [Field k] (r m d : ℕ) (hm : m ≤ r)
    (u : gl2Fixed k (matrixCoordQuotDetDegObj k r m d)) :
    ∃ p : gl2Fixed k (matrixCoordDegObj k r d),
      (Submodule.Quotient.mk p.1 : matrixCoordQuotDetDegObj k r m d) = u.1 := by
  induction m with
  | zero =>
    let _ := (detPrefixDegSubcomodule k r 0 d).instComoduleQuotient
    obtain ⟨p, hp⟩ := (detPrefixDegSubcomodule k r 0 d).mkQ_surjective u.1
    let qHom : matrixCoordDegObj k r d ⟶ matrixCoordQuotDetDegObj k r 0 d :=
      TauCeti.ComoduleCat.ofHom k (OGL2 k) (detPrefixDegSubcomodule k r 0 d).mkQ
    have hinj : Function.Injective qHom := fun a b hab ↦ by
      change (Submodule.Quotient.mk a : _ ⧸ (detPrefixDegSubcomodule k r 0 d).toSubmodule) =
        Submodule.Quotient.mk b at hab
      rw [Submodule.Quotient.eq, detPrefixDegSubcomodule_zero_eq_bot] at hab
      exact sub_eq_zero.mp hab
    exact ⟨⟨p, (TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective qHom hinj p).mp
      (by convert u.2; exact hp)⟩, hp⟩
  | succ m ih =>
    obtain ⟨v, hv⟩ := stepProj_fixedMap_surjective k r m d hm u
    obtain ⟨p, hp⟩ := ih (Nat.le_of_lt hm) v
    have hv' : (matrixCoordQuotDetStepProj k r m d) v.1 = u.1 := by
      simpa [TauCeti.Comodule.Hom.fixedMap_apply] using congrArg Subtype.val hv
    exact ⟨p, by rw [← hv', ← hp, stepProj_mk]⟩

end DonkinFFTHelper

end RationalGL2
