module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section IwahoriAlgebra
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localConv_iwahori_unit_right {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (hφ_right : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ (g * u) = φ g * localQuadCharVal F d w hwσ (u.1 0 0))
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      φ (localIwahoriTPow F d w hwσ 0) g = φ g := by
  let v := w.below F
  let I_v := localIwahori v
  rw [localConv, tsum_eq_single (QuotientGroup.mk g : GL (Fin 2) (New.LocField v) ⧸ I_v) fun r hr ↦ ?_]
  · let u := (QuotientGroup.mk g : GL (Fin 2) (New.LocField v) ⧸ I_v).out⁻¹ * g
    have hu : u ∈ I_v := QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk g))
    have hrout : (QuotientGroup.mk g : GL (Fin 2) (New.LocField v) ⧸ I_v).out = g * u⁻¹ := by
      dsimp only [u]; group
    have h0 : localIwahoriTPow F d w hwσ 0 u = localQuadCharVal F d w hwσ (u.1 0 0) := by
      change (if u ∈ I_v then _ else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hu_sq : localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 = 1 :=
      localQuadCharVal_sq w hwσ (Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero))
    have hu_inv : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = localQuadCharVal F d w hwσ (u.1 0 0) :=
      localQuadCharVal_iwahori_inv hd hd8 hσ w hwσ hram hu
    change φ (QuotientGroup.mk g).out * localIwahoriTPow F d w hwσ 0 u = φ g
    rw [h0, hrout, hφ_right u⁻¹ (I_v.inv_mem hu) g, hu_inv]
    calc φ g * localQuadCharVal F d w hwσ (u.1 0 0) * localQuadCharVal F d w hwσ (u.1 0 0)
        = φ g * localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 := by ring
      _ = φ g := by rw [hu_sq, mul_one]
  · have hr_not : r.out⁻¹ * g ∉ I_v := fun hmem ↦ hr (by
      rw [← Quotient.out_eq' r]
      exact QuotientGroup.eq.mpr hmem)
    have h0 : localIwahoriTPow F d w hwσ 0 (r.out⁻¹ * g) = 0 := by
      change (if r.out⁻¹ * g ∈ I_v then _ else 0) = 0
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hr_not
    rw [h0, mul_zero]

lemma localConv_iwahori_finite_support {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (φ₁ : GL (Fin 2) (New.LocField v) → ℂ)
    {S : Set (GL (Fin 2) (New.LocField v))} (hSc : IsCompact S)
    (hSs : ∀ g, φ₁ g ≠ 0 → g ∈ S) :
    Set.Finite {r : GL (Fin 2) (New.LocField v) ⧸ localIwahori v | φ₁ r.out ≠ 0} := by
  refine (finite_coset_of_isCompact_isOpen (localIwahori v) (isOpen_localIwahori v) hSc).subset ?_
  intro r hr
  exact ⟨1, (localIwahori v).one_mem, by simpa using hSs r.out hr⟩

lemma localConv_iwahori_add_left {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (φ₁ ψ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    {S₁ T₁ : Set (GL (Fin 2) (New.LocField v))} (hSc : IsCompact S₁) (hTc : IsCompact T₁)
    (hSs : ∀ g, φ₁ g ≠ 0 → g ∈ S₁) (hTs : ∀ g, ψ₁ g ≠ 0 → g ∈ T₁)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (localIwahori v) (fun x ↦ φ₁ x + ψ₁ x) φ₂ g =
      localConv v (localIwahori v) φ₁ φ₂ g + localConv v (localIwahori v) ψ₁ φ₂ g := by
  have h1 : Summable fun r : GL (Fin 2) (New.LocField v) ⧸ localIwahori v ↦ φ₁ r.out * φ₂ (r.out⁻¹ * g) :=
    summable_of_ne_finset_zero (s := (localConv_iwahori_finite_support v φ₁ hSc hSs).toFinset)
      fun r hr ↦ by
        have h0 : φ₁ r.out = 0 := by
          by_contra hne; exact hr ((Set.Finite.mem_toFinset _).mpr hne)
        simp [h0]
  have h2 : Summable fun r : GL (Fin 2) (New.LocField v) ⧸ localIwahori v ↦ ψ₁ r.out * φ₂ (r.out⁻¹ * g) :=
    summable_of_ne_finset_zero (s := (localConv_iwahori_finite_support v ψ₁ hTc hTs).toFinset)
      fun r hr ↦ by
        have h0 : ψ₁ r.out = 0 := by
          by_contra hne; exact hr ((Set.Finite.mem_toFinset _).mpr hne)
        simp [h0]
  simp only [localConv, add_mul]
  exact h1.tsum_add h2

lemma localConv_iwahori_add_right {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (φ₁ φ₂ ψ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    {S₁ : Set (GL (Fin 2) (New.LocField v))} (hSc : IsCompact S₁)
    (hSs : ∀ g, φ₁ g ≠ 0 → g ∈ S₁)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (localIwahori v) φ₁ (fun x ↦ φ₂ x + ψ₂ x) g =
      localConv v (localIwahori v) φ₁ φ₂ g + localConv v (localIwahori v) φ₁ ψ₂ g := by
  let F := (localConv_iwahori_finite_support v φ₁ hSc hSs).toFinset
  have hzero (f : GL (Fin 2) (New.LocField v) → ℂ) (r : GL (Fin 2) (New.LocField v) ⧸ localIwahori v)
      (hr : r ∉ F) : φ₁ r.out * f (r.out⁻¹ * g) = 0 := by
    have h0 : φ₁ r.out = 0 := by by_contra hne; exact hr ((Set.Finite.mem_toFinset _).mpr hne)
    simp [h0]
  simp only [localConv, mul_add]
  rw [tsum_eq_sum (s := F) (fun r hr ↦ by
        have h0 : φ₁ r.out = 0 := by by_contra hne; exact hr ((Set.Finite.mem_toFinset _).mpr hne)
        simp [h0]),
    tsum_eq_sum (s := F) (fun r hr ↦ hzero φ₂ r hr),
    tsum_eq_sum (s := F) (fun r hr ↦ hzero ψ₂ r hr), Finset.sum_add_distrib]

lemma localConv_iwahori_smul_left {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (c : ℂ) (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (localIwahori v) (fun x ↦ c * φ₁ x) φ₂ g =
      c * localConv v (localIwahori v) φ₁ φ₂ g := by
  simp only [localConv, mul_assoc]
  exact tsum_mul_left

lemma localConv_iwahori_smul_right {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (c : ℂ) (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (localIwahori v) φ₁ (fun x ↦ c * φ₂ x) g =
      c * localConv v (localIwahori v) φ₁ φ₂ g := by
  simp only [localConv, mul_left_comm]
  exact tsum_mul_left

lemma scalar_comm_gl {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (a : (New.LocField v)ˣ) (x : GL (Fin 2) (New.LocField v)) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a * x =
      x * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  apply Units.ext; ext i j
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h00 : (Matrix.GeneralLinearGroup.scalar (Fin 2) a).1 0 0 = (a : New.LocField v) := rfl
  have h01 : (Matrix.GeneralLinearGroup.scalar (Fin 2) a).1 0 1 = 0 := rfl
  have h10 : (Matrix.GeneralLinearGroup.scalar (Fin 2) a).1 1 0 = 0 := rfl
  have h11 : (Matrix.GeneralLinearGroup.scalar (Fin 2) a).1 1 1 = (a : New.LocField v) := rfl
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, mul_comm]

lemma localConv_iwahori_shift_left {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (c : ℂ) (φ₁ φ₂ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (h1R : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ₁ (g * u) = φ₁ g * localQuadCharVal F d w hwσ (u.1 0 0))
    (h2L : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ₂ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * φ₂ g)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F)) (shiftOp (w.below F) c φ₁) φ₂ g =
      shiftOp (w.below F) c (localConv (w.below F) (localIwahori (w.below F)) φ₁ φ₂) g := by
  let v := w.below F
  let I_v := localIwahori v
  let s_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  let e : (GL (Fin 2) (New.LocField v) ⧸ I_v) ≃ (GL (Fin 2) (New.LocField v) ⧸ I_v) :=
    { toFun := fun r ↦ s_v • r
      invFun := fun r ↦ s_v⁻¹ • r
      left_inv := fun r ↦ inv_smul_smul s_v r
      right_inv := fun r ↦ smul_inv_smul s_v r }
  rw [localConv, shiftOp, localConv, ← Equiv.tsum_eq e, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  let u := (s_v * r.out)⁻¹ * (e r).out
  have hu : u ∈ I_v := by
    have hqr : (QuotientGroup.mk r.out : GL (Fin 2) (New.LocField v) ⧸ I_v) = r := Quotient.out_eq' r
    have hqe : (QuotientGroup.mk (e r).out : GL (Fin 2) (New.LocField v) ⧸ I_v) = s_v • r :=
      Quotient.out_eq' (e r)
    have hq : (QuotientGroup.mk (s_v * r.out) : GL (Fin 2) (New.LocField v) ⧸ I_v) =
        QuotientGroup.mk (e r).out := by
      have hsm : s_v • (QuotientGroup.mk r.out : GL (Fin 2) (New.LocField v) ⧸ I_v) =
          QuotientGroup.mk (s_v * r.out) := rfl
      rw [← hsm, hqr, hqe]
    exact QuotientGroup.eq.mp hq
  have hrout : (e r).out = s_v * r.out * u := by dsimp only [u]; group
  have h1 : s_v⁻¹ * (e r).out = r.out * u := by
    rw [hrout, show s_v⁻¹ * (s_v * r.out * u) = r.out * u by group]
  have h2 : (e r).out⁻¹ * g = u⁻¹ * (r.out⁻¹ * (s_v⁻¹ * g)) := by
    rw [hrout, show (s_v * r.out * u)⁻¹ * g = u⁻¹ * (r.out⁻¹ * (s_v⁻¹ * g)) by group]
  have hu_sq : localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 = 1 :=
    localQuadCharVal_sq w hwσ (Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero))
  have hu_inv : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = localQuadCharVal F d w hwσ (u.1 0 0) :=
    localQuadCharVal_iwahori_inv hd hd8 hσ w hwσ hram hu
  dsimp only [shiftOp]
  rw [show ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer (w.below F)))⁻¹ * (e r).out) = r.out * u from h1,
    show (e r).out⁻¹ * g = u⁻¹ * (r.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer (w.below F)))⁻¹ * g)) from h2,
    h1R u hu r.out,
    h2L u⁻¹ (I_v.inv_mem hu) (r.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer (w.below F)))⁻¹ * g)),
    hu_inv]
  linear_combination (c * φ₁ r.out * φ₂ (r.out⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer (w.below F)))⁻¹ * g))) * hu_sq

lemma localConv_iwahori_shift_right {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (c : ℂ) (φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ)
    (g : GL (Fin 2) (New.LocField v)) :
    localConv v (localIwahori v) φ₁ (shiftOp v c φ₂) g =
      shiftOp v c (localConv v (localIwahori v) φ₁ φ₂) g := by
  let s_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hs_comm : ∀ x : GL (Fin 2) (New.LocField v), x * s_v⁻¹ = s_v⁻¹ * x := fun x ↦ by
    have h := scalar_comm_gl v (New.uniformizer v) x⁻¹
    calc x * s_v⁻¹ = (s_v * x⁻¹)⁻¹ := by group
      _ = (x⁻¹ * s_v)⁻¹ := by rw [h]
      _ = s_v⁻¹ * x := by group
  simp only [localConv, shiftOp, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  change φ₁ r.out * (c * φ₂ (s_v⁻¹ * (r.out⁻¹ * g))) = c * (φ₁ r.out * φ₂ (r.out⁻¹ * (s_v⁻¹ * g)))
  rw [show r.out⁻¹ * (s_v⁻¹ * g) = (r.out⁻¹ * s_v⁻¹) * g by group, hs_comm r.out⁻¹,
    mul_assoc s_v⁻¹ r.out⁻¹ g]; ring

lemma localConv_iwahori_assoc {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (φ₁ φ₂ φ₃ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (_h1L : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ₁ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * φ₁ g)
    (_h1R : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ₁ (g * u) = φ₁ g * localQuadCharVal F d w hwσ (u.1 0 0))
    (_h2L : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ₂ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * φ₂ g)
    (h2R : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ₂ (g * u) = φ₂ g * localQuadCharVal F d w hwσ (u.1 0 0))
    (h3L : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ₃ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * φ₃ g)
    {S₁ S₂ : Set (GL (Fin 2) (New.LocField (w.below F)))}
    (hS1c : IsCompact S₁) (hS2c : IsCompact S₂)
    (hS1s : ∀ g, φ₁ g ≠ 0 → g ∈ S₁) (hS2s : ∀ g, φ₂ g ≠ 0 → g ∈ S₂)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      (localConv (w.below F) (localIwahori (w.below F)) φ₁ φ₂) φ₃ g =
    localConv (w.below F) (localIwahori (w.below F))
      φ₁ (localConv (w.below F) (localIwahori (w.below F)) φ₂ φ₃) g := by
  let v := w.below F
  let I_v := localIwahori v
  let F₁ := (localConv_iwahori_finite_support v φ₁ hS1c hS1s).toFinset
  let F₂ := (localConv_iwahori_finite_support v φ₂ hS2c hS2s).toFinset
  let F₁₂ := (localConv_iwahori_finite_support v (localConv v I_v φ₁ φ₂) (hS1c.mul hS2c)
    (fun x hx ↦ localConv_support_mul v I_v φ₁ φ₂ hS1s hS2s hx)).toFinset
  have hzero₁ (r : GL (Fin 2) (New.LocField v) ⧸ I_v) (hr : r ∉ F₁) :
      ∀ ψ : GL (Fin 2) (New.LocField v) → ℂ, φ₁ r.out * ψ (r.out⁻¹ * g) = 0 := fun ψ ↦ by
    have h0 : φ₁ r.out = 0 := by by_contra hne; exact hr ((Set.Finite.mem_toFinset _).mpr hne)
    simp [h0]
  have hzero₁₂ (r : GL (Fin 2) (New.LocField v) ⧸ I_v) (hr : r ∉ F₁₂) :
      localConv v I_v φ₁ φ₂ r.out * φ₃ (r.out⁻¹ * g) = 0 := by
    have h0 : localConv v I_v φ₁ φ₂ r.out = 0 := by
      by_contra hne; exact hr ((Set.Finite.mem_toFinset _).mpr hne)
    simp [h0]
  have hχ_inv (u : GL (Fin 2) (New.LocField v)) (hu : u ∈ I_v) :
      localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = localQuadCharVal F d w hwσ (u.1 0 0) :=
    localQuadCharVal_iwahori_inv hd hd8 hσ w hwσ hram hu
  have hLHS : localConv v I_v (localConv v I_v φ₁ φ₂) φ₃ g =
      ∑ r₁ ∈ F₁, ∑ r₂ ∈ F₂, φ₁ r₁.out * φ₂ r₂.out * φ₃ ((r₁.out * r₂.out)⁻¹ * g) := by
    classical
    let F_all : Finset (GL (Fin 2) (New.LocField v) ⧸ I_v) :=
      F₁₂ ∪ F₁.biUnion fun r₁ ↦ F₂.image fun r₂ ↦
        (QuotientGroup.mk (r₁.out * r₂.out) : GL (Fin 2) (New.LocField v) ⧸ I_v)
    rw [localConv, tsum_eq_sum (s := F₁₂) hzero₁₂,
      Finset.sum_subset Finset.subset_union_left (fun r _ hnot ↦ hzero₁₂ r hnot)]
    have hinner (r : GL (Fin 2) (New.LocField v) ⧸ I_v) :
        localConv v I_v φ₁ φ₂ r.out * φ₃ (r.out⁻¹ * g) =
          ∑ r₁ ∈ F₁, (φ₁ r₁.out * φ₂ (r₁.out⁻¹ * r.out)) * φ₃ (r.out⁻¹ * g) := by
      rw [localConv, tsum_eq_sum (s := F₁) (fun r₁ hr₁ ↦ by
        have h0 : φ₁ r₁.out = 0 := by by_contra hne; exact hr₁ ((Set.Finite.mem_toFinset _).mpr hne)
        simp [h0]), Finset.sum_mul]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
    let e₁ : (GL (Fin 2) (New.LocField v) ⧸ I_v) ≃ (GL (Fin 2) (New.LocField v) ⧸ I_v) :=
      { toFun := fun r ↦ r₁.out⁻¹ • r
        invFun := fun r ↦ r₁.out • r
        left_inv := fun r ↦ smul_inv_smul r₁.out r
        right_inv := fun r ↦ inv_smul_smul r₁.out r }
    have hbi_r (r : GL (Fin 2) (New.LocField v) ⧸ I_v) :
        let r₂ := e₁ r
        let u := r₂.out⁻¹ * (r₁.out⁻¹ * r.out)
        (φ₁ r₁.out * φ₂ (r₁.out⁻¹ * r.out)) * φ₃ (r.out⁻¹ * g) =
          φ₁ r₁.out * φ₂ r₂.out * φ₃ ((r₁.out * r₂.out)⁻¹ * g) := by
      intro r₂ u
      have hu : u ∈ I_v := by
        have hqr : (QuotientGroup.mk r.out : GL (Fin 2) (New.LocField v) ⧸ I_v) = r := Quotient.out_eq' r
        have hqe : (QuotientGroup.mk r₂.out : GL (Fin 2) (New.LocField v) ⧸ I_v) = r₁.out⁻¹ • r :=
          Quotient.out_eq' r₂
        have hq : (QuotientGroup.mk (r₁.out⁻¹ * r.out) : GL (Fin 2) (New.LocField v) ⧸ I_v) =
            QuotientGroup.mk r₂.out := by
          have hsm : r₁.out⁻¹ • (QuotientGroup.mk r.out : GL (Fin 2) (New.LocField v) ⧸ I_v) =
              QuotientGroup.mk (r₁.out⁻¹ * r.out) := rfl
          rw [← hsm, hqr, hqe]
        exact QuotientGroup.eq.mp hq.symm
      have h1 : r₁.out⁻¹ * r.out = r₂.out * u := by dsimp only [u]; group
      have h2 : r.out⁻¹ * g = u⁻¹ * ((r₁.out * r₂.out)⁻¹ * g) := by
        calc r.out⁻¹ * g = (r₁.out⁻¹ * r.out)⁻¹ * (r₁.out⁻¹ * g) := by group
          _ = (r₂.out * u)⁻¹ * (r₁.out⁻¹ * g) := by rw [h1]
          _ = u⁻¹ * ((r₁.out * r₂.out)⁻¹ * g) := by group
      have hu_sq : localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 = 1 :=
        localQuadCharVal_sq w hwσ (Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero))
      rw [h1, h2, h2R u hu, h3L u⁻¹ (I_v.inv_mem hu), hχ_inv u hu]
      calc φ₁ r₁.out * (φ₂ r₂.out * localQuadCharVal F d w hwσ (u.1 0 0)) *
            (localQuadCharVal F d w hwσ (u.1 0 0) * φ₃ ((r₁.out * r₂.out)⁻¹ * g))
          = φ₁ r₁.out * φ₂ r₂.out * φ₃ ((r₁.out * r₂.out)⁻¹ * g) *
              localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 := by ring
        _ = _ := by rw [hu_sq, mul_one]
    have hF2_sub : F₂ ⊆ F_all.image e₁ := fun r₂ hr₂ ↦ by
      refine Finset.mem_image.mpr ⟨QuotientGroup.mk (r₁.out * r₂.out), ?_, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r₁, hr₁, Finset.mem_image.mpr ⟨r₂, hr₂, rfl⟩⟩)
      · change r₁.out⁻¹ • (QuotientGroup.mk (r₁.out * r₂.out) : GL (Fin 2) (New.LocField v) ⧸ I_v) = r₂
        change (QuotientGroup.mk (r₁.out⁻¹ * (r₁.out * r₂.out)) : GL (Fin 2) (New.LocField v) ⧸ I_v) = r₂
        rw [inv_mul_cancel_left]
        exact Quotient.out_eq' r₂
    calc ∑ r ∈ F_all, (φ₁ r₁.out * φ₂ (r₁.out⁻¹ * r.out)) * φ₃ (r.out⁻¹ * g)
        = ∑ r ∈ F_all, φ₁ r₁.out * φ₂ (e₁ r).out * φ₃ ((r₁.out * (e₁ r).out)⁻¹ * g) :=
            Finset.sum_congr rfl fun r _ ↦ hbi_r r
      _ = ∑ r₂ ∈ F_all.image e₁, φ₁ r₁.out * φ₂ r₂.out * φ₃ ((r₁.out * r₂.out)⁻¹ * g) :=
            (Finset.sum_image (f := fun r₂ : GL (Fin 2) (New.LocField v) ⧸ I_v ↦
              φ₁ r₁.out * φ₂ r₂.out * φ₃ ((r₁.out * r₂.out)⁻¹ * g)) fun _ _ _ _ h ↦ e₁.injective h).symm
      _ = ∑ r₂ ∈ F₂, φ₁ r₁.out * φ₂ r₂.out * φ₃ ((r₁.out * r₂.out)⁻¹ * g) := by
            refine (Finset.sum_subset hF2_sub fun r₂ _ hnot ↦ ?_).symm
            have h0 : φ₂ r₂.out = 0 := by
              by_contra hne
              exact hnot ((Set.Finite.mem_toFinset (localConv_iwahori_finite_support v φ₂ hS2c hS2s)).mpr hne)
            simp [h0]
  have hRHS : localConv v I_v φ₁ (localConv v I_v φ₂ φ₃) g =
      ∑ r₁ ∈ F₁, ∑ r₂ ∈ F₂, φ₁ r₁.out * φ₂ r₂.out * φ₃ ((r₁.out * r₂.out)⁻¹ * g) := by
    rw [localConv, tsum_eq_sum (s := F₁) (fun r₁ hr₁ ↦ hzero₁ r₁ hr₁ _)]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [localConv, tsum_eq_sum (s := F₂) (fun r₂ hr₂ ↦ by
      have h0 : φ₂ r₂.out = 0 := by by_contra hne; exact hr₂ ((Set.Finite.mem_toFinset _).mpr hne)
      simp [h0]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [show r₂.out⁻¹ * (r₁.out⁻¹ * g) = (r₁.out * r₂.out)⁻¹ * g by group]; ring
  rw [hLHS, hRHS]

noncomputable def localIwahoriU1Pow (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    ℕ → GL (Fin 2) (New.LocField (w.below F)) → ℂ
  | 0 => localIwahoriTPow F d w hwσ 0
  | n + 1 => localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU1 F d w hwσ) (localIwahoriU1Pow F d w hwσ n)

noncomputable def localIwahoriU2Pow (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    ℕ → GL (Fin 2) (New.LocField (w.below F)) → ℂ
  | 0 => localIwahoriTPow F d w hwσ 0
  | n + 1 => localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU2 F d w hwσ) (localIwahoriU2Pow F d w hwσ n)

noncomputable def iwahoriPsi (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (k : ℕ) (g : GL (Fin 2) (New.LocField (w.below F))) : ℂ :=
  ∑ a ∈ Finset.range (k + 1),
    localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a)) g

lemma localIwahoriU_support {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    let v := w.below F
    let I_v := localIwahori v
    let d₁ : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
        (by simp [Matrix.det_diagonal])
    let d₂ : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
        (by simp [Matrix.det_diagonal])
    (IsCompact (DoubleCoset.doubleCoset d₁ (I_v : Set _) I_v) ∧
      ∀ g, localIwahoriU1 F d w hwσ g ≠ 0 → g ∈ DoubleCoset.doubleCoset d₁ (I_v : Set _) I_v) ∧
    (IsCompact (DoubleCoset.doubleCoset d₂ (I_v : Set _) I_v) ∧
      ∀ g, localIwahoriU2 F d w hwσ g ≠ 0 → g ∈ DoubleCoset.doubleCoset d₂ (I_v : Set _) I_v) := by
  intro v I_v d₁ d₂
  refine ⟨⟨doubleCoset_isCompact d₁ (isCompact_localIwahori v), fun g hg ↦ ?_⟩,
      ⟨doubleCoset_isCompact d₂ (isCompact_localIwahori v), fun g hg ↦ ?_⟩⟩
  · by_contra hnot
    dsimp only [localIwahoriU1] at hg
    split_ifs at hg with h
    · exact hnot (by convert h)
    · exact hg rfl
  · by_contra hnot
    dsimp only [localIwahoriU2] at hg
    split_ifs at hg with h
    · exact hnot (by convert h)
    · exact hg rfl

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
