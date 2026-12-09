module

public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalQSeriesAlgClosed
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `FormalQSeries` Linear-Algebra Descent and `ζ_{p^e}`-Free `K₁` Subfield

`FormalQSeries` linear-algebra foundations for constructing the `ζ_{p^e}`-free `K₁`
subfield inside `L_{c₀}`:
1. `mapFracFormalQSeries`: injective functorial map
   `Frac(FormalQSeries F M A) →+* Frac(FormalQSeries F M B)` along any injective field hom `A →+* B`.
2. `mem_range_of_qExp_linear_descent`: any element of the `K_big`-compositum of `qL(L)` inside
   `Frac(FormalQSeries F M K_big)` whose `q`-expansion descends to `E` (where `E →+* L` and
   `qL(L) ⊆ Frac(FormalQSeries F M E)`) lies in `qL(L)`.
3. `exactK1IntermediateField`, `exactK1Action`, and `isAlgClosedIn_exactK1`: constructs
   `K₁ := {y ∈ K_full | qL y ∈ Frac(FormalQSeries F M K₀)}` with `K₀` algebraically closed in `K₁`
   (eliminating `ζ_{p^e}` and spurious constant-field extensions).
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section FormalQSeriesDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Injectivity of `TateCuspData.mapFormalQSeries f` for any injective ring hom `f : A →+* B`. -/
theorem mapFormalQSeries_injective {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (TateCuspData.mapFormalQSeries (F := F) (M := M) f) := fun _ _ hxy ↦
  FormalQSeries.ext <| funext fun ν ↦ hf (congrArg (fun s : FormalQSeries F M B ↦ s.coeff ν) hxy)

/-- Functorial field embedding `Frac(FormalQSeries F M A) →+* Frac(FormalQSeries F M B)` induced
by an injective field hom `f : A →+* B`. -/
def mapFracFormalQSeries (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {A B : Type*} [Field A] [Field B] {f : A →+* B} (hf : Function.Injective f) :
    letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
    FractionRing (FormalQSeries F M A) →+* FractionRing (FormalQSeries F M B) :=
  letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
  IsFractionRing.lift (g := (algebraMap (FormalQSeries F M B) _).comp
      (TateCuspData.mapFormalQSeries (F := F) (M := M) f))
    ((IsFractionRing.injective (FormalQSeries F M B) _).comp (mapFormalQSeries_injective hf))

theorem mapFracFormalQSeries_algebraMap (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {A B : Type*} [Field A] [Field B] {f : A →+* B} (hf : Function.Injective f)
    (s : FormalQSeries F M A) :
    letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
    mapFracFormalQSeries M hf (algebraMap (FormalQSeries F M A) _ s) =
      algebraMap (FormalQSeries F M B) _ (TateCuspData.mapFormalQSeries f s) := by
  let : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
  let g : FormalQSeries F M A →+* FractionRing (FormalQSeries F M B) :=
    (algebraMap (FormalQSeries F M B) _).comp (TateCuspData.mapFormalQSeries (F := F) (M := M) f)
  exact IsFractionRing.lift_algebraMap (A := FormalQSeries F M A)
    (K := FractionRing (FormalQSeries F M A)) (g := g)
    ((IsFractionRing.injective (FormalQSeries F M B) _).comp (mapFormalQSeries_injective hf)) s

theorem mapFracFormalQSeries_constHom (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {A B : Type*} [Field A] [Field B] {f : A →+* B} (hf : Function.Injective f) (a : A) :
    letI : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
    mapFracFormalQSeries M hf (algebraMap (FormalQSeries F M A) _ (FormalQSeries.constHom a)) =
      algebraMap (FormalQSeries F M B) _ (FormalQSeries.constHom (f a)) := by
  classical
  let : IsDomain (FormalQSeries F M A) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M B) := isDomain_formalQSeries
  rw [mapFracFormalQSeries_algebraMap]
  congr 1; apply FormalQSeries.ext; funext ν
  change f (if ν = PosSupport.zero M then a else 0) = if ν = PosSupport.zero M then f a else 0
  split_ifs <;> simp

private lemma coeff_finset_sum {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → FormalQSeries F M R)
    (ν : PosSupport M) : (∑ i ∈ s, f i).coeff ν = ∑ i ∈ s, (f i).coeff ν := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((f a).coeff ν + ·) ih

private lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma constHom_mul_coeff_eq {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] (c : R) (s : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom c * s).coeff ν = c * s.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν,
      (if p.1 = PosSupport.zero M then c else 0) * s.coeff p.2 = c * s.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · simp
  · intro p hp hne
    have h1 : p.1 ≠ PosSupport.zero M := by
      intro h0; apply hne; apply Prod.ext h0
      have hsum := FormalQSeries.mem_posPairs.mp hp
      have h0' : p.1.1 = 0 := congrArg Subtype.val h0
      exact Subtype.ext (by simpa [h0'] using hsum)
    simp [h1]
  · intro hnot
    exact absurd (FormalQSeries.mem_posPairs.mpr (zero_add ν.1)) hnot

/-- **Basis-over-`E` Linear-Algebra Descent Theorem:**
let `E ↪ K_big` be a field extension (e.g. `E_cyc ↪ ℂ`), let `L` be a field containing `E` via
`jE : E →+* L`, and let `qL : L →+* Frac(FormalQSeries F M E)` extend `constHom` on `E`.
Then ANY element `x ∈ Frac(FormalQSeries F M E)` whose image in `Frac(FormalQSeries F M K_big)` is
a ratio `(∑ i, a_i · emb(qL(u_i))) / (∑ j, b_j · emb(qL(v_j)))` with `a_i, b_j ∈ K_big`,
`u_i, v_j ∈ L` ALREADY lies in `Set.range qL`! -/
theorem mem_range_of_qExp_linear_descent {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {E K_big L : Type*} [Field E] [Field K_big] [Field L] (ιE : E →+* K_big) (jE : E →+* L)
    (qL : L →+* letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M E))
    (hqL_const : ∀ c : E, letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      qL (jE c) = algebraMap (FormalQSeries F M E) _ (FormalQSeries.constHom c))
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (a : ι₁ → K_big) (u : ι₁ → L)
    (b : ι₂ → K_big) (v : ι₂ → L)
    (hden : letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      letI : IsDomain (FormalQSeries F M K_big) := isDomain_formalQSeries;
      (∑ j : ι₂, algebraMap (FormalQSeries F M K_big) _ (FormalQSeries.constHom (b j)) *
        mapFracFormalQSeries M ιE.injective (qL (v j))) ≠ 0)
    (x : letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M E))
    (hx : letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      letI : IsDomain (FormalQSeries F M K_big) := isDomain_formalQSeries;
      mapFracFormalQSeries M ιE.injective x =
        (∑ i : ι₁, algebraMap (FormalQSeries F M K_big) _ (FormalQSeries.constHom (a i)) *
          mapFracFormalQSeries M ιE.injective (qL (u i))) /
        (∑ j : ι₂, algebraMap (FormalQSeries F M K_big) _ (FormalQSeries.constHom (b j)) *
          mapFracFormalQSeries M ιE.injective (qL (v j)))) :
    ∃ y : L, qL y = x := by
  classical
  let : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M K_big) := isDomain_formalQSeries
  let QE := FormalQSeries F M E
  let QK := FormalQSeries F M K_big
  let embQ : QE →+* QK := TateCuspData.mapFormalQSeries ιE
  let embF : FractionRing QE →+* FractionRing QK := mapFracFormalQSeries M ιE.injective
  let cF : K_big →+* FractionRing QK := (algebraMap QK _).comp FormalQSeries.constHom
  obtain ⟨P, Q, hQmem, hx_eq⟩ := IsFractionRing.div_surjective (A := QE) x
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQmem
  choose pu qu hqu_mem hqu_eq using fun i : ι₁ ↦ IsFractionRing.div_surjective (A := QE) (qL (u i))
  choose pv qv hqv_mem hqv_eq using fun j : ι₂ ↦ IsFractionRing.div_surjective (A := QE) (qL (v j))
  let S : QE := (∏ i : ι₁, qu i) * (∏ j : ι₂, qv j)
  have hS0 : S ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (hqu_mem i))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hqv_mem j))
  let Pi (i : ι₁) : QE := pu i * (∏ i' ∈ Finset.univ.erase i, qu i') * (∏ j : ι₂, qv j)
  let Qj (j : ι₂) : QE := pv j * (∏ i : ι₁, qu i) * (∏ j' ∈ Finset.univ.erase j, qv j')
  have hPi (i : ι₁) : algebraMap QE _ S * qL (u i) = algebraMap QE _ (Pi i) := by
    rw [← hqu_eq i]
    have hq_ne : algebraMap QE (FractionRing QE) (qu i) ≠ 0 :=
      fun h ↦ nonZeroDivisors.ne_zero (hqu_mem i) (IsFractionRing.injective QE _ (h.trans (map_zero _).symm))
    have hS_fac : S = (qu i) * ((∏ i' ∈ Finset.univ.erase i, qu i') * ∏ j : ι₂, qv j) := by
      dsimp only [S]; rw [← Finset.mul_prod_erase Finset.univ qu (Finset.mem_univ i), mul_assoc]
    rw [hS_fac, map_mul, mul_div_left_comm, mul_div_cancel_left₀ _ hq_ne]
    simp only [Pi, map_mul]; ring
  have hQj (j : ι₂) : algebraMap QE _ S * qL (v j) = algebraMap QE _ (Qj j) := by
    rw [← hqv_eq j]
    have hq_ne : algebraMap QE (FractionRing QE) (qv j) ≠ 0 :=
      fun h ↦ nonZeroDivisors.ne_zero (hqv_mem j) (IsFractionRing.injective QE _ (h.trans (map_zero _).symm))
    have hS_fac : S = (qv j) * ((∏ i : ι₁, qu i) * ∏ j' ∈ Finset.univ.erase j, qv j') := by
      dsimp only [S]
      rw [← Finset.mul_prod_erase Finset.univ qv (Finset.mem_univ j), mul_left_comm]
    rw [hS_fac, map_mul, mul_div_left_comm, mul_div_cancel_left₀ _ hq_ne]
    simp only [Qj, map_mul]; ring
  let NumK : QK := ∑ i : ι₁, FormalQSeries.constHom (a i) * embQ (Pi i)
  let DenK : QK := ∑ j : ι₂, FormalQSeries.constHom (b j) * embQ (Qj j)
  have hNumK : algebraMap QK _ NumK =
      embF (algebraMap QE _ S) * ∑ i : ι₁, cF (a i) * embF (qL (u i)) := by
    rw [Finset.mul_sum]; dsimp only [NumK]; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, ← mul_left_comm, ← map_mul embF, hPi i, mapFracFormalQSeries_algebraMap]; rfl
  have hDenK : algebraMap QK _ DenK =
      embF (algebraMap QE _ S) * ∑ j : ι₂, cF (b j) * embF (qL (v j)) := by
    rw [Finset.mul_sum]; dsimp only [DenK]; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← mul_left_comm, ← map_mul embF, hQj j, mapFracFormalQSeries_algebraMap]; rfl
  have hSF0 : embF (algebraMap QE _ S) ≠ 0 := by
    rw [mapFracFormalQSeries_algebraMap]
    exact fun h ↦ hS0 (mapFormalQSeries_injective ιE.injective
      ((IsFractionRing.injective QK _ (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hDenK0 : DenK ≠ 0 := fun h0 ↦ by
    have := hDenK; rw [h0, map_zero] at this
    exact (mul_ne_zero hSF0 hden) this.symm
  have hcross : embQ Q * NumK = embQ P * DenK := by
    apply IsFractionRing.injective QK (FractionRing QK)
    rw [map_mul, map_mul, hNumK, hDenK]
    have hx' : embF (algebraMap QE _ P) / embF (algebraMap QE _ Q) =
        (∑ i : ι₁, cF (a i) * embF (qL (u i))) / (∑ j : ι₂, cF (b j) * embF (qL (v j))) := by
      rw [← map_div₀ embF, hx_eq]; exact hx
    have hQF0 : embF (algebraMap QE _ Q) ≠ 0 := by
      rw [mapFracFormalQSeries_algebraMap]
      exact fun h ↦ hQ0 (mapFormalQSeries_injective ιE.injective
        ((IsFractionRing.injective QK _ (h.trans (map_zero _).symm)).trans (map_zero _).symm))
    have h1 : embF (algebraMap QE _ Q) * (∑ i : ι₁, cF (a i) * embF (qL (u i))) =
        embF (algebraMap QE _ P) * (∑ j : ι₂, cF (b j) * embF (qL (v j))) := by
      have hdiv := (div_eq_div_iff hQF0 hden).mp hx'
      linear_combination -hdiv
    rw [← mapFracFormalQSeries_algebraMap M ιE.injective Q,
      ← mapFracFormalQSeries_algebraMap M ιE.injective P]
    linear_combination embF (algebraMap QE _ S) * h1
  let : Algebra E K_big := ιE.toAlgebra
  let B := Module.Basis.ofVectorSpace E K_big
  have hrep (α) (z : K_big) (c : E) : B.repr (z * ιE c) α = B.repr z α * c := by
    rw [mul_comm, show ιE c * z = c • z from rfl, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hcoord (α : _) (ν : PosSupport M) :
      (Q * ∑ i : ι₁, FormalQSeries.constHom (B.repr (a i) α) * Pi i).coeff ν =
        (P * ∑ j : ι₂, FormalQSeries.constHom (B.repr (b j) α) * Qj j).coeff ν := by
    have hν := congrArg (fun s : QK ↦ s.coeff ν) hcross
    have hL : (embQ Q * NumK).coeff ν = ∑ i : ι₁, a i * ιE ((Q * Pi i).coeff ν) := by
      dsimp only [NumK]; rw [Finset.mul_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm, constHom_mul_coeff_eq, ← map_mul embQ]; rfl
    have hR : (embQ P * DenK).coeff ν = ∑ j : ι₂, b j * ιE ((P * Qj j).coeff ν) := by
      dsimp only [DenK]; rw [Finset.mul_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, constHom_mul_coeff_eq, ← map_mul embQ]; rfl
    rw [hL, hR] at hν
    have happ := congrArg (fun z : K_big ↦ B.repr z α) hν
    simp only [map_sum, finsupp_sum_apply, hrep] at happ
    have hL2 : (Q * ∑ i : ι₁, FormalQSeries.constHom (B.repr (a i) α) * Pi i).coeff ν =
        ∑ i : ι₁, B.repr (a i) α * (Q * Pi i).coeff ν := by
      rw [Finset.mul_sum, coeff_finset_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, constHom_mul_coeff_eq]
    have hR2 : (P * ∑ j : ι₂, FormalQSeries.constHom (B.repr (b j) α) * Qj j).coeff ν =
        ∑ j : ι₂, B.repr (b j) α * (P * Qj j).coeff ν := by
      rw [Finset.mul_sum, coeff_finset_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm, constHom_mul_coeff_eq]
    rw [hL2, hR2, happ]
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : PosSupport M, DenK.coeff ν₀ ≠ 0 := by
    by_contra! h; exact hDenK0 (FormalQSeries.ext (funext h))
  have hrep_ne : B.repr (DenK.coeff ν₀) ≠ 0 :=
    fun h0 ↦ hν₀ (B.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, B.repr (DenK.coeff ν₀) α₀ ≠ 0 := by
    by_contra! h; exact hrep_ne (Finsupp.ext h)
  let N₀ : QE := ∑ i : ι₁, FormalQSeries.constHom (B.repr (a i) α₀) * Pi i
  let D₀ : QE := ∑ j : ι₂, FormalQSeries.constHom (B.repr (b j) α₀) * Qj j
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0; apply hα₀
    have hcoeff : DenK.coeff ν₀ = ∑ j : ι₂, b j * ιE ((Qj j).coeff ν₀) := by
      dsimp only [DenK]; rw [coeff_finset_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [constHom_mul_coeff_eq]; rfl
    rw [hcoeff, map_sum, finsupp_sum_apply]
    simp_rw [hrep]
    have hD0_ν : D₀.coeff ν₀ = ∑ j : ι₂, B.repr (b j) α₀ * (Qj j).coeff ν₀ := by
      dsimp only [D₀]; rw [coeff_finset_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [constHom_mul_coeff_eq]
    rw [← hD0_ν, h0]; rfl
  have hcross₀ : Q * N₀ = P * D₀ := FormalQSeries.ext (funext (hcoord α₀))
  let y : L := (∑ i : ι₁, jE (B.repr (a i) α₀) * u i) / (∑ j : ι₂, jE (B.repr (b j) α₀) * v j)
  refine ⟨y, ?_⟩
  have hSN : algebraMap QE _ S * qL (∑ i : ι₁, jE (B.repr (a i) α₀) * u i) =
      algebraMap QE _ N₀ := by
    simp only [map_sum, map_mul, hqL_const, Finset.mul_sum, N₀]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, hPi i, map_mul]
  have hSD : algebraMap QE _ S * qL (∑ j : ι₂, jE (B.repr (b j) α₀) * v j) =
      algebraMap QE _ D₀ := by
    simp only [map_sum, map_mul, hqL_const, Finset.mul_sum, D₀]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_left_comm, hQj j, map_mul]
  have hSE0 : algebraMap QE (FractionRing QE) S ≠ 0 :=
    fun h ↦ hS0 (IsFractionRing.injective QE _ (h.trans (map_zero _).symm))
  have hQE0 : algebraMap QE (FractionRing QE) Q ≠ 0 :=
    fun h ↦ hQ0 (IsFractionRing.injective QE _ (h.trans (map_zero _).symm))
  have hDE0 : algebraMap QE (FractionRing QE) D₀ ≠ 0 :=
    fun h ↦ hD₀_ne (IsFractionRing.injective QE _ (h.trans (map_zero _).symm))
  have hdenL0 : qL (∑ j : ι₂, jE (B.repr (b j) α₀) * v j) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hSD; exact hDE0 hSD.symm
  rw [show qL y = qL (∑ i : ι₁, jE (B.repr (a i) α₀) * u i) /
      qL (∑ j : ι₂, jE (B.repr (b j) α₀) * v j) from map_div₀ qL _ _, ← hx_eq]
  rw [div_eq_div_iff hdenL0 hQE0]
  apply mul_left_cancel₀ hSE0
  have hcrossF : algebraMap QE (FractionRing QE) Q * algebraMap QE _ N₀ =
      algebraMap QE (FractionRing QE) P * algebraMap QE _ D₀ := by
    rw [← map_mul, ← map_mul, hcross₀]
  linear_combination algebraMap QE _ Q * hSN - algebraMap QE _ P * hSD + hcrossF

/-! ### Exact `ζ_{p^e}`-Free `K₁` IntermediateField & Algebraic Closedness of `K₀` -/

/-- Exact `K₀`-rational `K₁` subfield inside `K_full : IntermediateField K_inv L` cut out by
`qL y ∈ Set.range (mapFracFormalQSeries M ιK₀.injective)`. -/
def exactK1IntermediateField (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {K_inv L K₀ E : Type*} [Field K_inv] [Field L] [Algebra K_inv L] [Field K₀] [Field E]
    (ιK₀ : K₀ →+* E) (qL : L →+* letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M E)) (K_full : IntermediateField K_inv L)
    (hKinv : ∀ x : K_inv, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      qL (algebraMap K_inv L x) ∈ Set.range (mapFracFormalQSeries M ιK₀.injective)) :
    IntermediateField K_inv L :=
  letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries
  let S : Subfield L :=
    K_full.toSubfield ⊓ (mapFracFormalQSeries M ιK₀.injective).fieldRange.comap qL
  { carrier := S.carrier, mul_mem' := S.mul_mem', add_mem' := S.add_mem', inv_mem' := S.inv_mem',
    algebraMap_mem' := fun x ↦ ⟨K_full.algebraMap_mem x, hKinv x⟩ }

/-- Induced `D₀`-action on `exactK1IntermediateField`. -/
def exactK1Action (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {K_inv L K₀ E D₀ : Type*} [Field K_inv] [Field L] [Algebra K_inv L] [Field K₀] [Field E]
    [Group D₀] (ιK₀ : K₀ →+* E)
    (qL : L →+* letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M E)) (K_full : IntermediateField K_inv L)
    (hKinv : ∀ x : K_inv, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      qL (algebraMap K_inv L x) ∈ Set.range (mapFracFormalQSeries M ιK₀.injective))
    (ρ_full : D₀ →* (K_full ≃ₐ[K_inv] K_full))
    (hρ_q : ∀ (δ : D₀) (y : K_full), letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      qL y.1 ∈ Set.range (mapFracFormalQSeries M ιK₀.injective) →
      qL (ρ_full δ y).1 ∈ Set.range (mapFracFormalQSeries M ιK₀.injective)) :
    D₀ →* (exactK1IntermediateField M ιK₀ qL K_full hKinv ≃ₐ[K_inv]
      exactK1IntermediateField M ιK₀ qL K_full hKinv) where
  toFun δ :=
    { toFun := fun y ↦ ⟨(ρ_full δ ⟨y.1, y.2.1⟩).1, (ρ_full δ ⟨y.1, y.2.1⟩).2, hρ_q δ ⟨y.1, y.2.1⟩ y.2.2⟩
      invFun := fun y ↦ ⟨(ρ_full δ⁻¹ ⟨y.1, y.2.1⟩).1, (ρ_full δ⁻¹ ⟨y.1, y.2.1⟩).2, hρ_q δ⁻¹ ⟨y.1, y.2.1⟩ y.2.2⟩
      left_inv := fun y ↦ Subtype.ext <| by
        change (ρ_full δ⁻¹ (ρ_full δ ⟨y.1, y.2.1⟩)).1 = y.1
        rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun y ↦ Subtype.ext <| by
        change (ρ_full δ (ρ_full δ⁻¹ ⟨y.1, y.2.1⟩)).1 = y.1
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      map_mul' := fun y₁ y₂ ↦ Subtype.ext <|
        congrArg (Subtype.val : K_full → L) ((ρ_full δ).map_mul ⟨y₁.1, y₁.2.1⟩ ⟨y₂.1, y₂.2.1⟩)
      map_add' := fun y₁ y₂ ↦ Subtype.ext <|
        congrArg (Subtype.val : K_full → L) ((ρ_full δ).map_add ⟨y₁.1, y₁.2.1⟩ ⟨y₂.1, y₂.2.1⟩)
      commutes' := fun c ↦ Subtype.ext <|
        congrArg (Subtype.val : K_full → L) ((ρ_full δ).commutes c) }
  map_one' := AlgEquiv.ext fun y ↦ Subtype.ext <| by
    change (ρ_full 1 ⟨y.1, y.2.1⟩).1 = y.1; rw [map_one]; rfl
  map_mul' δ₁ δ₂ := AlgEquiv.ext fun y ↦ Subtype.ext <| by
    change (ρ_full (δ₁ * δ₂) ⟨y.1, y.2.1⟩).1 = (ρ_full δ₁ (ρ_full δ₂ ⟨y.1, y.2.1⟩)).1
    rw [map_mul]; rfl

/-- **Zero `ζ_{p^e}` Theorem:** `K₀` is **algebraically closed** inside `exactK1IntermediateField`. -/
theorem isAlgClosedIn_exactK1 (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {K_inv L K₀ E : Type*} [Field K_inv] [Field L] [Algebra K_inv L] [Field K₀] [Field E]
    (ιK₀ : K₀ →+* E) (qL : L →+* letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      FractionRing (FormalQSeries F M E)) (K_full : IntermediateField K_inv L)
    (hKinv : ∀ x : K_inv, letI : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries;
      letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      qL (algebraMap K_inv L x) ∈ Set.range (mapFracFormalQSeries M ιK₀.injective))
    (jK₀ : K₀ →+* exactK1IntermediateField M ιK₀ qL K_full hKinv)
    (hjK₀ : ∀ c : K₀, letI : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries;
      qL (jK₀ c).1 = algebraMap (FormalQSeries F M E) _ (FormalQSeries.constHom (ιK₀ c))) :
    letI : Algebra K₀ (exactK1IntermediateField M ιK₀ qL K_full hKinv) := jK₀.toAlgebra
    ∀ y : exactK1IntermediateField M ιK₀ qL K_full hKinv, IsIntegral K₀ y → y ∈ Set.range jK₀ := by
  let : IsDomain (FormalQSeries F M K₀) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F M E) := isDomain_formalQSeries
  let : Algebra K₀ (exactK1IntermediateField M ιK₀ qL K_full hKinv) := jK₀.toAlgebra
  let : Algebra K₀ (FractionRing (FormalQSeries F M K₀)) :=
    ((algebraMap (FormalQSeries F M K₀) _).comp FormalQSeries.constHom).toAlgebra
  intro y hy
  obtain ⟨q₀, hq₀⟩ := y.2.2
  have hq₀_int : IsIntegral K₀ q₀ := by
    obtain ⟨p, hp_mon, hp_eval⟩ := hy
    refine ⟨p, hp_mon, ?_⟩
    apply (mapFracFormalQSeries M ιK₀.injective).injective
    rw [map_zero, Polynomial.hom_eval₂, hq₀]
    have hcomp : (mapFracFormalQSeries M ιK₀.injective).comp
        (algebraMap K₀ (FractionRing (FormalQSeries F M K₀))) =
        qL.comp ((exactK1IntermediateField M ιK₀ qL K_full hKinv).val.toRingHom.comp jK₀) := by
      ext c
      change mapFracFormalQSeries M ιK₀.injective
          (algebraMap (FormalQSeries F M K₀) _ (FormalQSeries.constHom c)) = qL (jK₀ c).1
      rw [mapFracFormalQSeries_constHom, hjK₀ c]
    have hval : Polynomial.eval₂
        ((exactK1IntermediateField M ιK₀ qL K_full hKinv).val.toRingHom.comp jK₀) y.1 p = 0 := by
      change Polynomial.eval₂
        ((exactK1IntermediateField M ιK₀ qL K_full hKinv).val.toRingHom.comp jK₀)
        ((exactK1IntermediateField M ιK₀ qL K_full hKinv).val.toRingHom y) p = 0
      rw [← Polynomial.hom_eval₂, show Polynomial.eval₂ jK₀ y p = 0 from hp_eval, map_zero]
    rw [hcomp, ← Polynomial.hom_eval₂, hval, map_zero]
  obtain ⟨c, hc⟩ := isAlgClosedIn_fractionRing_formalQSeries M K₀ q₀ hq₀_int
  refine ⟨c, Subtype.ext <| qL.injective ?_⟩
  rw [hjK₀ c, ← hq₀, ← hc, ← mapFracFormalQSeries_constHom M ιK₀.injective c]; rfl

end FormalQSeriesDescent

end Lib.HilbertModularForms.Silliman.ConstTerm
