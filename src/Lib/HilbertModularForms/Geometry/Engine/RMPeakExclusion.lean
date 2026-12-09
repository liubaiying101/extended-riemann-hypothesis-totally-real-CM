module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspPattern
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic

/-!
# Peak Exclusion on `U_ab`: Theta-Null Support Satisfies `S + S = T` and Avoids All Degenerate Loci

Proves:
- `rmLevelIndexMap_zero`: `rmLevelIndexMap P e N M 0 = 0` for `N ∣ M`, `M ≠ 0` (Opus Spec #2 R7);
- `thetaNull_support_add_eq_univ_of_mem_U_ab`: for every `z ∈ X.U_ab`, taking `l = 0` in
  `peakChartsOpen` shows `S(z) + S(z) = Set.univ`;
- `rmOpenAbelianLocus_disjoint_degenerateThetaLocus`: `Θ₀(X.U_ab)` is disjoint from
  `rmDegenerateThetaLocus` (and hence from every proper-coset / cusp pattern locus).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The change-of-level map `rmLevelIndexMap` preserves `0` whenever `N ∣ M` and `M ≠ 0`. -/
theorem rmLevelIndexMap_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) {N M : ℕ}
    (hNM : N ∣ M) (hM : M ≠ 0) :
    rmLevelIndexMap P e N M 0 = 0 := by
  obtain ⟨ι, hι, -⟩ := exists_addMonoidHom_rmLevelIndexMap P e hNM hM
  rw [← hι, map_zero]

/-- Nonvanishing theta-null coordinate support of a point `z` of `C.scheme.left`. -/
def rmThetaNullSupport {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C : RMLevelClosure P he hn hr hr1 i ιO) (z : C.scheme.left) :
    Set (RMLevelIndex P e (r * r * n)) :=
  {k | z ∈ (levelCoordBundle C 0).opens k}

theorem rmThetaNullSupport_eq_thetaCoordSupport {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C : RMLevelClosure P he hn hr hr1 i ιO) (z : C.scheme.left) :
    rmThetaNullSupport C z = thetaCoordSupport ((C.proj 0).left z) :=
  rfl

/-- Peak-charts sumset property: for every `z ∈ X.U_ab`, every `s ∈ T` splits as `o + (s - o)` with
`o, -o, s - o ∈ rmThetaNullSupport C z`. -/
theorem thetaNull_support_add_eq_univ_of_mem_U_ab {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {z : C.scheme.left} (hz : z ∈ X.U_ab) (s : RMLevelIndex P e (r * r * n)) :
    ∃ o : RMLevelIndex P e (r * r * n),
      o ∈ rmThetaNullSupport C z ∧ (-o) ∈ rmThetaNullSupport C z ∧
        (s - o) ∈ rmThetaNullSupport C z := by
  have hM0 : r ^ i * (r * r * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne')
      (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have hz_peak := (mem_peakChartsOpen_iff
    (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))) (levelCoordBundle C) z).mp
    (X.peak hz) s
  obtain ⟨o, ho⟩ := hz_peak
  have hι0 : rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) 0 = 0 :=
    rmLevelIndexMap_zero P e (dvd_mul_left _ _) hM0
  refine ⟨o, ?_, ?_, ?_⟩
  · simpa [rmThetaNullSupport, hι0] using ho 0 o (Or.inl (zero_add o))
  · simpa [rmThetaNullSupport, hι0] using ho 0 (-o) (Or.inr (Or.inl (zero_add (-o))))
  · simpa [rmThetaNullSupport, hι0] using ho 0 (s - o) (Or.inr (Or.inr (zero_add (s - o))))

/-- Peak exclusion on `C.scheme.left`: no point of `X.U_ab` maps under `C.proj 0` into
`rmDegenerateThetaLocus`. -/
theorem rmOpenAbelianLocus_disjoint_degenerateThetaLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {z : C.scheme.left} (hz : z ∈ X.U_ab) :
    (C.proj 0).left z ∉
      rmDegenerateThetaLocus (Spec (CommRingCat.of O)) (RMLevelIndex P e (r * r * n)) := by
  intro hmem
  simp only [rmDegenerateThetaLocus, Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨H, hH, a, hcoset⟩ := hmem
  have hsub := mem_properCosetClosed_iff.mp hcoset
  rw [← rmThetaNullSupport_eq_thetaCoordSupport] at hsub
  obtain ⟨s, hs⟩ := exists_not_mem_add_of_subset_properCoset hH a hsub
  obtain ⟨o, ho, -, hso⟩ := thetaNull_support_add_eq_univ_of_mem_U_ab X hz s
  exact hs o ho hso

/-- Peak exclusion along the theta-null projection `π : C.scheme ⟶ C0.scheme`: no point of `X.U_ab`
maps into the degenerate theta locus of `C0`. -/
theorem thetaNullProj_disjoint_degenerateThetaLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    {z : C.scheme.left} (hz : z ∈ X.U_ab) :
    (C0.proj ()).left (π.left z) ∉
      rmDegenerateThetaLocus (Spec (CommRingCat.of O)) (RMLevelIndex P e (r * r * n)) := by
  have hpt : (C0.proj ()).left (π.left z) = (C.proj 0).left z := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hπ]
  rw [hpt]
  exact rmOpenAbelianLocus_disjoint_degenerateThetaLocus X hz

end Lib.HilbertModularForms.Geometry.Engine
