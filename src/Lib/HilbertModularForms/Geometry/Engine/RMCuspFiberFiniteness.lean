module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspCharSubscheme
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMCuspCharFinite
import Lib.HilbertModularForms.Geometry.Engine.RMPeakExclusion

/-!
# Cusp Candidate Locus `rmCuspLocus` on `X_0`: Exclusion from `U_ab` and Finite Fibres over `Spec O`

Defines the closed cusp candidate locus `rmCuspLocus C0 ⊆ C0.scheme.left` as the preimage of
`rmCuspCharLocus` along `C0.proj ()`, its open complement `rmCuspLocusCompl C0`, proves:
- `rmOpenAbelianLocus_le_preimage_cuspLocusCompl`: `X.U_ab ≤ π.left ⁻¹ᵁ rmCuspLocusCompl C0`;
- `finite_fiber_rmCuspLocus`: every fibre of `rmCuspLocus C0` over `s : Spec O` is finite.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Closed cusp candidate locus inside the theta-null closure `X_0 = C0.scheme.left`. -/
def rmCuspLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMNullClosure P he hn hr hr1 i ιO) : Set C0.scheme.left :=
  (C0.proj ()).left ⁻¹' rmCuspCharLocus O (RMLevelIndex P e (r * r * n))

theorem isClosed_rmCuspLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMNullClosure P he hn hr hr1 i ιO) :
    IsClosed (rmCuspLocus C0) :=
  (isClosed_rmCuspCharLocus O (RMLevelIndex P e (r * r * n))).preimage
    (C0.proj ()).left.continuous

/-- Open complement `X_0 ∖ rmCuspLocus C0` of the cusp candidate locus in `C0.scheme.left`. -/
def rmCuspLocusCompl {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMNullClosure P he hn hr hr1 i ιO) : C0.scheme.left.Opens :=
  ⟨(rmCuspLocus C0)ᶜ, (isClosed_rmCuspLocus C0).isOpen_compl⟩

/-- Every point of `X.U_ab` maps under the theta-null projection `π : C.scheme ⟶ C0.scheme` into
the complement `rmCuspLocusCompl C0`. -/
theorem rmOpenAbelianLocus_le_preimage_cuspLocusCompl {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0) :
    X.U_ab ≤ π.left ⁻¹ᵁ rmCuspLocusCompl C0 := by
  intro z hz hcusp
  exact thetaNullProj_disjoint_degenerateThetaLocus X hπ hz
    (rmCuspCharLocus_subset_degenerateThetaLocus O (RMLevelIndex P e (r * r * n)) hcusp)

/-- Every fibre of `rmCuspLocus C0` over a point `s : Spec O` is finite. -/
theorem finite_fiber_rmCuspLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMNullClosure P he hn hr hr1 i ιO) (s : Spec (CommRingCat.of O)) :
    (rmCuspLocus C0 ∩ C0.scheme.hom ⁻¹' {s}).Finite := by
  let T := RMLevelIndex P e (r * r * n)
  let Z : Unit → Over (Spec (CommRingCat.of O)) :=
    fun _ ↦ Over.mk (prod.snd : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O))
  let u : ∏ᶜ Z ⟶ Z () := Pi.π Z ()
  let v : Z () ⟶ ∏ᶜ Z := Pi.lift fun _ ↦ 𝟙 (Z ())
  have : IsIso u := ⟨⟨v, Pi.hom_ext _ _ fun _ ↦ by simp [u, v], by simp [u, v]⟩⟩
  have hproj_cl : IsClosedImmersion (C0.proj ()).left := by
    change IsClosedImmersion (C0.incl.left ≫ u.left)
    infer_instance
  have h_fin_cusp (H : AddSubgroup T) (a : T) :
      (cuspCharClosed O H a (2 * Fintype.card T) ∩
        (prod.snd : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ _) ⁻¹' {s}).Finite := by
    obtain ⟨ι, -, hι_fin, hι_rng⟩ := exists_finite_closedImmersion_cuspChar O H a
    have h_sub : cuspCharClosed O H a (2 * Fintype.card T) ∩
        (prod.snd : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ _) ⁻¹' {s} ⊆
        ι '' ((ι ≫ prod.snd) ⁻¹' {s}) := by
      rintro y ⟨hy_cusp, hy_s⟩
      obtain ⟨x, rfl⟩ := hι_rng.symm.subset hy_cusp
      refine ⟨x, ?_, rfl⟩
      simpa [Scheme.Hom.comp_apply] using hy_s
    exact ((ι ≫ prod.snd).finite_preimage_singleton s).image ι |>.subset h_sub
  have : Finite (AddSubgroup T) :=
    Finite.of_injective (SetLike.coe : AddSubgroup T → Set T) SetLike.coe_injective
  have h_fin_locus : (rmCuspCharLocus O T ∩
      (prod.snd : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ _) ⁻¹' {s}).Finite := by
    rw [rmCuspCharLocus, Set.iUnion_inter]
    refine Set.finite_iUnion fun H ↦ ?_
    rw [Set.iUnion_inter]
    refine Set.finite_iUnion fun _ ↦ ?_
    rw [Set.iUnion_inter]
    exact Set.finite_iUnion fun a ↦ h_fin_cusp H a
  have h_sub : rmCuspLocus C0 ∩ C0.scheme.hom ⁻¹' {s} ⊆
      (C0.proj ()).left ⁻¹' (rmCuspCharLocus O T ∩
        (prod.snd : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ _) ⁻¹' {s}) := by
    rintro x ⟨hx_cusp, hx_s⟩
    refine ⟨hx_cusp, ?_⟩
    have hw : (C0.proj ()).left ≫ (prod.snd : ProjSpace T ⨯ Spec (CommRingCat.of O) ⟶ _) =
        C0.scheme.hom := (C0.proj ()).w
    simpa [← Scheme.Hom.comp_apply, hw] using hx_s
  exact (h_fin_locus.preimage hproj_cl.isClosedEmbedding.injective.injOn).subset h_sub

end Lib.HilbertModularForms.Geometry.Engine
