module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannMaps
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma

/-!
# Rosati Symmetry of the `𝓞_F`-Action on `RMConcreteFamily`

Proves `two_nsmul_rm_picClass_pairing_smul_comm`: for every `d : 𝓞 F` and every `T`-valued pair of
points `y, z : T ⟶ X.A_U` of a concrete RM universal abelian family `X`,
```
2 • X.N_U.picClass.pairing (d • y) z = 2 • X.N_U.picClass.pairing y (d • z).
```
The proof swaps `1 ↔ a k` in the padding tuple `hpad : RMHasPadding F r 1` (`1 + 3 + ∑ a_l² = r`)
and invokes `exists_maps_and_picClass_of_rmRiemann` with the same odd degree `r`, then extends from
the `ℤ`-spanning generators `a k` to all `d : 𝓞 F` using `2 • pairing` bi-additivity from
`Pic.ParallelogramLaw`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section RosatiSymmetry

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- From `ParallelogramLaw`, `c.pairing (-x) z = -c.pairing x z`. -/
lemma pairing_neg_left {S : Scheme.{0}} {A T : Over S} [AddObj A] {c : Pic A.left}
    (hc : c.ParallelogramLaw) (x z : T ⟶ A) :
    c.pairing (-x) z = -c.pairing x z := by
  have h := hc.pairing_add_add_pairing_sub 0 x z
  have h0 : c.pairing 0 z = 0 := by simp [Pic.pairing]
  rw [zero_add, zero_sub, h0, smul_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- From `ParallelogramLaw`, `c.pairing x (-z) = -c.pairing x z`. -/
lemma pairing_neg_right {S : Scheme.{0}} {A T : Over S} [AddObj A] {c : Pic A.left}
    (hc : c.ParallelogramLaw) (x z : T ⟶ A) :
    c.pairing x (-z) = -c.pairing x z := by
  rw [Variety.pairing_comm, pairing_neg_left hc, Variety.pairing_comm]

/-- From `ParallelogramLaw`, `2 • c.pairing` is additive in the first variable. -/
lemma two_nsmul_pairing_add_left {S : Scheme.{0}} {A T : Over S} [AddObj A] {c : Pic A.left}
    (hc : c.ParallelogramLaw) (x y z : T ⟶ A) :
    2 • c.pairing (x + y) z = 2 • c.pairing x z + 2 • c.pairing y z := by
  have h1 := hc.pairing_add_add_pairing_sub x y z
  have h2 := hc.pairing_add_add_pairing_sub y x z
  have h_sub : c.pairing (y - x) z = -c.pairing (x - y) z := by
    rw [← neg_sub x y, pairing_neg_left hc]
  rw [add_comm y x, h_sub] at h2
  linear_combination (norm := abel) h1 + h2

/-- From `ParallelogramLaw`, `2 • c.pairing` is additive in the second variable. -/
lemma two_nsmul_pairing_add_right {S : Scheme.{0}} {A T : Over S} [AddObj A] {c : Pic A.left}
    (hc : c.ParallelogramLaw) (x y z : T ⟶ A) :
    2 • c.pairing x (y + z) = 2 • c.pairing x y + 2 • c.pairing x z := by
  rw [Variety.pairing_comm, two_nsmul_pairing_add_left hc, Variety.pairing_comm,
    Variety.pairing_comm z]

/-- From `ParallelogramLaw`, `c.pairing (m • x) z = m • c.pairing x z` for `m : ℤ`. -/
lemma pairing_zsmul_left {S : Scheme.{0}} {A T : Over S} [AddObj A] {c : Pic A.left}
    (hc : c.ParallelogramLaw) (x z : T ⟶ A) (m : ℤ) :
    c.pairing (m • x) z = m • c.pairing x z := by
  cases m with
  | ofNat n => simpa using hc.pairing_nsmul_left x z n
  | negSucc n =>
    simp only [negSucc_zsmul, pairing_neg_left hc, hc.pairing_nsmul_left]

/-- From `ParallelogramLaw`, `c.pairing x (m • z) = m • c.pairing x z` for `m : ℤ`. -/
lemma pairing_zsmul_right {S : Scheme.{0}} {A T : Over S} [AddObj A] {c : Pic A.left}
    (hc : c.ParallelogramLaw) (x z : T ⟶ A) (m : ℤ) :
    c.pairing x (m • z) = m • c.pairing x z := by
  rw [Variety.pairing_comm, pairing_zsmul_left hc, Variety.pairing_comm]

omit [NumberField.IsTotallyReal F] in
/-- Swap `1` and `a k` in `hpad : 1 * 1 + 3 + ∑ l, a l * a l = r` to obtain a valid
`IsRMRiemannTuple r (rmPaddingTuple (Function.update a k 1) (a k))`. -/
private lemma isRMRiemannTuple_update_swap {r : ℕ} {a : Fin (r - 3) → 𝓞 F}
    (ha : (1 : 𝓞 F) * 1 + 3 + ∑ l, a l * a l = (r : 𝓞 F)) (k : Fin (r - 3)) :
    IsRMRiemannTuple r (rmPaddingTuple (Function.update a k 1) (a k)) := by
  refine isRMRiemannTuple_rmPaddingTuple ?_
  have hsum : ∑ l : Fin (r - 3), Function.update a k 1 l * Function.update a k 1 l =
      1 * 1 + ∑ l ∈ Finset.univ.erase k, a l * a l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have hsum_orig : ∑ l : Fin (r - 3), a l * a l =
      a k * a k + ∑ l ∈ Finset.univ.erase k, a l * a l :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  rw [hsum, ← ha, hsum_orig]; ring

/-- On any `RMConcreteFamily` with `RMHasPadding F r 1` and `hT : IsUnit (|T| : O)`, the `𝓞_F`-action
is Rosati-symmetric for `2 • X.N_U.picClass.pairing`. -/
theorem two_nsmul_rm_picClass_pairing_smul_comm
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P he hn hr (by omega) i ιO C)
    (d : 𝓞 F) {T : Over X.U_ab.toScheme} (y z : T ⟶ X.A_U) :
    2 • X.N_U.picClass.pairing (d • y) z = 2 • X.N_U.picClass.pairing y (d • z) := by
  classical
  have : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr (by omega) i ιO C).2
  have : IsLocallyNoetherian X.U_ab.toScheme := inferInstance
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let ι := rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))
  let cU : RMLevelIndex P e (r ^ i * (r * r * n)) →
      LineBundle X.U_ab.toScheme (RMLevelIndex P e (r * r * n)) :=
    fun ω ↦ (levelCoordBundle C ω).pull X.U_ab.ι
  have hcU (ω) : (cU ω).IsLinearSystem :=
    (isLinearSystem_rmLevelCoordBundle P he hn hr (by omega) i ιO C ω).pull X.U_ab.ι
  have hι0 : ι 0 = 0 := by
    obtain ⟨ι_hom, hι_coe, _⟩ := exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0
    simpa [ι, hι_coe] using map_zero ι_hom
  have hx0_cU (τ : HilbertHalfSpace F) :
      (cU (ι 0)).IsHomogeneousCoords (X.ηU τ) (fun s ↦ rmLevelThetaCoord P e n r τ s 0) := by
    rw [hι0]; dsimp only [cU]; rw [IsHomogeneousCoords.pull_iff, X.ηU_eq τ]
    simpa [rmLevelLift_zero] using isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega)
      i ιO C τ 0
  have h_index (t : X.U_ab.toScheme) (s : RMLevelIndex P e (r * r * n)) :
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι cU t o ∧ RMIsNonvanishingIndex ι cU t (-o) ∧
          RMIsNonvanishingIndex ι cU t (s - o) :=
    rmIsNonvanishingIndex_of_mem_peakChartsOpen ι (levelCoordBundle C) (X.peak t.2) s
  let eIso (τ : HilbertHalfSpace F) :
      Over.mk (X.ηU τ) ≅ (Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (.of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let eA (τ : HilbertHalfSpace F) (w : RMComplexSpace F) : Over.mk (X.ηU τ) ⟶ X.A_U :=
    (eIso τ).hom ≫
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv ((X.u τ).expMap w)
  have he_left (τ : HilbertHalfSpace F) (w : RMComplexSpace F) :
      (eA τ w).left =
        ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pointEquiv
          ((X.u τ).expMap w)).left := by
    simp [eA, eIso]
  have he_coords (τ : HilbertHalfSpace F) (w : RMComplexSpace F) :
      X.N_U.IsHomogeneousCoords (eA τ w).left (fun s ↦ rmLevelThetaCoord P e n r τ s w) := by
    have h := (X.u_theta τ).hasFieldCoords w
    rw [IsHomogeneousCoords.pull_iff, atGeneric_eq] at h
    rw [he_left, IsGroupBaseChange.pointEquiv_apply, Over.comp_left]
    exact h
  have he_add (τ : HilbertHalfSpace F) (w₁ w₂ : RMComplexSpace F) :
      eA τ (w₁ + w₂) = eA τ w₁ + eA τ w₂ := by
    simp [eA, map_add, comp_add]
  have he_smul (a₀ : 𝓞 F) (τ : HilbertHalfSpace F) (w : RMComplexSpace F) :
      a₀ • eA τ w = eA τ (rmIntAction a₀ w) := by
    simp [eA, X.u_smul, map_smul, ModuleObj.comp_smul]
  have he_fibre (τ : HilbertHalfSpace F) :
      IsDenseFamily (fun w : RMComplexSpace F ↦
        pullback.lift (eA τ w).left (𝟙 (Spec (.of ℂ)))
          ((eA τ w).w.trans (Category.id_comp (X.ηU τ)).symm)) := by
    have h_eq (w : RMComplexSpace F) :
        pullback.lift (eA τ w).left (𝟙 (Spec (.of ℂ)))
            ((eA τ w).w.trans (Category.id_comp (X.ηU τ)).symm) =
          ((X.u τ).expMap w).left := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, he_left, IsGroupBaseChange.pointEquiv_apply, Over.comp_left]
        rfl
      · rw [pullback.lift_snd]
        simpa using (Over.w ((X.u τ).expMap w)).symm
    simp_rw [h_eq]
    have h_iso : IsSeparatingFamily (atGeneric (X.u τ).expMap) :=
      isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective
    simpa [atGeneric_eq] using h_iso.2
  have he_pairs : IsSeparatingFamily fun s :
      (HilbertHalfSpace F × RMComplexSpace F) × RMComplexSpace F ↦
        (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left := by
    have h_sep_A : IsSeparatingFamily fun s : HilbertHalfSpace F × RMComplexSpace F ↦
        (eA s.1 s.2).left := by
      simpa only [he_left] using X.eU_sep
    exact h_sep_A.prod (y := fun s : HilbertHalfSpace F × RMComplexSpace F ↦ eA s.1 s.2)
      (e := fun s ↦ eA s.1) X.τ₀_dense h_sep_A.1 fun s ↦ he_fibre s.1
  let πU : X.U_ab.toScheme ⟶ Spec (.of O) := X.U_ab.ι ≫ C.scheme.hom
  obtain ⟨a, ha_span, ha⟩ := hpad
  have hgen (k : Fin (r - 3)) :
      X.N_U.picClass.pairing (a k • y) z = X.N_U.picClass.pairing y (a k • z) := by
    let a' := Function.update a k 1
    let d₀ := a k
    let ψ (q : 𝓞 F × 𝓞 F) : X.A_U ⊗ X.A_U ⟶ X.A_U := q.1 • fst X.A_U X.A_U + q.2 • snd X.A_U X.A_U
    have hψ (q : 𝓞 F × 𝓞 F) (τ : HilbertHalfSpace F) (y' z' : RMComplexSpace F) :
        lift (eA τ z') (eA τ y') ≫ ψ q =
          eA τ (rmIntAction q.1 z' + rmIntAction q.2 y') := by
      simp [ψ, he_add, he_smul, comp_add, ModuleObj.comp_smul]
    obtain ⟨G, hG, hG_class⟩ := exists_maps_and_picClass_of_rmRiemann P he hn hr πU hT hcU hx0_cU
      h_index (isRMRiemannTuple_update_swap ha k) (isRMRiemannTuple_rmPaddingTuple_one_zero hr3)
      (rmPaddingTuple_inl a' d₀) (rmPaddingTuple_inl 1 0) X.embeds (eA := eA)
      he_coords he_pairs
      (fun l ↦ ψ (rmDoubledCoeffs (rmPaddingTuple 1 0) (rmPaddingTuple a' d₀) l)) fun l ↦ hψ _
    have hGψ (l) : G l = ψ (rmDoubledCoeffs (rmPaddingTuple a' d₀) (rmPaddingTuple 1 0) l) :=
      he_pairs.hom_ext fun ⟨⟨τ, y'⟩, z'⟩ ↦ by
        rw [hG l τ y' z', hψ]
    have h_pi {ι' : Type} [Fintype ι'] (g : ι' → (X.A_U ⊗ X.A_U ⟶ X.A_U))
        (u v : T ⟶ X.A_U) :
        Pic.pull (lift u v).left (LineBundle.pi fun l : ι' ↦ X.N_U.pull (g l).left).picClass =
          ∑ l : ι', X.N_U.picClass.atPoint (lift u v ≫ g l) := by
      simp [-lift_left, Pic.atPoint]
    have h_rel (u v : T ⟶ X.A_U) :
        X.N_U.picClass.atPoint (d₀ • u + v) + X.N_U.picClass.atPoint (u - d₀ • v) +
            ∑ l : Fin (r - 3), X.N_U.picClass.atPoint (a' l • u) + X.N_U.picClass.atPoint (0 : T ⟶ X.A_U) =
          X.N_U.picClass.atPoint v + X.N_U.picClass.atPoint (-(d₀ • v)) +
            X.N_U.picClass.atPoint u + (r - 3) • X.N_U.picClass.atPoint u := by
      have h_sum := congrArg (Pic.pull (lift u v).left) hG_class
      rw [h_pi, h_pi] at h_sum
      simp_rw [hGψ, ψ, comp_add, ModuleObj.comp_smul, lift_fst, lift_snd] at h_sum
      have h_cancel {G' : Type 1} [AddCommGroup G'] (g : 𝓞 F × 𝓞 F → G')
          (h : ∑ l, g (rmDoubledCoeffs (rmPaddingTuple a' d₀) (rmPaddingTuple 1 0) l) =
               ∑ l, g (rmDoubledCoeffs (rmPaddingTuple 1 0) (rmPaddingTuple a' d₀) l)) :
          g (d₀, 1) + g (1, -d₀) + ∑ l : Fin (r - 3), g (a' l, 0) + g (0, 0) =
            g (0, 1) + g (0, -d₀) + g (1, 0) + (r - 3) • g (1, 0) := by
        simp [rmDoubledCoeffs, rmPaddingTuple] at h
        linear_combination (norm := abel) h
      simpa only [one_smul, zero_smul, add_zero, zero_add, neg_smul, ← sub_eq_add_neg,
        zero_sub] using h_cancel (fun q ↦ X.N_U.picClass.atPoint (q.1 • u + q.2 • v)) h_sum
    have h_yz := h_rel y z
    have h_y0 := h_rel y 0
    have h_0z := h_rel 0 z
    have h_00 := h_rel 0 0
    simp only [smul_zero, add_zero, zero_add, sub_zero, neg_zero, zero_sub] at h_y0 h_0z h_00
    have h_sum_zero : X.N_U.picClass.pairing (d₀ • y) z + X.N_U.picClass.pairing y (-(d₀ • z)) = 0 := by
      simp only [Pic.pairing, ← sub_eq_add_neg]
      linear_combination (norm := abel) h_yz - h_y0 - h_0z + h_00
    have h_neg : X.N_U.picClass.pairing y (-(d₀ • z)) = -X.N_U.picClass.pairing y (d₀ • z) :=
      pairing_neg_right X.parallelogram y (d₀ • z)
    rw [h_neg] at h_sum_zero
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h_sum_zero)
  let S_sub : Submodule ℤ (𝓞 F) :=
    { carrier := {x : 𝓞 F | 2 • X.N_U.picClass.pairing (x • y) z =
        2 • X.N_U.picClass.pairing y (x • z)}
      zero_mem' := by simp [Pic.pairing]
      add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
        simp only [Set.mem_ofPred_eq, add_smul] at hx₁ hx₂ ⊢
        rw [two_nsmul_pairing_add_left X.parallelogram,
          two_nsmul_pairing_add_right X.parallelogram, hx₁, hx₂]
      smul_mem' := fun m {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, zsmul_eq_mul, mul_smul] at hx ⊢
        rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
          pairing_zsmul_left X.parallelogram, pairing_zsmul_right X.parallelogram,
          smul_comm (2 : ℕ) m, smul_comm (2 : ℕ) m, hx] }
  have hle : Submodule.span ℤ (Set.range a) ≤ S_sub :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ by
      simp only [SetLike.mem_coe, S_sub, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, hgen k])
  exact (ha_span.ge.trans hle) (Submodule.mem_top (x := d))

/-- Fiberwise Rosati symmetry for `2 • (X.fiberBundle t).picClass.pairing` over ANY base morphism
`t : S ⟶ X.U_ab`. -/
theorem two_nsmul_rm_fiberBundle_pairing_smul_comm
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P he hn hr (by omega) i ιO C)
    {S : Scheme.{0}} (t : S ⟶ X.U_ab.toScheme)
    (d : 𝓞 F) {T : Over S} (y z : T ⟶ X.fiber t) :
    2 • (X.fiberBundle t).picClass.pairing (d • y) z =
      2 • (X.fiberBundle t).picClass.pairing y (d • z) := by
  have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  simp only [Pic.pairing, hbc.atPoint_picClass_pull, LinearEquiv.map_add, LinearEquiv.map_smul,
    LinearEquiv.map_zero]
  exact two_nsmul_rm_picClass_pairing_smul_comm (hr3 := hr3) hpad hT X d
    (hbc.pointEquiv y) (hbc.pointEquiv z)

end RosatiSymmetry

end Lib.HilbertModularForms.Silliman.ConstTerm
