module

public import Lib.HilbertModularForms.Analytic.Forms
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Strong approximation and classical component decomposition

This file relates the adelic space `ModularForms k (K1 𝔫)` to tuples `(f_c)_{c ∈ Cl⁺(F)}` of
classical Hilbert modular forms on `ℍ^F` via the double-coset decomposition

```text
GL₂(𝔸ᶠ) = ⨆_{c ∈ Cl⁺(F)} GL₂⁺(F) · g_c · K₁(𝔫).
```

The strong-approximation proof is split into small helper lemmas (`exists_sl2_approx_level1`,
`exists_det_decomposition`, `exists_eq_mul_componentRep_mul`) feeding the inverse map
`ofComponents` and injectivity of the component tuple map `component_injective`.

## Main definitions

* `Lib.HilbertModularForms.componentDecomp`: chosen `(c, γ, u)` decomposing `g = γ g_c u`.
* `Lib.HilbertModularForms.ofComponents`: reconstructs an adelic form from its classical tuple.

## Main statements

* `Lib.HilbertModularForms.exists_sl2_approx_level1`: strong approximation for `SL₂`.
* `Lib.HilbertModularForms.exists_det_decomposition`: determinant class decomposition in `Cl⁺(F)`.
* `Lib.HilbertModularForms.exists_eq_mul_componentRep_mul`: double-coset decomposition.
* `Lib.HilbertModularForms.component_injective`: injectivity of `f ↦ (component P c f)_c`.
* `Lib.HilbertModularForms.ofComponents_component`, `Lib.HilbertModularForms.component_ofComponents`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

private def swapSL {R : Type*} [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, -1; 1, 0], !![0, 1; -1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def lowerLeftGL {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  swapSL * Matrix.GeneralLinearGroup.upperRightHom (-x) * swapSL⁻¹

private theorem coe_lowerLeftGL {R : Type*} [CommRing R] (x : R) :
    (lowerLeftGL x : Matrix (Fin 2) (Fin 2) R) = !![1, 0; x, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerLeftGL, swapSL, Matrix.mul_apply, Fin.sum_univ_two]

private theorem exists_upperRight_mul_mem_unit (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hdet : g.det = 1) :
    ∃ e : 𝔸ᶠ[𝓞 F, F],
      IsUnit ((Matrix.GeneralLinearGroup.upperRightHom e * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) := by
  classical
  set a := g.val 0 0; set b := g.val 0 1; set c := g.val 1 0; set d := g.val 1 1
  let ev (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletion F :=
    if Valued.v (a v) < 1 ∧ Valued.v (a v) < Valued.v (c v) then 1 else 0
  let e : 𝔸ᶠ[𝓞 F, F] := ⟨ev, Filter.Eventually.of_forall fun v ↦ by
    dsimp only [ev]; split_ifs <;> simp [zero_mem, one_mem]⟩
  have hval (v : HeightOneSpectrum (𝓞 F)) :
      ((Matrix.GeneralLinearGroup.upperRightHom e * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v =
        a v + ev v * c v := by
    rw [show ((Matrix.GeneralLinearGroup.upperRightHom e * g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 = a + e * c by simp [Matrix.mul_apply, Fin.sum_univ_two, a, c]]; rfl
  have hdetv (v : HeightOneSpectrum (𝓞 F)) : a v * d v - b v * c v = 1 := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, a, b, c, d] using
      congrArg (fun u : 𝔸ᶠ[𝓞 F, F]ˣ ↦ (u : 𝔸ᶠ[𝓞 F, F]) v) hdet
  refine ⟨e, isUnit_iff.2 ⟨fun v ↦ ?_, ?_⟩⟩
  · rw [hval v]; dsimp only [ev]; split_ifs with hcond
    · rw [one_mul]; have hv := (Valued.v).map_add_of_distinct_val hcond.2.ne
      rw [max_eq_right hcond.2.le] at hv; intro h0; rw [h0, map_zero] at hv
      exact absurd hv.symm (lt_of_le_of_lt zero_le hcond.2).ne'
    · rw [zero_mul, add_zero]; intro ha0
      have hc0 : c v ≠ 0 := fun hc0 ↦ by have := hdetv v; rw [ha0, hc0] at this; norm_num at this
      exact hcond ⟨by rw [ha0, map_zero]; exact zero_lt_one, by rw [ha0, map_zero]; exact Valued.v.pos_iff.2 hc0⟩
  · filter_upwards [a.cofinite_mem_adicCompletionIntegers, b.cofinite_mem_adicCompletionIntegers,
      c.cofinite_mem_adicCompletionIntegers, d.cofinite_mem_adicCompletionIntegers] with v ha hb hc hd
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at ha hb hc hd; rw [hval v]; dsimp only [ev]
    by_cases hlt : Valued.v (a v) < 1
    · have had : Valued.v (a v * d v) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_right zero_le hd).trans_lt hlt
      have hbc1 : 1 ≤ Valued.v (b v * c v) := by
        have hm := (Valued.v).map_sub (a v * d v) (b v * c v)
        rw [hdetv v, map_one] at hm; exact (le_max_iff.1 hm).resolve_left had.not_ge
      have hc1 : Valued.v (c v) = 1 :=
        le_antisymm hc (by rw [map_mul] at hbc1; exact hbc1.trans (mul_le_of_le_one_left zero_le hb))
      split_ifs with hcond
      · rw [one_mul, (Valued.v).map_add_of_distinct_val (by rw [hc1]; exact hlt.ne), max_eq_right (hc1 ▸ hlt.le), hc1]
      · exact absurd ⟨hlt, hc1 ▸ hlt⟩ hcond
    · split_ifs with hcond
      · exact absurd hcond.1 hlt
      · rw [zero_mul, add_zero]; exact le_antisymm ha (not_lt.1 hlt)

private theorem diagGL_inv_eq_unipotents {R : Type*} [CommRing R] (a : Rˣ) :
    TauCeti.diagGL ![a, a⁻¹] =
      Matrix.GeneralLinearGroup.upperRightHom (a : R) * lowerLeftGL (-((a⁻¹ : Rˣ) : R)) *
        Matrix.GeneralLinearGroup.upperRightHom ((a : R) - 1) * lowerLeftGL 1 *
        Matrix.GeneralLinearGroup.upperRightHom (-1) := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [coe_lowerLeftGL, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_sub, mul_one, Units.inv_mul]; ring
  · ring

private theorem inv_mem_closure_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hinv : Continuous (fun x : G ↦ x⁻¹)) (H : Subgroup G) {x : G}
    (hx : x ∈ closure (H : Set G)) : x⁻¹ ∈ closure (H : Set G) :=
  (isClosed_closure.preimage hinv).closure_subset_iff.2 (fun _ hy ↦ subset_closure (H.inv_mem hy)) hx

private theorem mul_mem_closure_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (H : Subgroup G) {x y : G}
    (hx : x ∈ closure (H : Set G)) (hy : y ∈ closure (H : Set G)) :
    x * y ∈ closure (H : Set G) :=
  (isClosed_closure.preimage (continuous_id.mul continuous_const)).closure_subset_iff.2
    (fun _ ha ↦ (isClosed_closure.preimage (continuous_const.mul continuous_id)).closure_subset_iff.2
      (fun _ hb ↦ subset_closure (H.mul_mem ha hb)) hy) hx

private theorem factor_of_isUnit_00 {R : Type*} [CommRing R] (h : GL (Fin 2) R) (hdet : h.det = 1)
    (au : Rˣ) (hau : (au : R) = h.val 0 0) :
    h = lowerLeftGL (h.val 1 0 * (au⁻¹ : Rˣ)) * TauCeti.diagGL ![au, au⁻¹] *
      Matrix.GeneralLinearGroup.upperRightHom (((au⁻¹ : Rˣ) : R) * h.val 0 1) := by
  have had : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using congrArg Units.val hdet
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_lowerLeftGL, Matrix.vecMul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hau.symm
  · calc h.val 1 1 = (au⁻¹ : Rˣ).val * (h.val 0 0 * h.val 1 1) := by rw [← hau, ← mul_assoc, Units.inv_mul, one_mul]
      _ = (au⁻¹ : Rˣ).val * (h.val 0 1 * h.val 1 0 + 1) := by rw [← had]; ring
      _ = h.val 1 0 * ((au⁻¹ : Rˣ).val * h.val 0 1) + (au⁻¹ : Rˣ).val := by ring

private theorem exists_sl2_approx_principalLevel {N : Ideal (𝓞 F)} (hN : N ≠ ⊥)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hdet : g.det = 1) :
    ∃ γ : GL (Fin 2) F, γ.det = 1 ∧ ∃ u ∈ principalLevel F (Fin 2) N, g = diagEmb γ * u := by
  let H : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :=
    (MonoidHom.ker (Matrix.GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ)).map diagEmb
  let S : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := closure (H : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
  have hinv {x} (hx : x ∈ S) : x⁻¹ ∈ S := inv_mem_closure_subgroup
    (Units.continuous_iff.2 ⟨Units.continuous_coe_inv, Units.continuous_val⟩) H hx
  have hmul {x y} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := mul_mem_closure_subgroup H hx hy
  have hupper (x : 𝔸ᶠ[𝓞 F, F]) : Matrix.GeneralLinearGroup.upperRightHom x ∈ S := by
    have hcont : Continuous (fun r : 𝔸ᶠ[𝓞 F, F] ↦
        (Matrix.GeneralLinearGroup.upperRightHom r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
      refine Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩ <;>
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom_apply] <;>
        first | exact continuous_id | exact continuous_neg | exact continuous_const
    refine (IsDedekindDomain.FiniteAdeleRing.denseRange_algebraMap (𝓞 F) F).induction_on x
      (isClosed_closure.preimage hcont) fun q ↦ subset_closure
        ⟨Matrix.GeneralLinearGroup.upperRightHom q,
          Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]),
          by apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [diagEmb]⟩
  have hswap : (swapSL : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) ∈ S := by
    have hs : diagEmb (swapSL (R := F)) = swapSL := by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, swapSL]
    rw [← hs]; exact subset_closure ⟨swapSL,
      Units.ext (by simp [swapSL, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]), rfl⟩
  have hlower (x : 𝔸ᶠ[𝓞 F, F]) : lowerLeftGL x ∈ S := hmul (hmul hswap (hupper (-x))) (hinv hswap)
  have hg : g ∈ S := by
    obtain ⟨e, hu⟩ := exists_upperRight_mul_mem_unit g hdet
    set h := Matrix.GeneralLinearGroup.upperRightHom e * g
    have hdet_h : h.det = 1 := by
      rw [map_mul, hdet, mul_one]; exact Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two])
    have hh_mem : h ∈ S := by
      rw [factor_of_isUnit_00 h hdet_h hu.unit hu.unit_spec, diagGL_inv_eq_unipotents]
      exact hmul (hmul (hlower _) (hmul (hmul (hmul (hmul (hupper _) (hlower _)) (hupper _)) (hlower _)) (hupper _))) (hupper _)
    rw [(inv_mul_cancel_left (Matrix.GeneralLinearGroup.upperRightHom e) g).symm]
    exact hmul (hinv (hupper e)) hh_mem
  have hU_open : IsOpen ((fun x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ g⁻¹ * x) ⁻¹'
      (principalLevel F (Fin 2) N : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) :=
    (isOpen_principalLevel F (Fin 2) hN).preimage (continuous_const.mul continuous_id)
  obtain ⟨x, hxU, γ, hγ, rfl⟩ := mem_closure_iff.1 hg _ hU_open (by simp [one_mem])
  exact ⟨γ, hγ, (g⁻¹ * diagEmb γ)⁻¹, inv_mem hxU, by simp⟩

/-- Strong approximation for `SL₂` over `F` at level `K₁(𝔫)`: every matrix of determinant `1` in
`GL₂(𝔸ᶠ)` factors as `diagEmb γ * u` with `γ ∈ GL₂⁺(F)` (of determinant `1`) and `u ∈ K₁(𝔫)`. -/
theorem exists_sl2_approx_level1 (𝔫 : (Ideal (𝓞 F))⁰)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hdet : g.det = 1) :
    ∃ γ : GL (Fin 2) F, γ.det = 1 ∧ ∃ u ∈ K1 𝔫, g = diagEmb γ * u :=
  let ⟨γ, hγ, u, hu, hg⟩ := exists_sl2_approx_principalLevel
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2) hdet
  ⟨γ, hγ, u, principalLevel_le_level1 F 𝔫.1 hu, hg⟩

private theorem polarizationCoordinateIdeal_eq (c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    TauCeti.HilbertModular.polarizationCoordinateIdeal c =
      c⁻¹ * TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
  Units.ext <| by simp [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]

/-- Determinant decomposition in the narrow class group: every finite idele factors uniquely up to
narrow class as `α * ϖ_c * u` with `α ∈ Fˣ` totally positive and `u ∈ Ôˣ`. -/
theorem exists_det_decomposition (P : PolarizationData F) (x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    ∃! c : NarrowClassGroup F,
      ∃ α : Fˣ, NumberField.IsTotallyPositive (α : F) ∧
        ∃ u ∈ integralUnits (𝓞 F) F,
          x = Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom α * P.ϖ c * u := by
  let D := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := (toFractionalIdeal x)⁻¹ * D
  refine ⟨NarrowClassGroup.mk I, ?_, ?_⟩
  · set c := NarrowClassGroup.mk I
    obtain ⟨z, hz, hzI⟩ := NarrowClassGroup.mk_eq_mk_iff.1
      (by rw [P.mk_t c] : NarrowClassGroup.mk I = NarrowClassGroup.mk (P.t c))
    obtain ⟨α, hα, rfl⟩ := mem_narrowPrincipalSubgroup.1 hz
    let u : 𝔸ᶠ[𝓞 F, F]ˣ := (Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom α * P.ϖ c)⁻¹ * x
    refine ⟨α, hα, u, ?_, by simp [u, mul_assoc]⟩
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]
    have h_eq : toFractionalIdeal x =
        toPrincipalIdeal (𝓞 F) F α * TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t c) := by
      rw [polarizationCoordinateIdeal_eq]
      have h1 := congrArg (fun y ↦ (P.t c)⁻¹ * y * toFractionalIdeal x) hzI
      dsimp only [I, D] at h1; simpa [mul_assoc, mul_left_comm, mul_comm] using h1.symm
    have hα_ideal : toFractionalIdeal (Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom α) =
        toPrincipalIdeal (𝓞 F) F α := toFractionalIdeal_unitEmbedding α
    rw [map_mul, map_inv, map_mul, hα_ideal, P.toFractionalIdeal_ϖ c, ← h_eq, inv_mul_cancel]
  · rintro c' ⟨α, hα, u, hu, hx⟩
    have hu1 : toFractionalIdeal u = 1 := (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge hu
    have h_eq : toFractionalIdeal x = toPrincipalIdeal (𝓞 F) F α * ((P.t c')⁻¹ * D) := by
      conv_lhs => rw [hx]
      rw [map_mul, map_mul, show toFractionalIdeal (Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom α) =
        toPrincipalIdeal (𝓞 F) F α from toFractionalIdeal_unitEmbedding α,
        P.toFractionalIdeal_ϖ c', polarizationCoordinateIdeal_eq, hu1, mul_one]
    have hI : I = (toPrincipalIdeal (𝓞 F) F α)⁻¹ * P.t c' := by
      dsimp only [I]; rw [h_eq]; simp [mul_assoc, mul_comm]
    rw [hI, map_mul, map_inv, P.mk_t c',
      NarrowClassGroup.mk_eq_one_iff.2 (mem_narrowPrincipalSubgroup.2 ⟨α, hα, rfl⟩), inv_one, one_mul]

/-- Double-coset decomposition `GL₂(𝔸ᶠ) = ⨆_c GL₂⁺(F) · g_c · K₁(𝔫)`. -/
theorem exists_eq_mul_componentRep_mul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∃! c : NarrowClassGroup F, ∃ γ ∈ GL2Plus F, ∃ u ∈ K1 𝔫,
      g = diagEmb γ * componentRep P c * u := by
  obtain ⟨c, ⟨α, hα, v, hv, hdet_eq⟩, hc_uniq⟩ := exists_det_decomposition P g.det
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨w, hw, hw_det⟩ := (det_K1 𝔫).symm ▸ hv
    let γ₀ : GL (Fin 2) F := diagGLF α 1
    have hγ₀ : γ₀ ∈ GL2Plus F := by
      simpa [mem_GL2Plus_iff, γ₀, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two] using hα
    have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
    obtain ⟨M, hM, hconj⟩ := exists_map_conj_principalLevel_le F (componentRep P c) h𝔫
    let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagEmb γ₀)⁻¹ * g * w⁻¹ * (componentRep P c)⁻¹
    have hh_det : h.det = 1 := by
      have hγ₀_det : (diagEmb γ₀).det = Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom α := by
        rw [diagEmb, Matrix.GeneralLinearGroup.map_det]
        exact congrArg _ (by simp [γ₀, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two])
      have hrep_det : (componentRep P c).det = P.ϖ c := by
        simp [componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two]
      simp only [h, map_mul, map_inv, hγ₀_det, hw_det, hrep_det, hdet_eq]; group
    obtain ⟨γ₁, hγ₁_det, u₁, hu₁, hh⟩ := exists_sl2_approx_principalLevel hM hh_det
    have hγ₁ : γ₁ ∈ GL2Plus F := by simp [mem_GL2Plus_iff, hγ₁_det]
    let u₂ := (componentRep P c)⁻¹ * u₁ * componentRep P c
    have hu₂ : u₂ ∈ K1 𝔫 := principalLevel_le_level1 F 𝔫.1 (hconj ⟨u₁, hu₁, rfl⟩)
    refine ⟨γ₀ * γ₁, mul_mem hγ₀ hγ₁, u₂ * w, mul_mem hu₂ hw, ?_⟩
    have h1 : g = diagEmb γ₀ * h * componentRep P c * w := by simp [h, mul_assoc]
    rw [h1, hh, map_mul]; simp [u₂, mul_assoc]
  · rintro c' ⟨γ, hγ, u, hu, rfl⟩
    refine hc_uniq c' ⟨γ.det, mem_GL2Plus_iff.1 hγ, u.det,
      det_K1 𝔫 ▸ Subgroup.mem_map_of_mem _ hu, ?_⟩
    simp only [map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, componentRep, diagGL,
      TauCeti.det_diagGL, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rfl

/-- A chosen decomposition `(c, γ, u)` of `g ∈ GL₂(𝔸ᶠ)` with `γ ∈ GL₂⁺(F)`, `u ∈ K₁(𝔫)`, and
`g = diagEmb γ * componentRep P c * u`. -/
def componentDecomp (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    NarrowClassGroup F × GL (Fin 2) F × GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
  Classical.epsilon fun t ↦
    t.2.1 ∈ GL2Plus F ∧ t.2.2 ∈ K1 𝔫 ∧ g = diagEmb t.2.1 * componentRep P t.1 * t.2.2

theorem componentDecomp_spec (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    let t := componentDecomp P 𝔫 g
    t.2.1 ∈ GL2Plus F ∧ t.2.2 ∈ K1 𝔫 ∧ g = diagEmb t.2.1 * componentRep P t.1 * t.2.2 := by
  obtain ⟨c, ⟨γ, hγ, u, hu, hg⟩, -⟩ := exists_eq_mul_componentRep_mul P 𝔫 g
  exact Classical.epsilon_spec (p := fun t : NarrowClassGroup F × GL (Fin 2) F × GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦
    t.2.1 ∈ GL2Plus F ∧ t.2.2 ∈ K1 𝔫 ∧ g = diagEmb t.2.1 * componentRep P t.1 * t.2.2)
    ⟨(c, γ, u), hγ, hu, hg⟩

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Reconstruct an adelic function from a classical tuple `(f_c)_{c ∈ Cl⁺(F)}` via the double-coset
decomposition `g = diagEmb γ * g_c * u ↦ (f_c ∣_k γ⁻¹)(z)`. -/
def ofComponents (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (f : NarrowClassGroup F → HilbertHalfSpace F → ℂ) : AdelicFn F :=
  fun z g ↦
    let t := componentDecomp P 𝔫 g
    slash k t.2.1⁻¹ (f t.1) z

/-- Independence of `ofComponents` from the chosen double-coset representative when the classical
tuple is `Γ_c(𝔫)`-invariant. -/
theorem ofComponents_eq_of_eq_mul (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hinv : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (f c) = f c)
    {c : NarrowClassGroup F} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hg : g = diagEmb γ * componentRep P c * u) (z : HilbertHalfSpace F) :
    ofComponents P k 𝔫 f z g = slash k γ⁻¹ (f c) z := by
  obtain ⟨htγ, htu, htg⟩ := componentDecomp_spec P 𝔫 g
  have htc : (componentDecomp P 𝔫 g).1 = c := (exists_eq_mul_componentRep_mul P 𝔫 g).unique
    ⟨(componentDecomp P 𝔫 g).2.1, htγ, (componentDecomp P 𝔫 g).2.2, htu, htg⟩ ⟨γ, hγ, u, hu, hg⟩
  have hδ : γ⁻¹ * (componentDecomp P 𝔫 g).2.1 ∈ Gamma P 𝔫 c := by
    refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hγ) htγ,
      u * (componentDecomp P 𝔫 g).2.2⁻¹, Subgroup.mul_mem _ hu (Subgroup.inv_mem _ htu), ?_⟩
    have h1 : diagEmb (componentDecomp P 𝔫 g).2.1 * componentRep P c * (componentDecomp P 𝔫 g).2.2 =
        diagEmb γ * componentRep P c * u := by
      calc _ = diagEmb (componentDecomp P 𝔫 g).2.1 * componentRep P (componentDecomp P 𝔫 g).1 *
            (componentDecomp P 𝔫 g).2.2 := by rw [htc]
        _ = g := htg.symm
        _ = _ := hg
    have h2 := congrArg (fun x ↦
      (diagEmb γ)⁻¹ * x * (componentDecomp P 𝔫 g).2.2⁻¹ * (componentRep P c)⁻¹) h1
    simpa [map_mul, map_inv, mul_assoc, MulAut.conj_apply] using h2.symm
  have hδ1 : (γ⁻¹ * (componentDecomp P 𝔫 g).2.1)⁻¹ ∈ GL2Plus F := (inv_mem hδ).1
  have ht_inv : (componentDecomp P 𝔫 g).2.1⁻¹ = (γ⁻¹ * (componentDecomp P 𝔫 g).2.1)⁻¹ * γ⁻¹ := by group
  change slash k (componentDecomp P 𝔫 g).2.1⁻¹ (f (componentDecomp P 𝔫 g).1) z = slash k γ⁻¹ (f c) z
  rw [htc, ht_inv, slash_mul k hδ1 (inv_mem hγ), hinv c _ (inv_mem hδ)]

/-- The component map `f ↦ (component P c f)_c` is injective on `ModularForms k (K1 𝔫)`. -/
theorem component_injective (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Set.InjOn (fun f c ↦ component P c f) (ModularForms k (K1 𝔫) : Set (AdelicFn F)) := by
  intro f₁ hf₁ f₂ hf₂ h; ext z g
  obtain ⟨hγ, hu, hg⟩ := componentDecomp_spec P 𝔫 g
  rw [apply_eq_slash_inv_component P hf₁ hγ hu hg z, apply_eq_slash_inv_component P hf₂ hγ hu hg z]
  exact congrArg (fun φ ↦ slash k (componentDecomp P 𝔫 g).2.1⁻¹ φ z)
    (congrFun h (componentDecomp P 𝔫 g).1)

theorem ofComponents_component (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    ofComponents P k 𝔫 (fun c ↦ component P c f) = f := by
  ext z g
  obtain ⟨hγ, hu, hg⟩ := componentDecomp_spec P 𝔫 g
  exact (apply_eq_slash_inv_component P hf hγ hu hg z).symm

theorem component_ofComponents (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hinv : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (f c) = f c)
    (c : NarrowClassGroup F) :
    component P c (ofComponents P k 𝔫 f) = f c := by
  ext z
  have h := ofComponents_eq_of_eq_mul P hinv (one_mem (GL2Plus F)) (one_mem (K1 𝔫))
    (by simp : componentRep P c = diagEmb 1 * componentRep P c * 1) z
  simpa [component, slash_one] using h

theorem ofComponents_mem_ModularForms (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hinv : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (f c) = f c)
    (hhol : ∀ c, IsHolomorphic (f c))
    (hbdd : ∀ c, ∀ γ ∈ GL2Plus F, slash k γ (f c) =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    ofComponents P k 𝔫 f ∈ ModularForms k (K1 𝔫) := by
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.2 fun γ hγ g ↦ ?_, mem_invariantSubmodule_iff.2 fun u hu z g ↦ ?_⟩,
      fun g ↦ (hhol (componentDecomp P 𝔫 g).1).slash k (inv_mem (componentDecomp_spec P 𝔫 g).1)⟩,
      fun g ↦ hbdd (componentDecomp P 𝔫 g).1 (componentDecomp P 𝔫 g).2.1⁻¹ (inv_mem (componentDecomp_spec P 𝔫 g).1)⟩
  · ext z
    obtain ⟨htγ, htu, htg⟩ := componentDecomp_spec P 𝔫 g
    have hfun : (fun w ↦ ofComponents P k 𝔫 f w (diagEmb γ * g)) =
        slash k (γ * (componentDecomp P 𝔫 g).2.1)⁻¹ (f (componentDecomp P 𝔫 g).1) := by
      ext w; refine ofComponents_eq_of_eq_mul P hinv (mul_mem hγ htγ) htu ?_ w
      calc _ = diagEmb γ * (diagEmb (componentDecomp P 𝔫 g).2.1 * componentRep P (componentDecomp P 𝔫 g).1 *
            (componentDecomp P 𝔫 g).2.2) := by rw [← htg]
        _ = _ := by rw [map_mul]; simp only [mul_assoc]
    have hfg : ofComponents P k 𝔫 f z g = slash k (componentDecomp P 𝔫 g).2.1⁻¹ (f (componentDecomp P 𝔫 g).1) z := rfl
    rw [hfun, mul_inv_rev, slash_mul k (inv_mem htγ) (inv_mem hγ), ← slash_mul k (inv_mem hγ) hγ,
      inv_mul_cancel, slash_one, hfg]
  · obtain ⟨htγ, htu, htg⟩ := componentDecomp_spec P 𝔫 g
    refine ofComponents_eq_of_eq_mul P hinv htγ (mul_mem htu hu) ?_ z
    calc _ = diagEmb (componentDecomp P 𝔫 g).2.1 * componentRep P (componentDecomp P 𝔫 g).1 *
          (componentDecomp P 𝔫 g).2.2 * u := by rw [← htg]
      _ = _ := by simp only [mul_assoc]

theorem ofComponents_mem_CuspForms (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {f : NarrowClassGroup F → HilbertHalfSpace F → ℂ}
    (hinv : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (f c) = f c)
    (hhol : ∀ c, IsHolomorphic (f c))
    (hzero : ∀ c, ∀ γ ∈ GL2Plus F, Tendsto (slash k γ (f c)) atImInfty (𝓝 0)) :
    ofComponents P k 𝔫 f ∈ CuspForms k (K1 𝔫) :=
  ⟨ofComponents_mem_ModularForms P hinv hhol fun c γ hγ ↦ (hzero c γ hγ).isBigO_one ℂ,
    fun g ↦ hzero (componentDecomp P 𝔫 g).1 (componentDecomp P 𝔫 g).2.1⁻¹
      (inv_mem (componentDecomp_spec P 𝔫 g).1)⟩

end TotallyReal

end Lib.HilbertModularForms
