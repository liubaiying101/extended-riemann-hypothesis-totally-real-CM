module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatBounds
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Stabilizer Unit Group, Lattice, Double-Dual, and Translation `q`-Series (`StabChartTightenAux`)

1. `stabUnitGroup Γ : Subgroup (𝓞 F)ˣ` and `stabLattice Γ M_hi : Submodule ℤ F` with
   `stabLattice_unit_smul`.
2. `mem_of_forall_dual_trace_int`: double-dual identity `L^∨^∨ = L` for any full-rank `ℤ`-lattice
   `M_lo ≤ L ≤ M_hi`.
3. `exists_pos_nat_mul_mem_stabLattice`: integer scaling `d • M_hi ≤ stabLattice Γ M_hi` from a
   uniform fractional-ideal bound `I_b` on unipotent translations in `Γ`.
4. `transQSeriesHom` and `unitQSeriesHom`: ring homomorphisms on `FormalQSeries F M ℂ` inducing
   `τ ↦ upperRightHom b • τ` and `τ ↦ diagGLF u 1 • τ` on convergent `q`-series.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section StabDefs

variable {F : Type} [Field F] [NumberField F]

/-- Upper-triangular diagonal-ratio unit group of `Γ ≤ GL₂(F)`. -/
def stabUnitGroup (Γ : Subgroup (GL (Fin 2) F)) : Subgroup (𝓞 F)ˣ where
  carrier := { u | ∃ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
    (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 =
      algebraMap (𝓞 F) F u }
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  mul_mem' := by
    rintro u₁ u₂ ⟨γ₁, hγ₁, h10₁, hr₁⟩ ⟨γ₂, hγ₂, h10₂, hr₂⟩
    refine ⟨γ₁ * γ₂, mul_mem hγ₁ hγ₂, ?_, ?_⟩
    · simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h10₁, h10₂]
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h10₁, h10₂,
        mul_zero, zero_mul, add_zero, zero_add, map_mul, ← hr₁, ← hr₂, div_mul_div_comm]
  inv_mem' := by
    rintro u ⟨γ, hγ, h10, hr⟩
    refine ⟨γ⁻¹, Subgroup.inv_mem _ hγ, ?_, ?_⟩
    · rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]; simp [h10]
    · have hdet_ne : (γ.det : F) ≠ 0 := γ.det.ne_zero
      have hinv_coe : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
          (γ.det : F)⁻¹ • !![(γ : Matrix (Fin 2) (Fin 2) F) 1 1,
            -(γ : Matrix (Fin 2) (Fin 2) F) 0 1; 0, (γ : Matrix (Fin 2) (Fin 2) F) 0 0] := by
        rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
          Ring.inverse_unit, Units.val_inv_eq_inv_val, Matrix.adjugate_fin_two, h10, neg_zero]
      rw [hinv_coe]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_div_mul_left _ _ (inv_ne_zero hdet_ne)]
      have hui : algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) = (algebraMap (𝓞 F) F u)⁻¹ := by
        have hm : algebraMap (𝓞 F) F u * algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) = 1 := by
          exact_mod_cast Units.mul_inv u
        exact eq_inv_of_mul_eq_one_right hm
      rw [hui, ← hr, inv_div]

/-- Exact trace-dual lattice in `M_hi` of the unipotent subgroup of `Γ`. -/
def stabLattice (Γ : Subgroup (GL (Fin 2) F)) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule ℤ F where
  carrier := { ν | ν ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) ∧
    ∀ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 →
      ∃ m : ℤ, Algebra.trace ℚ F
        (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1)) = m }
  zero_mem' := ⟨FractionalIdeal.zero_mem _, fun _ _ _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, htx⟩ ⟨hy, hty⟩
    refine ⟨(M_hi : FractionalIdeal (𝓞 F)⁰ F).1.add_mem hx hy, fun γ hγ h10 h00 ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := htx γ hγ h10 h00
    obtain ⟨m₂, hm₂⟩ := hty γ hγ h10 h00
    exact ⟨m₁ + m₂, by rw [add_mul, map_add, hm₁, hm₂]; push_cast; rfl⟩
  smul_mem' := by
    rintro k x ⟨hx, htx⟩
    refine ⟨?_, fun γ hγ h10 h00 ↦ ?_⟩
    · simpa [zsmul_eq_mul, Algebra.smul_def] using
        (M_hi : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem (k : 𝓞 F) hx
    · obtain ⟨m, hm⟩ := htx γ hγ h10 h00
      refine ⟨k * m, ?_⟩
      rw [zsmul_eq_mul, mul_assoc, show (k : F) * _ = (k : ℚ) • _ by
        rw [Algebra.smul_def, map_intCast], map_smul, smul_eq_mul, hm]; push_cast; rfl

lemma stabLattice_unit_smul (Γ : Subgroup (GL (Fin 2) F)) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∀ u ∈ stabUnitGroup Γ, ∀ ν ∈ stabLattice Γ M_hi,
      ((u : (𝓞 F)ˣ) : F) * ν ∈ stabLattice Γ M_hi := by
  rintro u ⟨γ_u, hγ_u, hu10, hrat⟩ ν ⟨hνM, hνt⟩
  refine ⟨?_, fun γ hγ h10 h00 ↦ ?_⟩
  · rw [← Algebra.smul_def (u : 𝓞 F) ν]
    exact (M_hi : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem (u : 𝓞 F) hνM
  · let a_u := (γ_u : Matrix (Fin 2) (Fin 2) F) 0 0
    let b_u := (γ_u : Matrix (Fin 2) (Fin 2) F) 0 1
    let d_u := (γ_u : Matrix (Fin 2) (Fin 2) F) 1 1
    let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1
    let d := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
    have hΔ_eq : (γ_u.det : F) = a_u * d_u := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hu10, mul_zero, sub_zero]
    have hΔ_ne : a_u * d_u ≠ 0 := hΔ_eq ▸ γ_u.det.ne_zero
    have ha_ne : a_u ≠ 0 := left_ne_zero_of_mul hΔ_ne
    have hd_ne : d_u ≠ 0 := right_ne_zero_of_mul hΔ_ne
    have hu_inv : ((γ_u⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        (a_u * d_u)⁻¹ • !![d_u, -b_u; 0, a_u] := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
        Ring.inverse_unit, Units.val_inv_eq_inv_val, hΔ_eq, Matrix.adjugate_fin_two, hu10, neg_zero]
    let γ' := γ_u * γ * γ_u⁻¹
    have hγ'_mem : γ' ∈ Γ := mul_mem (mul_mem hγ_u hγ) (Subgroup.inv_mem _ hγ_u)
    have hγ'_coe : (γ' : Matrix (Fin 2) (Fin 2) F) = !![d, (a_u / d_u) * b; 0, d] := by
      have hgu : (γ_u : Matrix (Fin 2) (Fin 2) F) = !![a_u, b_u; 0, d_u] := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [a_u, b_u, d_u, hu10]
      have hg : (γ : Matrix (Fin 2) (Fin 2) F) = !![d, b; 0, d] := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [b, d, h10, h00]
      dsimp only [γ']; rw [Units.val_mul, Units.val_mul, hgu, hg, hu_inv, Matrix.mul_smul]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp [ha_ne, hd_ne]
      ring
    have h10' : (γ' : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by rw [hγ'_coe]; rfl
    have h00' : (γ' : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ' : Matrix (Fin 2) (Fin 2) F) 1 1 := by
      rw [hγ'_coe]; rfl
    obtain ⟨m, hm⟩ := hνt γ' hγ'_mem h10' h00'
    refine ⟨m, ?_⟩
    rw [hγ'_coe] at hm
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    change Algebra.trace ℚ F (algebraMap (𝓞 F) F u * ν * (b / d)) = m
    rw [← hrat]
    change Algebra.trace ℚ F (a_u / d_u * ν * (b / d)) = m
    rwa [show a_u / d_u * ν * (b / d) = ν * (a_u / d_u * b / d) by ring]

/-- Double-dual property: a full-rank `ℤ`-lattice `M_lo ≤ L ≤ M_hi` equals its trace double dual. -/
lemma mem_of_forall_dual_trace_int {M_lo M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {L : Submodule ℤ F}
    (hlo : ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ ≤ L)
    (hhi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    {ν : F}
    (hν : ∀ b : F, (∀ x ∈ L, ∃ m : ℤ, Algebra.trace ℚ F (x * b) = m) →
      ∃ m : ℤ, Algebra.trace ℚ F (ν * b) = m) :
    ν ∈ L := by
  classical
  obtain ⟨dM, hdM_pos, hdM_mem⟩ := FormalCusp.exists_pos_nat_mem_fracIdeal M_hi⁻¹
  have hdM_ne : (dM : F) ≠ 0 := Nat.cast_ne_zero.mpr hdM_pos.ne'
  let f_emb : L →ₗ[ℤ] 𝓞 F :=
    { toFun := fun x ↦ ⟨(dM : F) * x.1, by
        have hm := FractionalIdeal.mul_mem_mul hdM_mem (hhi x.2)
        rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ M_hi.ne_zero] at hm
        obtain ⟨a, ha⟩ := (mem_one_iff (𝓞 F)⁰).mp hm
        exact ha ▸ a.2⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (dM : F) * (x.1 + y.1) = (dM : F) * x.1 + (dM : F) * y.1; exact mul_add _ _ _)
      map_smul' := fun k x ↦ Subtype.ext (by
        change (dM : F) * (k • x.1) = k • ((dM : F) * x.1); simp [zsmul_eq_mul, mul_left_comm]) }
  have _ : Module.Finite ℤ L := Module.Finite.of_injective f_emb fun x y hxy ↦
    Subtype.ext (mul_left_cancel₀ hdM_ne (congrArg Subtype.val hxy))
  have _ : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let bZ := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let v : ι → F := fun i ↦ (bZ i).1
  have hliQ : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let D : ℕ := ∏ j : ι, (c j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (c j).pos
    have hz_ex (j : ι) : ∃ z : ℤ, (D : ℚ) * c j = z := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ι ↦ (c r).den) (Finset.mem_univ j)
      refine ⟨(k : ℤ) * (c j).num, ?_⟩
      dsimp only [D]
      rw [hk, Nat.cast_mul, mul_right_comm, mul_comm ((c j).den : ℚ), Rat.mul_den_eq_num]
      push_cast; ring
    choose z hz using hz_ex
    have hsumZ : ∑ j : ι, z j • bZ j = 0 := by
      apply Subtype.ext; push_cast
      have h1 := congrArg (fun x : F ↦ (D : ℚ) • x) hc
      simp only [smul_zero, Finset.smul_sum, smul_smul, hz] at h1
      simpa only [v, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul] using h1
    have hzi : z i = 0 := Fintype.linearIndependent_iff.mp bZ.linearIndependent z hsumZ i
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact (mul_eq_zero.mp (by rw [hz i, hzi, Int.cast_zero])).resolve_left hD0
  have hspanQ : Submodule.span ℚ (Set.range v) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · obtain ⟨d₁, hd₁_pos, hd₁_mem⟩ := FormalCusp.exists_pos_nat_mem_fracIdeal M_lo
      let Ix : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
        Units.mk0 (spanSingleton (𝓞 F)⁰ x⁻¹) (spanSingleton_ne_zero_iff.mpr (inv_ne_zero hx0))
      obtain ⟨d₂, hd₂_pos, hd₂_mem⟩ := FormalCusp.exists_pos_nat_mem_fracIdeal Ix
      obtain ⟨a, ha_eq⟩ := (mem_spanSingleton (S := (𝓞 F)⁰)).mp hd₂_mem
      have ha_x : (d₂ : F) * x = algebraMap (𝓞 F) F a := by
        rw [← ha_eq, Algebra.smul_def, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      let d : ℕ := d₁ * d₂
      have hd_pos : 0 < d := mul_pos hd₁_pos hd₂_pos
      have hdx_L : (d : F) * x ∈ L := by
        refine hlo ?_
        change (d : F) * x ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F)
        have heq : (d : F) * x = a • (d₁ : F) := by
          dsimp only [d]; rw [Nat.cast_mul, mul_assoc, ha_x, mul_comm, Algebra.smul_def]
        rw [heq]; exact (M_lo : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem a hd₁_mem
      have hdx_span : (d : F) * x ∈ Submodule.span ℚ (Set.range v) := by
        let w : L := ⟨(d : F) * x, hdx_L⟩
        have hrep : (d : F) * x = ∑ i : ι, (bZ.repr w i : ℚ) • v i := by
          have h := congrArg Subtype.val (bZ.sum_repr w).symm
          simp only [Submodule.coe_sum, Submodule.coe_smul] at h
          exact h.trans (Finset.sum_congr rfl fun i _ ↦ by simp [v, Rat.smul_def, zsmul_eq_mul])
        rw [hrep]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hd_ne : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hx_eq : x = (d : ℚ)⁻¹ • ((d : F) * x) := by
        rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ hd_ne]
      rw [hx_eq]; exact Submodule.smul_mem _ _ hdx_span
  let bQ : Module.Basis ι ℚ F := Module.Basis.mk hliQ hspanQ.ge
  let bQ' := bQ.traceDual
  have hb_dual (j : ι) (x : F) (hx : x ∈ L) : ∃ m : ℤ, Algebra.trace ℚ F (x * bQ' j) = m := by
    let w : L := ⟨x, hx⟩
    refine ⟨bZ.repr w j, ?_⟩
    have hx_eq : x = ∑ i : ι, (bZ.repr w i : ℚ) • bQ i := by
      have h := congrArg Subtype.val (bZ.sum_repr w).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h.trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [Module.Basis.mk_apply]; simp [v, Rat.smul_def, zsmul_eq_mul])
    conv_lhs => rw [hx_eq]
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, bQ', bQ.trace_mul_traceDual,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hm_ex (j : ι) : ∃ m : ℤ, Algebra.trace ℚ F (ν * bQ' j) = m := hν (bQ' j) (hb_dual j)
  choose m hm using hm_ex
  have hrepr (j : ι) : bQ.repr ν j = (m j : ℚ) := by
    have h := bQ'.traceDual_repr_apply ν j
    rw [Module.Basis.traceDual_traceDual, Algebra.traceForm_apply] at h
    exact h.trans (hm j)
  have hν_eq : ν = ∑ j : ι, m j • (bZ j).1 := by
    have h := (bQ.sum_repr ν).symm
    rw [h]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr j, Module.Basis.mk_apply]; simp [v, Rat.smul_def, zsmul_eq_mul]
  rw [hν_eq]
  exact L.sum_mem fun j _ ↦ L.smul_mem (m j) (bZ j).2

lemma exists_pos_nat_mul_mem_stabLattice {Γ : Subgroup (GL (Fin 2) F)}
    (M_hi I_b : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hbnd : ∀ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈
        (I_b : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ d : ℕ, 0 < d ∧ ∀ ν ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F), (d : ℤ) • ν ∈ stabLattice Γ M_hi := by
  let dual1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) (dual_ne_zero ℤ ℚ one_ne_zero)
  obtain ⟨d, hd_pos, hd_mem⟩ := FormalCusp.exists_pos_nat_mem_fracIdeal (dual1 * (M_hi * I_b)⁻¹)
  refine ⟨d, hd_pos, fun ν hν ↦ ⟨?_, fun γ hγ h10 h00 ↦ ?_⟩⟩
  · simpa [zsmul_eq_mul, Algebra.smul_def] using
      (M_hi : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem (d : 𝓞 F) hν
  · have hmul := FractionalIdeal.mul_mem_mul hd_mem
      (FractionalIdeal.mul_mem_mul hν (hbnd γ hγ h10 h00))
    have hJ : ((dual1 * (M_hi * I_b)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
        ((M_hi : FractionalIdeal (𝓞 F)⁰ F) * (I_b : FractionalIdeal (𝓞 F)⁰ F)) =
        dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul,
        inv_mul_cancel_right₀ (mul_ne_zero M_hi.ne_zero I_b.ne_zero)]; rfl
    rw [hJ] at hmul
    have hrew : (d : ℤ) • ν *
        ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1) =
        (d : F) * (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1)) := by
      simp [zsmul_eq_mul, mul_assoc]
    rw [hrew]; exact trace_mem_int_of_mem_dual hmul

end StabDefs

section QSeriesActions

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Translation action `f(τ) ↦ f(τ + b)` as a ring endomorphism of `FormalQSeries F M ℂ`. -/
def transQSeriesHom (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : F) :
    FormalQSeries F M ℂ →+* FormalQSeries F M ℂ :=
  borelQSeriesHom (s := (1 : F)) NumberField.isTotallyPositive_one b
    (fun _ h ↦ by rwa [one_mul])

lemma transQSeriesHom_coeff (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : F)
    (f : FormalQSeries F M ℂ) (ν : PosSupport M) :
    (transQSeriesHom M b f).coeff ν =
      f.coeff ν * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (ν.1 * b) : ℝ) : ℂ)) := by
  have hm : (1 : F)⁻¹ * ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by simpa using ν.2.1
  simp only [transQSeriesHom, borelQSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    hm, ↓reduceDIte]
  have hν : posSupportInv NumberField.isTotallyPositive_one ν hm = ν :=
    Subtype.ext (by change (1 : F)⁻¹ * ν.1 = ν.1; simp)
  rw [hν, inv_one, one_mul, ← Complex.ofReal_sum, sum_realEmb_eq_trace]

lemma transQSeriesHom_eq_self_iff (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : F)
    (f : FormalQSeries F M ℂ) :
    transQSeriesHom M b f = f ↔
      ∀ ν : PosSupport M, f.coeff ν ≠ 0 → ∃ m : ℤ, Algebra.trace ℚ F (ν.1 * b) = m := by
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · intro heq ν hne
    have hc := congrArg (fun g : FormalQSeries F M ℂ ↦ g.coeff ν) heq
    rw [transQSeriesHom_coeff] at hc
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (ν.1 * b) : ℝ) : ℂ)) = 1 :=
      mul_left_cancel₀ hne (hc.trans (mul_one _).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨m, ?_⟩
    have hm' : ((Algebra.trace ℚ F (ν.1 * b) : ℝ) : ℂ) = (m : ℂ) :=
      mul_left_cancel₀ h2pi_ne (by linear_combination hm)
    exact_mod_cast hm'
  · intro hall
    ext ν; rw [transQSeriesHom_coeff]
    by_cases h0 : f.coeff ν = 0
    · simp [h0]
    · obtain ⟨m, hm⟩ := hall ν h0
      rw [hm]; push_cast
      rw [show (2 * Real.pi * Complex.I * (m : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma transQSeriesHom_injective (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : F) :
    Function.Injective (transQSeriesHom M b) := fun f g hfg ↦ by
  ext ν
  have hc := congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff ν) hfg
  rw [transQSeriesHom_coeff, transQSeriesHom_coeff] at hc
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) hc

lemma isConvergentQSeries_transQSeriesHom (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (b : F)
    {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) :
    IsConvergentQSeries (transQSeriesHom M b f)
      (fun τ ↦ Ffn (Matrix.GeneralLinearGroup.upperRightHom b • τ)) := by
  have hmat : borelMat (1 : F) b one_ne_zero = Matrix.GeneralLinearGroup.upperRightHom b := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [borelMat_coe, Matrix.GeneralLinearGroup.upperRightHom]
  simpa only [transQSeriesHom, hmat] using
    isConvergentQSeries_borelQSeriesHom (s := (1 : F)) NumberField.isTotallyPositive_one b
      (fun _ h ↦ by rwa [one_mul]) hf

/-- Unit-scaling action `f(τ) ↦ f(u τ)` as a ring endomorphism of `FormalQSeries F M ℂ`. -/
def unitQSeriesHom (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    FormalQSeries F M ℂ →+* FormalQSeries F M ℂ :=
  borelQSeriesHom (s := algebraMap (𝓞 F) F u)
    (NumberField.mem_totallyPositiveIntegerUnits.mp hu) 0
    (fun ν hν ↦ by rw [← Algebra.smul_def (u : 𝓞 F) ν]; exact (M : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem _ hν)

lemma unitQSeriesHom_apply (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (f : FormalQSeries F M ℂ) :
    unitQSeriesHom M hu f = FormalQSeries.smulUnit u hu f := by
  let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  have huinv : (algebraMap (𝓞 F) F u)⁻¹ = algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) := by
    change (uF : F)⁻¹ = _; rw [← Units.val_inv_eq_inv_val]; rfl
  ext ν
  have hm : (algebraMap (𝓞 F) F u)⁻¹ * ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [huinv, ← Algebra.smul_def ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ν.1]
    exact (M : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem _ ν.2.1
  simp only [unitQSeriesHom, borelQSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    hm, ↓reduceDIte]
  change _ = f.coeff (PosSupport.smulUnit u⁻¹ (Subgroup.inv_mem _ hu) ν)
  have hsub : posSupportInv (NumberField.mem_totallyPositiveIntegerUnits.mp hu) ν hm =
      PosSupport.smulUnit u⁻¹ (Subgroup.inv_mem _ hu) ν :=
    Subtype.ext (by change (algebraMap (𝓞 F) F u)⁻¹ * ν.1 = algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) * ν.1; rw [huinv])
  simp [hsub]

lemma unitQSeriesHom_injective (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    Function.Injective (unitQSeriesHom M hu) := fun f g hfg ↦ by
  rw [unitQSeriesHom_apply, unitQSeriesHom_apply] at hfg
  exact smulUnit_injective M u hu hfg

lemma isConvergentQSeries_unitQSeriesHom (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {u : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) :
    IsConvergentQSeries (unitQSeriesHom M hu f)
      (fun τ ↦ Ffn (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1 • τ)) := by
  rw [unitQSeriesHom_apply]; exact isConvergentQSeries_smulUnit hu hf

end QSeriesActions

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
