module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Mathlib.Tactic.Lemma

/-!
# Level-Section Action of Complex Möbius Isogenies

For any `M : Matrix (Fin 2) (Fin 2) F` preserving `polarizationLattice P₀`:
1. `matrix_entries_of_preserves_polarizationLattice`: `M 0 0, M 1 1 ∈ 1`, `M 0 1 ∈ P₀⁻¹ 𝔡⁻¹`,
   and `M 1 0 ∈ (P₀⁻¹ 𝔡⁻¹)⁻¹`;
2. `rmDualIdeal_vecMul_mem`: `v ↦ v ᵥ* M` automatically preserves `rmDualIdeal0 P₀ e N ×
   rmDualIdeal1 e N` for every `e : F` and `N : ℕ`;
3. `rmLevelIndexMapOfMatrix`: explicit `τ`-independent additive (and `𝓞 F`-equivariant)
   endomorphism `π : RMLevelIndex P₀ e N →+ RMLevelIndex P₀ e N`;
4. `fiberSections_comp_rm_moebius_isogeny`: for any `φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ))`
   realizing `rmMoebiusMap 1 γ τ`,
   `X.fiberSections (X.ηU τ) ω ≫ φ = X.fiberSections (X.ηU (γ • τ)) (π ω)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  New New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section MoebiusKernelLevel

variable {F : Type} [Field F] [NumberField F]

/-- Fractional-ideal cancellation: if `I ≠ 0` and `t * x ∈ I * K` for all `t ∈ I`, then `x ∈ K`. -/
private lemma mem_fractionalIdeal_of_forall_mul_mem_frac
    {I K : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {x : F}
    (hx : ∀ t ∈ I, t * x ∈ I * K) : x ∈ K := by
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I ≤ I * K := by
    rw [FractionalIdeal.mul_le]
    intro y hy t ht
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
    have heq : (r • x) * t = r • (t * x) := by simp only [Algebra.smul_def]; ring
    rw [heq]
    exact (I * K).coeToSubmodule.smul_mem r (hx t ht)
  have hle' : FractionalIdeal.spanSingleton (𝓞 F)⁰ x ≤ K := by
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ x
        = (FractionalIdeal.spanSingleton (𝓞 F)⁰ x * I) * I⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hI, mul_one]
      _ ≤ (I * K) * I⁻¹ := mul_le_mul_left hle I⁻¹
      _ = K := by rw [mul_comm I K, mul_assoc, mul_inv_cancel₀ hI, mul_one]
  exact hle' (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ x)

/-- Any `2 × 2` matrix preserving `polarizationLattice P₀` under right multiplication lies in the
row endomorphism order `[[1, J], [J⁻¹, 1]]`, where `J = P₀⁻¹ 𝔡⁻¹`. -/
theorem matrix_entries_of_preserves_polarizationLattice
    (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {M : Matrix (Fin 2) (Fin 2) F}
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* M ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    let J : FractionalIdeal (𝓞 F)⁰ F :=
      (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1
    M 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
    M 0 1 ∈ J ∧
    M 1 0 ∈ J⁻¹ ∧
    M 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  intro J
  have hJ0 : J ≠ 0 := mul_ne_zero (inv_ne_zero P₀.ne_zero)
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have h10 := hM ![1, 0] (mem_polarizationLattice.mpr
    ⟨FractionalIdeal.one_mem_one _, FractionalIdeal.zero_mem _⟩)
  rw [mem_polarizationLattice] at h10
  have h00 : M 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h10.1
  have h01 : M 0 1 ∈ J := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h10.2
  have hrow1 (t : F) (ht : t ∈ J) :
      t * M 1 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ t * M 1 1 ∈ J := by
    have h := hM ![0, t] (mem_polarizationLattice.mpr ⟨FractionalIdeal.zero_mem _, ht⟩)
    rw [mem_polarizationLattice] at h
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h
  refine ⟨h00, h01, ?_, ?_⟩
  · refine mem_fractionalIdeal_of_forall_mul_mem_frac hJ0 fun t ht ↦ ?_
    rw [mul_inv_cancel₀ hJ0]; exact (hrow1 t ht).1
  · refine mem_fractionalIdeal_of_forall_mul_mem_frac hJ0 fun t ht ↦ ?_
    rw [mul_one]; exact (hrow1 t ht).2

/-- A matrix preserving `polarizationLattice P₀` automatically preserves the dual-lattice
coordinate ideals `rmDualIdeal0 P₀ e N × rmDualIdeal1 e N` for all `e : F` and `N : ℕ`. -/
theorem rmDualIdeal_vecMul_mem
    (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) {M : Matrix (Fin 2) (Fin 2) F}
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* M ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    {v : Fin 2 → F} (hv0 : v 0 ∈ rmDualIdeal0 P₀ e N) (hv1 : v 1 ∈ rmDualIdeal1 e N) :
    (v ᵥ* M) 0 ∈ rmDualIdeal0 P₀ e N ∧ (v ᵥ* M) 1 ∈ rmDualIdeal1 e N := by
  obtain ⟨h00, h01, h10, h11⟩ := matrix_entries_of_preserves_polarizationLattice P₀ hM
  let K : FractionalIdeal (𝓞 F)⁰ F := (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * e))⁻¹
  let D : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.dual ℤ ℚ 1
  have hD0 : D ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hP0 : (P₀ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := P₀.ne_zero
  have hv0' : v 0 ∈ K * (P₀ : FractionalIdeal (𝓞 F)⁰ F) := hv0
  have hv1' : v 1 ∈ K * D := hv1
  have h10' : M 1 0 ∈ (P₀ : FractionalIdeal (𝓞 F)⁰ F) * D⁻¹ := by
    have heq : ((P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * D)⁻¹ =
        (P₀ : FractionalIdeal (𝓞 F)⁰ F) * D⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    rwa [heq] at h10
  have h_00 : v 0 * M 0 0 ∈ K * (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [mul_one] using FractionalIdeal.mul_mem_mul hv0' h00
  have h_10 : v 1 * M 1 0 ∈ K * (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul := FractionalIdeal.mul_mem_mul hv1' h10'
    have hid : (K * D) * ((P₀ : FractionalIdeal (𝓞 F)⁰ F) * D⁻¹) =
        K * (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      calc (K * D) * ((P₀ : FractionalIdeal (𝓞 F)⁰ F) * D⁻¹)
          = K * (P₀ : FractionalIdeal (𝓞 F)⁰ F) * (D * D⁻¹) := by ring
        _ = K * (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by rw [mul_inv_cancel₀ hD0, mul_one]
    rwa [hid] at hmul
  have h_01 : v 0 * M 0 1 ∈ K * D := by
    have hmul := FractionalIdeal.mul_mem_mul hv0' h01
    have hid : (K * (P₀ : FractionalIdeal (𝓞 F)⁰ F)) *
        ((P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * D) = K * D := by
      calc (K * (P₀ : FractionalIdeal (𝓞 F)⁰ F)) * ((P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * D)
          = K * ((P₀ : FractionalIdeal (𝓞 F)⁰ F) * (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) * D := by ring
        _ = K * D := by rw [mul_inv_cancel₀ hP0, mul_one]
    rwa [hid] at hmul
  have h_11 : v 1 * M 1 1 ∈ K * D := by
    simpa [mul_one] using FractionalIdeal.mul_mem_mul hv1' h11
  refine ⟨?_, ?_⟩
  · change (v ᵥ* M) 0 ∈ (K * (P₀ : FractionalIdeal (𝓞 F)⁰ F)).coeToSubmodule
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact (K * (P₀ : FractionalIdeal (𝓞 F)⁰ F)).coeToSubmodule.add_mem h_00 h_10
  · change (v ᵥ* M) 1 ∈ (K * D).coeToSubmodule
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact (K * D).coeToSubmodule.add_mem h_01 h_11

/-- Explicit `τ`-independent additive endomorphism of `RMLevelIndex P₀ e N` induced by right
multiplication `v ↦ v ᵥ* M` for any matrix `M` preserving `polarizationLattice P₀`. -/
def rmLevelIndexMapOfMatrix (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* M ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    RMLevelIndex P₀ e N →+ RMLevelIndex P₀ e N :=
  let q0 := (rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P₀ e N)
  let q1 := (rmLatIdeal1 P₀).submoduleOf (rmDualIdeal1 e N)
  let f0 : rmDualIdeal0 P₀ e N →ₗ[ℤ] RMLevelIndex P₀ e N :=
    { toFun := fun x ↦
        (Submodule.Quotient.mk ⟨(![x.1, 0] ᵥ* M) 0,
            (rmDualIdeal_vecMul_mem P₀ e N hM (v := ![x.1, 0]) x.2 (Submodule.zero_mem _)).1⟩,
         Submodule.Quotient.mk ⟨(![x.1, 0] ᵥ* M) 1,
            (rmDualIdeal_vecMul_mem P₀ e N hM (v := ![x.1, 0]) x.2 (Submodule.zero_mem _)).2⟩)
      map_add' := fun x y ↦ by
        apply Prod.ext <;>
          · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      map_smul' := fun k x ↦ by
        apply Prod.ext <;>
          · dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
            rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]; ring }
  let f1 : rmDualIdeal1 e N →ₗ[ℤ] RMLevelIndex P₀ e N :=
    { toFun := fun y ↦
        (Submodule.Quotient.mk ⟨(![0, y.1] ᵥ* M) 0,
            (rmDualIdeal_vecMul_mem P₀ e N hM (v := ![0, y.1]) (Submodule.zero_mem _) y.2).1⟩,
         Submodule.Quotient.mk ⟨(![0, y.1] ᵥ* M) 1,
            (rmDualIdeal_vecMul_mem P₀ e N hM (v := ![0, y.1]) (Submodule.zero_mem _) y.2).2⟩)
      map_add' := fun x y ↦ by
        apply Prod.ext <;>
          · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      map_smul' := fun k x ↦ by
        apply Prod.ext <;>
          · dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
            rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
            simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]; ring }
  have hLat1_iff (u : F) : u ∈ rmLatIdeal1 P₀ ↔
      u ∈ (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rw [rmLatIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      coe_polarizationCoordinateIdeal]
  have hf0 : q0 ≤ LinearMap.ker f0 := fun x hx ↦ by
    have hlat := mem_polarizationLattice.mp
      (hM ![x.1, 0] (mem_polarizationLattice.mpr ⟨hx, FractionalIdeal.zero_mem _⟩))
    rw [LinearMap.mem_ker]; apply Prod.ext
    · exact (Submodule.Quotient.mk_eq_zero q0).mpr hlat.1
    · exact (Submodule.Quotient.mk_eq_zero q1).mpr ((hLat1_iff _).mpr hlat.2)
  have hf1 : q1 ≤ LinearMap.ker f1 := fun y hy ↦ by
    have hlat := mem_polarizationLattice.mp
      (hM ![0, y.1] (mem_polarizationLattice.mpr ⟨FractionalIdeal.zero_mem _, (hLat1_iff _).mp hy⟩))
    rw [LinearMap.mem_ker]; apply Prod.ext
    · exact (Submodule.Quotient.mk_eq_zero q0).mpr hlat.1
    · exact (Submodule.Quotient.mk_eq_zero q1).mpr ((hLat1_iff _).mpr hlat.2)
  let g0 := (Submodule.liftQ q0 f0 hf0).toAddMonoidHom
  let g1 := (Submodule.liftQ q1 f1 hf1).toAddMonoidHom
  (g0.comp (AddMonoidHom.fst _ _)) + (g1.comp (AddMonoidHom.snd _ _))

/-- Evaluation of `rmLevelIndexMapOfMatrix` on quotient classes. -/
theorem rmLevelIndexMapOfMatrix_mk (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* M ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (x : rmDualIdeal0 P₀ e N) (y : rmDualIdeal1 e N) :
    rmLevelIndexMapOfMatrix P₀ e N M hM (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
      let h := rmDualIdeal_vecMul_mem P₀ e N hM (v := ![x.1, y.1]) x.2 y.2
      (Submodule.Quotient.mk ⟨(![x.1, y.1] ᵥ* M) 0, h.1⟩,
       Submodule.Quotient.mk ⟨(![x.1, y.1] ᵥ* M) 1, h.2⟩) := by
  apply Prod.ext <;>
    · change Submodule.Quotient.mk _ + Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `rmLevelIndexMapOfMatrix` is `𝓞 F`-equivariant for `rmLevelIndexSmul`. -/
theorem rmLevelIndexMapOfMatrix_smul (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* M ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (d : 𝓞 F) (ω : RMLevelIndex P₀ e N) :
    rmLevelIndexMapOfMatrix P₀ e N M hM (rmLevelIndexSmul P₀ e N d ω) =
      rmLevelIndexSmul P₀ e N d (rmLevelIndexMapOfMatrix P₀ e N M hM ω) := by
  rcases ω with ⟨a, b⟩
  let x : rmDualIdeal0 P₀ e N := Quotient.out a
  let y : rmDualIdeal1 e N := Quotient.out b
  have ha : a = Submodule.Quotient.mk x := (Quotient.out_eq a).symm
  have hb : b = Submodule.Quotient.mk y := (Quotient.out_eq b).symm
  have hxy : rmLevelIndexMapOfMatrix P₀ e N M hM (a, b) =
      let h := rmDualIdeal_vecMul_mem P₀ e N hM (v := ![x.1, y.1]) x.2 y.2
      (Submodule.Quotient.mk ⟨(![x.1, y.1] ᵥ* M) 0, h.1⟩,
       Submodule.Quotient.mk ⟨(![x.1, y.1] ᵥ* M) 1, h.2⟩) := by
    rw [ha, hb]; exact rmLevelIndexMapOfMatrix_mk P₀ e N M hM x y
  let w := ![x.1, y.1] ᵥ* M
  have hw := rmDualIdeal_vecMul_mem P₀ e N hM (v := ![x.1, y.1]) x.2 y.2
  rw [hxy, rmLevelIndexSmul, rmLevelIndexSmul]
  dsimp only [rmThetaLift, rmDualLift1]
  rw [rmLevelIndexMapOfMatrix_mk]
  have hq0 : w 0 - (Quotient.out (Submodule.Quotient.mk ⟨w 0, hw.1⟩ : RMThetaIndex P₀ e N) :
      rmDualIdeal0 P₀ e N).1 ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P₀ e N))).mp
      (Quotient.out_eq (Submodule.Quotient.mk ⟨w 0, hw.1⟩ : RMThetaIndex P₀ e N)).symm
  have hq1 : w 1 - (Quotient.out (Submodule.Quotient.mk ⟨w 1, hw.2⟩ : RMDualIndex1 P₀ e N) :
      rmDualIdeal1 e N).1 ∈ rmLatIdeal1 P₀ :=
    (Submodule.Quotient.eq ((rmLatIdeal1 P₀).submoduleOf (rmDualIdeal1 e N))).mp
      (Quotient.out_eq (Submodule.Quotient.mk ⟨w 1, hw.2⟩ : RMDualIndex1 P₀ e N)).symm
  apply Prod.ext
  · rw [Submodule.Quotient.eq]
    have hsm := Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) d hq0
    rw [Algebra.smul_def] at hsm
    change _ ∈ ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    convert hsm using 1
    simp only [Submodule.coe_subtype, Submodule.coe_sub, w, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, x, y]; ring
  · rw [Submodule.Quotient.eq]
    have hsm := Submodule.smul_mem
      ((polarizationCoordinateIdeal P₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) d hq1
    rw [Algebra.smul_def] at hsm
    change _ ∈ ((polarizationCoordinateIdeal P₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    convert hsm using 1
    simp only [Submodule.coe_subtype, Submodule.coe_sub, w, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, x, y]; ring

section TotallyRealLevel

variable [NumberField.IsTotallyReal F]

/-- On complex lifts, `rmMoebiusMap 1 γ τ (rmLevelLift P₀ e N τ ω)` agrees modulo
`rmLattice P₀ (γ • τ)` with `rmLevelLift P₀ e N (γ • τ) (rmLevelIndexMapOfMatrix ... ω)`. -/
theorem rmMoebiusMap_rmLevelLift_sub_mem (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P₀ e N) :
    rmMoebiusMap 1 γ τ (rmLevelLift P₀ e N τ ω) -
        rmLevelLift P₀ e N (γ • τ)
          (rmLevelIndexMapOfMatrix P₀ e N (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω) ∈
      rmLattice P₀ (γ • τ) := by
  classical
  let M : Matrix (Fin 2) (Fin 2) F := (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)
  let ω' := rmLevelIndexMapOfMatrix P₀ e N M hM ω
  let x : rmDualIdeal0 P₀ e N := Quotient.out ω.1
  let y : rmDualIdeal1 e N := Quotient.out ω.2
  let x0 : F := if ω.1 = 0 then 0 else rmThetaLift P₀ e N ω.1
  let x1 : F := if ω.2 = 0 then 0 else rmDualLift1 P₀ e N ω.2
  let y0 : F := if ω'.1 = 0 then 0 else rmThetaLift P₀ e N ω'.1
  let y1 : F := if ω'.2 = 0 then 0 else rmDualLift1 P₀ e N ω'.2
  have hl0 (a : RMThetaIndex P₀ e N) :
      rmThetaLift P₀ e N a - (if a = 0 then 0 else rmThetaLift P₀ e N a) ∈ rmLatIdeal0 (F := F) := by
    split_ifs with h
    · simpa [h] using rmThetaLift_zero_mem_lat P₀ e N
    · simp
  have hl1 (b : RMDualIndex1 P₀ e N) :
      rmDualLift1 P₀ e N b - (if b = 0 then 0 else rmDualLift1 P₀ e N b) ∈ rmLatIdeal1 P₀ := by
    split_ifs with h
    · simpa [h] using (show rmDualLift1 P₀ e N (0 : RMDualIndex1 P₀ e N) ∈ rmLatIdeal1 P₀ from
        (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P₀).submoduleOf (rmDualIdeal1 e N))).mp
          (Quotient.out_eq (0 : RMDualIndex1 P₀ e N)))
    · simp
  have hω'_eq : ω' =
      let h := rmDualIdeal_vecMul_mem P₀ e N hM (v := ![x.1, y.1]) x.2 y.2
      (Submodule.Quotient.mk ⟨(![x.1, y.1] ᵥ* M) 0, h.1⟩,
       Submodule.Quotient.mk ⟨(![x.1, y.1] ᵥ* M) 1, h.2⟩) := by
    dsimp only [ω']
    conv_lhs => rw [show ω = (Submodule.Quotient.mk x, Submodule.Quotient.mk y) from
      Prod.ext (Quotient.out_eq ω.1).symm (Quotient.out_eq ω.2).symm]
    exact rmLevelIndexMapOfMatrix_mk P₀ e N M hM x y
  have hLat1_iff (u : F) : u ∈ rmLatIdeal1 P₀ ↔
      u ∈ (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rw [rmLatIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      coe_polarizationCoordinateIdeal]
  have hdiff_in : ![x0, x1] - ![x.1, y.1] ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) := by
    refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
    · have h := neg_mem (hl0 ω.1)
      rw [neg_sub] at h; exact h
    · have h := (hLat1_iff _).mp (neg_mem (hl1 ω.2))
      rw [neg_sub] at h; exact h
  have hMdiff := mem_polarizationLattice.mp (hM _ hdiff_in)
  have hq0 : (![x.1, y.1] ᵥ* M) 0 - rmThetaLift P₀ e N ω'.1 ∈ rmLatIdeal0 (F := F) :=
    (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P₀ e N))).mp
      ((congrArg Prod.fst hω'_eq).symm.trans (Quotient.out_eq ω'.1).symm)
  have hq1 : (![x.1, y.1] ᵥ* M) 1 - rmDualLift1 P₀ e N ω'.2 ∈ rmLatIdeal1 P₀ :=
    (Submodule.Quotient.eq ((rmLatIdeal1 P₀).submoduleOf (rmDualIdeal1 e N))).mp
      ((congrArg Prod.snd hω'_eq).symm.trans (Quotient.out_eq ω'.2).symm)
  have hvec : rmMoebiusMap 1 γ τ (rmLevelLift P₀ e N τ ω) - rmLevelLift P₀ e N (γ • τ) ω' =
      rmPeriodMap (γ • τ) (![x0, x1] ᵥ* M - ![y0, y1]) := by
    rw [rmLevelLift, rmMoebiusMap_rmPeriodMap 1 hγ, one_smul, rmLevelLift, ← map_sub]
  rw [hvec]
  refine ⟨![x0, x1] ᵥ* M - ![y0, y1], ?_, rfl⟩
  change _ ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · have hsplit : (![x0, x1] ᵥ* M - ![y0, y1]) 0 =
        ((![x0, x1] - ![x.1, y.1]) ᵥ* M) 0 + ((![x.1, y.1] ᵥ* M) 0 - rmThetaLift P₀ e N ω'.1) +
        (rmThetaLift P₀ e N ω'.1 - y0) := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    rw [hsplit]
    exact (1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem
      ((1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem hMdiff.1 hq0) (hl0 ω'.1)
  · have hsplit : (![x0, x1] ᵥ* M - ![y0, y1]) 1 =
        ((![x0, x1] - ![x.1, y.1]) ᵥ* M) 1 + ((![x.1, y.1] ᵥ* M) 1 - rmDualLift1 P₀ e N ω'.2) +
        (rmDualLift1 P₀ e N ω'.2 - y1) := by
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    rw [hsplit]
    let J : FractionalIdeal (𝓞 F)⁰ F :=
      (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1
    exact J.coeToSubmodule.add_mem
      (J.coeToSubmodule.add_mem hMdiff.2 ((hLat1_iff _).mp hq1)) ((hLat1_iff _).mp (hl1 ω'.2))

/-- **Level-section action of any Möbius fiber isogeny**: if `γ ∈ GL₂⁺(F)` satisfies
`∀ v ∈ L, v ᵥ* γ⁻¹ ∈ L` (automatic under the Stage-1a/1b hypothesis `hlat`) and `φ` realizes
`rmMoebiusMap 1 γ τ`, then `φ` carries `X.fiberSections (X.ηU τ) ω` to
`X.fiberSections (X.ηU (γ • τ)) (π ω)` for the explicit `τ`-independent `AddMonoidHom`
`π = rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) γ⁻¹ hM`. -/
theorem fiberSections_comp_rm_moebius_isogeny
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F)
    (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X.u τ).expMap z ≫ φ = (X.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z))
    (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
    X.fiberSections (X.ηU τ) ω ≫ φ =
      X.fiberSections (X.ηU (γ • τ))
        (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n))
          (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) hM ω) := by
  have hsec (τ' : HilbertHalfSpace F) (ω' : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
      X.fiberSections (X.ηU τ') ω' =
        (X.u τ').expMap (rmLevelLift P₀ e (r ^ i * (r * r * n)) τ' ω') := by
    let ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ')
    apply OverMorphism.ext
    refine ht.isPullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
    rw [RMConcreteFamily.fiberSections, ht.pullSection_comp]
    have hσ := X.σ_at ω' τ'
    rw [ht.pointEquiv_apply] at hσ
    exact congrArg CommaMorphism.left hσ
  rw [hsec τ ω, hsec (γ • τ), hφ_exp]
  refine sub_eq_zero.mp ?_
  rw [← map_sub, ← (X.u (γ • τ)).eq_zero_iff, X.u_lattice (γ • τ)]
  exact rmMoebiusMap_rmLevelLift_sub_mem P₀ e (r ^ i * (r * r * n)) hγ hM τ ω

end TotallyRealLevel

end MoebiusKernelLevel

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
