module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitGroup

/-!
# Orbit Lattice Action of `diamondOrbitSubgroup`

For `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` with `𝔞 = diamondOrbitIdeal P 𝔫 c₀ γ`, the adelic relation
`componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ⁻¹ * componentRep P c₀ * u`
(`u ∈ K1 𝔫`) implies that the row action `v ↦ v ᵥ* γ⁻¹` carries `polarizationLattice (P.t c₀)`
bijectively onto `𝔞 ⊕ 𝔞 · (P.t c₀)⁻¹ 𝔡⁻¹`.

When `𝔞` is an integral ideal of `𝓞 F`, this gives the exact submodule equality
`v ∈ polarizationLattice (P.t c₀) ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • polarizationLattice (P.t c₀)` and
`Submodule.map (vecMulRightLinear γ⁻¹) (polarizationLattice (P.t c₀)) =
𝔞 • polarizationLattice (P.t c₀)`. We also provide:
1. `exists_diamondOrbitSubgroup_of_integralIdeal`: lifting any integral ideal prime to `𝔫` in
   `diamondStab 𝔫` directly to `diamondOrbitSubgroup P 𝔫 c₀` with integral ideal;
2. `exists_rescaled_diamondOrbit_integral`: rescaling any `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` by a
   positive natural scalar (which acts trivially on `ℍ^F`) so the resulting ideal is integral.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section OrbitLattice

variable {F : Type} [Field F] [NumberField F]

/-- The `𝓞 F`-linear right-multiplication map `v ↦ v ᵥ* M` on row vectors `Fin 2 → F`. -/
def vecMulRightLinear (M : Matrix (Fin 2) (Fin 2) F) : (Fin 2 → F) →ₗ[𝓞 F] (Fin 2 → F) where
  toFun v := v ᵥ* M
  map_add' u v := by ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  map_smul' c v := by
    change ((c : F) • v) ᵥ* M = (c : F) • (v ᵥ* M)
    exact Matrix.smul_vecMul (c : F) v M

omit [NumberField F] in
@[simp]
theorem vecMulRightLinear_apply (M : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F) :
    vecMulRightLinear M v = v ᵥ* M :=
  rfl

/-- Cancellation of a nonzero integral ideal `𝔞` in a fractional-ideal containment:
if `a * x ∈ 𝔞 * J` for all `a ∈ 𝔞`, then `x ∈ J`. -/
theorem mem_fractionalIdeal_of_forall_mul_mem {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    {J : FractionalIdeal (𝓞 F)⁰ F} {x : F}
    (hx : ∀ a ∈ 𝔞, (a : F) * x ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * J) :
    x ∈ J := by
  let A : FractionalIdeal (𝓞 F)⁰ F := (𝔞 : FractionalIdeal (𝓞 F)⁰ F)
  have hA0 : A ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * A ≤ A * J := by
    rw [FractionalIdeal.mul_le]
    intro y hy z hz
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hz
    have heq : (r • x) * (a : F) = r • ((a : F) * x) := by simp only [Algebra.smul_def]; ring
    rw [heq]
    exact (A * J).coeToSubmodule.smul_mem r (hx a ha)
  have hle' : FractionalIdeal.spanSingleton (𝓞 F)⁰ x ≤ J := by
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ x
        = (FractionalIdeal.spanSingleton (𝓞 F)⁰ x * A) * A⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hA0, mul_one]
      _ ≤ (A * J) * A⁻¹ := mul_le_mul_left hle A⁻¹
      _ = J := by rw [mul_comm A J, mul_assoc, mul_inv_cancel₀ hA0, mul_one]
  exact hle' (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ x)

/-- Coordinatewise characterization of `𝔞 • polarizationLattice c` for an integral ideal `𝔞`. -/
theorem mem_ideal_smul_polarizationLattice_iff (𝔞 : Ideal (𝓞 F))
    (c : FractionalIdeal (𝓞 F)⁰ F) (w : Fin 2 → F) :
    w ∈ 𝔞 • polarizationLattice c ↔
      w 0 ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ∧
      w 1 ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) *
        (c⁻¹ * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
  let A : FractionalIdeal (𝓞 F)⁰ F := (𝔞 : FractionalIdeal (𝓞 F)⁰ F)
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    c⁻¹ * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  constructor
  · intro hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro a ha v hv
      obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
      have haA : (a : F) ∈ A := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a, ha, rfl⟩
      exact ⟨by simpa only [Pi.smul_apply, Algebra.smul_def, mul_one] using
          FractionalIdeal.mul_mem_mul haA hv0,
        by simpa only [Pi.smul_apply, Algebra.smul_def] using
          FractionalIdeal.mul_mem_mul haA hv1⟩
    · intro x y hx hy
      exact ⟨A.coeToSubmodule.add_mem hx.1 hy.1, (A * J).coeToSubmodule.add_mem hx.2 hy.2⟩
  · rintro ⟨hw0, hw1⟩
    rw [show w = ![w 0, 0] + ![0, w 1] by ext i; fin_cases i <;> simp]
    refine Submodule.add_mem _ ?_ ?_
    · obtain ⟨a, ha, ha_eq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hw0
      have h10 : (![1, 0] : Fin 2 → F) ∈ polarizationLattice c :=
        mem_polarizationLattice.mpr ⟨FractionalIdeal.one_mem_one _, FractionalIdeal.zero_mem _⟩
      have hsm : a • (![1, 0] : Fin 2 → F) = ![w 0, 0] := by
        ext i; fin_cases i <;> simp [Algebra.smul_def, ha_eq]
      exact hsm ▸ Submodule.smul_mem_smul ha h10
    · have hmem : w 1 ∈ (A : Submodule (𝓞 F) F) * (J : Submodule (𝓞 F) F) := by
        rw [← FractionalIdeal.coeToSubmodule_mul]; exact hw1
      refine Submodule.mul_induction_on hmem ?_ fun x y hx hy ↦ ?_
      · intro x hx y hy
        obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx
        have h0y : (![0, y] : Fin 2 → F) ∈ polarizationLattice c :=
          mem_polarizationLattice.mpr ⟨FractionalIdeal.zero_mem _, hy⟩
        have hsm : a • (![0, y] : Fin 2 → F) = ![0, (a : F) * y] := by
          ext i; fin_cases i <;> simp [Algebra.smul_def]
        exact hsm ▸ Submodule.smul_mem_smul ha h0y
      · rw [show (![0, x + y] : Fin 2 → F) = ![0, x] + ![0, y] by ext i; fin_cases i <;> simp]
        exact Submodule.add_mem _ hx hy

/-- Any `u ∈ K1 𝔫` conjugated by `componentRep P c₀` stabilizes the finite adelic row lattice
of `P.t c₀`. -/
theorem conj_componentRep_mem_adelicPolarizationStabilizer
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) :
    componentRep P c₀ * u * (componentRep P c₀)⁻¹ ∈ adelicPolarizationStabilizer (P.t c₀) := by
  rw [adelicPolarizationStabilizer, TauCeti.mem_finiteAdelicRowStabilizer_iff_entries]
  obtain ⟨hu_int, _, _, _⟩ := mem_level1_iff.mp hu
  have hdet : u.det ∈ integralUnits (𝓞 F) F := det_K1 𝔫 ▸ Subgroup.mem_map_of_mem _ hu
  let d : Fin 2 → 𝔸ᶠ[𝓞 F, F]ˣ := ![P.ϖ c₀, 1]
  have hcomp : componentRep P c₀ = TauCeti.diagGL d := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp, TauCeti.diagGL_mul_mul_inv_apply_self]; exact hu_int 0 0
  · rw [hcomp, TauCeti.diagGL_mul_mul_inv_apply]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, Units.val_one, mul_one]
    rw [mem_finiteAdelicIdeal_iff (P.ϖ c₀) (P.toFractionalIdeal_ϖ c₀), ← mul_assoc,
      Units.inv_mul, one_mul]
    exact hu_int 0 1
  · rw [hcomp, TauCeti.diagGL_mul_mul_inv_apply]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, one_mul]
    rw [mem_finiteAdelicIdeal_iff (P.ϖ c₀)⁻¹ (by rw [map_inv, P.toFractionalIdeal_ϖ c₀]),
      inv_inv, mul_comm _ (↑(P.ϖ c₀)⁻¹ : 𝔸ᶠ[𝓞 F, F]), ← mul_assoc, Units.mul_inv, one_mul]
    exact hu_int 1 0
  · rw [hcomp, TauCeti.diagGL_mul_mul_inv_apply_self]; exact hu_int 1 1
  · simpa [map_mul, map_inv, mul_right_comm, mul_inv_cancel] using hdet

/-- Exact lattice characterization for any `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` with fractional ideal
`𝔞 = diamondOrbitIdeal P 𝔫 c₀ γ`: `v ∈ polarizationLattice (P.t c₀)` iff `v ᵥ* γ⁻¹` has first
coordinate in `𝔞` and second coordinate in `𝔞 * (P.t c₀)⁻¹ 𝔡⁻¹`. -/
theorem mem_polarizationLattice_iff_vecMul_inv_of_diamondOrbit
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) (v : Fin 2 → F) :
    v ∈ polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
      (v ᵥ* ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F)) 0 ∈
        ((diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) ∧
      (v ᵥ* ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F)) 1 ∈
        ((diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) *
          ((P.t c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
  let 𝔞 := diamondOrbitIdeal P 𝔫 c₀ γ
  obtain ⟨u, hu, heq⟩ := Classical.choose_spec γ.2.2
  change componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞) =
    diagEmb (γ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u at heq
  let t : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔞
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := componentRep P c₀ * u⁻¹ * (componentRep P c₀)⁻¹
  have hh_stab : h ∈ adelicPolarizationStabilizer (P.t c₀) :=
    conj_componentRep_mem_adelicPolarizationStabilizer P 𝔫 c₀ (inv_mem hu)
  have hdiag_eq : diagEmb (γ : GL (Fin 2) F)⁻¹ = scalarGL t * h := by
    have h1 := congrArg (fun z ↦ z * u⁻¹ * (componentRep P c₀)⁻¹) heq
    have hL : componentRep P c₀ * scalarGL t * u⁻¹ * (componentRep P c₀)⁻¹ = scalarGL t * h := by
      dsimp only [h, t]
      rw [scalarGL_comm (primeToIdele 𝔫 𝔞) (componentRep P c₀)]
      simp [mul_assoc]
    have hR : diagEmb (γ : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u * u⁻¹ * (componentRep P c₀)⁻¹ =
        diagEmb (γ : GL (Fin 2) F)⁻¹ := by simp [mul_assoc]
    exact (hR.symm.trans h1.symm).trans hL
  let vA : Fin 2 → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (v i)
  let w : Fin 2 → F := v ᵥ* ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F)
  let wA : Fin 2 → 𝔸ᶠ[𝓞 F, F] := fun i ↦ algebraMap F 𝔸ᶠ[𝓞 F, F] (w i)
  have hwA_eq : wA = vA ᵥ* (diagEmb (γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    have hent (i j : Fin 2) :
        (diagEmb (γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
          algebraMap F 𝔸ᶠ[𝓞 F, F] (((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) i j) := by
      rw [← Matrix.coe_units_inv]; rfl
    ext j
    simp only [wA, w, vA, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul, hent]
  have hvh_eq : vA ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = (↑t⁻¹ : 𝔸ᶠ[𝓞 F, F]) • wA := by
    have hsc : vA ᵥ* (scalarGL t : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = (t : 𝔸ᶠ[𝓞 F, F]) • vA := by
      ext j; fin_cases j <;> simp [scalarGL, Matrix.GeneralLinearGroup.scalar, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two, mul_comm]
    symm
    rw [hwA_eq, hdiag_eq, Units.val_mul, ← Matrix.vecMul_vecMul, hsc, Matrix.smul_vecMul,
      smul_smul, Units.inv_mul, one_smul]
  rw [← algebraMap_mem_finiteAdelicRowLattice_polarizationCoordinateIdeal_iff (P.t c₀) v,
    ← TauCeti.mem_finiteAdelicRowStabilizer_iff.mp hh_stab vA, hvh_eq,
    TauCeti.mem_finiteAdelicRowLattice]
  have ht_id : toFractionalIdeal t = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
    toFractionalIdeal_primeToIdele 𝔫 𝔞
  refine and_congr ?_ ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← mem_finiteAdelicIdeal_iff t ht_id,
      algebraMap_mem_finiteAdelicIdeal_iff]
  · have htp : toFractionalIdeal (t * P.ϖ c₀) =
        (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) * polarizationCoordinateIdeal (P.t c₀) := by
      rw [map_mul, ht_id, P.toFractionalIdeal_ϖ c₀]
    rw [Pi.smul_apply, smul_eq_mul, mem_finiteAdelicIdeal_iff (P.ϖ c₀) (P.toFractionalIdeal_ϖ c₀),
      ← mul_assoc]
    have hinv : (↑(P.ϖ c₀)⁻¹ : 𝔸ᶠ[𝓞 F, F]) * (↑t⁻¹ : 𝔸ᶠ[𝓞 F, F]) =
        (↑(t * P.ϖ c₀)⁻¹ : 𝔸ᶠ[𝓞 F, F]) := by rw [mul_inv_rev, Units.val_mul]
    rw [hinv, ← mem_finiteAdelicIdeal_iff (t * P.ϖ c₀) htp,
      algebraMap_mem_finiteAdelicIdeal_iff]
    simp [coe_polarizationCoordinateIdeal, w, 𝔞]

/-- Integral-ideal form: when `diamondOrbitIdeal P 𝔫 c₀ γ = 𝔞` for an integral ideal `𝔞`,
`v ∈ polarizationLattice (P.t c₀) ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • polarizationLattice (P.t c₀)`. -/
theorem mem_polarizationLattice_iff_vecMul_inv_mem_ideal_smul
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) {𝔞 : Ideal (𝓞 F)}
    (h𝔞 : ((diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F) = (𝔞 : FractionalIdeal (𝓞 F)⁰ F))
    (v : Fin 2 → F) :
    v ∈ polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
      v ᵥ* ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
        𝔞 • polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [mem_polarizationLattice_iff_vecMul_inv_of_diamondOrbit, h𝔞,
    mem_ideal_smul_polarizationLattice_iff]

/-- Submodule-equality form: `v ↦ v ᵥ* γ⁻¹` maps `polarizationLattice (P.t c₀)` onto
`𝔞 • polarizationLattice (P.t c₀)` whenever `diamondOrbitIdeal P 𝔫 c₀ γ = 𝔞`. -/
theorem map_vecMul_inv_polarizationLattice_eq_ideal_smul
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) {𝔞 : Ideal (𝓞 F)}
    (h𝔞 : ((diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F) = (𝔞 : FractionalIdeal (𝓞 F)⁰ F)) :
    Submodule.map
        (vecMulRightLinear ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F))
        (polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F)) =
      𝔞 • polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  ext w
  simp only [Submodule.mem_map, vecMulRightLinear_apply]
  refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (mem_polarizationLattice_iff_vecMul_inv_mem_ideal_smul P 𝔫 c₀ γ h𝔞 v).mp hv,
    fun hw ↦ ⟨w ᵥ* ((γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F), ?_, by rw [Matrix.vecMul_vecMul]; simp⟩⟩
  rw [mem_polarizationLattice_iff_vecMul_inv_mem_ideal_smul P 𝔫 c₀ γ h𝔞, Matrix.vecMul_vecMul]
  simpa using hw

/-- Lifting an integral ideal `𝔞` prime to `𝔫` whose ray class lies in `diamondStab 𝔫` directly
to an element `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` with `diamondOrbitIdeal P 𝔫 c₀ γ = 𝔞` and exact
lattice relation `v ∈ L ↔ v ᵥ* γ⁻¹ ∈ 𝔞.1 • L`. -/
theorem exists_diamondOrbitSubgroup_of_integralIdeal
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (𝔞 : integralIdealsPrimeTo (narrowRayModulus 𝔫))
    (hstab : idealClass (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫) :
    ∃ γ : diamondOrbitSubgroup P 𝔫 c₀,
      diamondOrbitIdeal P 𝔫 c₀ γ = integralIdealsAwayHom F (narrowRayModulus 𝔫).support 𝔞 ∧
      ∀ v : Fin 2 → F,
        v ∈ polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
          v ᵥ* ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
            (𝔞 : Ideal (𝓞 F)) • polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  let 𝔞_frac : idealsPrimeTo (narrowRayModulus 𝔫) :=
    integralIdealsAwayHom F (narrowRayModulus 𝔫).support 𝔞
  obtain ⟨γ₀, hγ₀, u, hu, heq⟩ := exists_decomp_componentRep_mul_scalarGL P 𝔫 c₀ 𝔞_frac
  have hsq : sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞_frac) = 1 := by
    rw [← idealClass_apply]; exact hstab
  rw [hsq, one_mul] at heq
  let γ : diamondOrbitSubgroup P 𝔫 c₀ := ⟨γ₀⁻¹, inv_mem hγ₀, 𝔞_frac, u, hu, by simpa using heq⟩
  have hγ_id : diamondOrbitIdeal P 𝔫 c₀ γ = 𝔞_frac :=
    diamondOrbitIdeal_eq γ hu (by simpa [γ] using heq)
  have h𝔞_coe : ((diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F) = ((𝔞 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hγ_id, coe_integralIdealsAwayHom]
  exact ⟨γ, hγ_id, mem_polarizationLattice_iff_vecMul_inv_mem_ideal_smul P 𝔫 c₀ γ h𝔞_coe⟩

section ScalarRescaling

variable [NumberField.IsTotallyReal F]

/-- Every scalar matrix `c · I₂` (`c ∈ Fˣ`) lies in `GL₂⁺(F)` for a totally real field `F`. -/
theorem scalarGLF_mem_GL2Plus (c : Fˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]
  intro w _
  have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).det : F) = (c : F) ^ 2 := by
    simp [Matrix.GeneralLinearGroup.det_scalar]
  rw [hdet, map_pow]
  exact sq_pos_of_ne_zero ((map_ne_zero (realEmb w)).mpr c.ne_zero)

/-- Left-multiplying `γ ∈ GL₂(F)` by a scalar matrix `c · I₂` does not change its Möbius action
on `ℍ^F`. -/
theorem scalarGLF_mul_smul (c : Fˣ) (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) c * γ) • τ = γ • τ := by
  funext w
  rw [smul_apply, smul_apply, map_mul, mul_smul]
  apply UpperHalfPlane.ext
  have hc0 : realEmb w (c : F) ≠ 0 := (map_ne_zero (realEmb w)).mpr c.ne_zero
  have hdet : 0 < ((toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).det : ℝ) :=
    toGLReal_det_pos (scalarGLF_mem_GL2Plus c) w
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
  let z : UpperHalfPlane := toGLReal w γ • τ w
  have hnum : UpperHalfPlane.num (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) z =
      (realEmb w (c : F) : ℂ) * (z : ℂ) := by
    simp [UpperHalfPlane.num, toGLReal, Matrix.GeneralLinearGroup.scalar]
  have hden : UpperHalfPlane.denom (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) z =
      (realEmb w (c : F) : ℂ) := by
    simp [UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.scalar]
  change UpperHalfPlane.num (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) z /
      UpperHalfPlane.denom (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) z = (z : ℂ)
  rw [hnum, hden, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc0)]

/-- Any `γ ∈ diamondOrbitSubgroup P 𝔫 c₀` can be rescaled by a positive natural scalar (leaving
the action on `ℍ^F` unchanged) to obtain `γ' ∈ GL₂⁺(F)` and a nonzero integral ideal `𝔞'` with
`v ∈ polarizationLattice (P.t c₀) ↔ v ᵥ* γ'⁻¹ ∈ 𝔞' • polarizationLattice (P.t c₀)`. -/
theorem exists_rescaled_diamondOrbit_integral
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (γ : diamondOrbitSubgroup P 𝔫 c₀) :
    ∃ (m : ℕ) (γ' : GL (Fin 2) F) (𝔞' : Ideal (𝓞 F)),
      m ≠ 0 ∧ γ' ∈ GL2Plus F ∧ 𝔞' ≠ ⊥ ∧
      (𝔞' : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (m : F) *
          ((diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
            FractionalIdeal (𝓞 F)⁰ F) ∧
      (∀ τ : HilbertHalfSpace F, γ' • τ = (γ : GL (Fin 2) F) • τ) ∧
      (∀ v : Fin 2 → F,
        v ∈ polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
          v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
            𝔞' • polarizationLattice (P.t c₀ : FractionalIdeal (𝓞 F)⁰ F)) := by
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    ((diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  obtain ⟨c, hc_nzd, hcj⟩ := J.isFractional
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc_nzd
  let Ic : Ideal (𝓞 F) := Ideal.span {c}
  let m : ℕ := Ideal.absNorm Ic
  have hm0 : m ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (by simp [Ic, hc0])
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem Ic)
  have hmJ_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (m : F) * J ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    intro y hy z hz
    obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
    obtain ⟨b, hb⟩ := hcj z hz
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨s * r * b, ?_⟩
    have hm_eq : (m : F) = (c : F) * (r : F) := by exact_mod_cast hr
    simp only [Algebra.smul_def, map_mul]
    rw [hm_eq, hb, Algebra.smul_def]; ring
  obtain ⟨𝔞', h𝔞'_eq⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hmJ_le
  have hmF0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have h𝔞'0 : 𝔞' ≠ ⊥ := fun hbot ↦
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hmF0)
      (Units.ne_zero (diamondOrbitIdeal P 𝔫 c₀ γ : (FractionalIdeal (𝓞 F)⁰ F)ˣ))
      (by rw [← h𝔞'_eq, hbot, FractionalIdeal.coeIdeal_bot])
  let mu : Fˣ := Units.mk0 (m : F) hmF0
  let γ' : GL (Fin 2) F := (Matrix.GeneralLinearGroup.scalar (Fin 2) mu)⁻¹ * (γ : GL (Fin 2) F)
  have hγ'_inv : (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) =
      ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) mu : Matrix (Fin 2) (Fin 2) F) := by
    have h1 : γ'⁻¹ = (γ : GL (Fin 2) F)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) mu := by
      simp [γ']
    rw [← Matrix.coe_units_inv, ← Matrix.coe_units_inv, h1, Units.val_mul]
  have hvec (v : Fin 2 → F) :
      v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        (m : F) • (v ᵥ* ((γ : GL (Fin 2) F)⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) mu : Matrix (Fin 2) (Fin 2) F) =
        (m : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      change Matrix.scalar (Fin 2) (m : F) = _
      rw [Matrix.scalar_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hγ'_inv, hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.vecMul_smul]
  refine ⟨m, γ', 𝔞', hm0, mul_mem (inv_mem (scalarGLF_mem_GL2Plus mu)) γ.2.1, h𝔞'0, h𝔞'_eq,
    fun τ ↦ by rw [show γ' = Matrix.GeneralLinearGroup.scalar (Fin 2) mu⁻¹ * (γ : GL (Fin 2) F) by
      simp [γ', map_inv]]; exact scalarGLF_mul_smul mu⁻¹ (γ : GL (Fin 2) F) τ, fun v ↦ ?_⟩
  rw [mem_polarizationLattice_iff_vecMul_inv_of_diamondOrbit P 𝔫 c₀ γ,
    mem_ideal_smul_polarizationLattice_iff, hvec, h𝔞'_eq]
  have hmul_iff (I : FractionalIdeal (𝓞 F)⁰ F) (x : F) :
      x ∈ I ↔ (m : F) * x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (m : F) * I := by
    rw [FractionalIdeal.mem_singleton_mul]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by rwa [mul_left_cancel₀ hmF0 hyx]⟩
  exact and_congr (hmul_iff J _) (by
    rw [mul_assoc]
    exact hmul_iff (J * ((P.t c₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))) _)

end ScalarRescaling

end OrbitLattice

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
