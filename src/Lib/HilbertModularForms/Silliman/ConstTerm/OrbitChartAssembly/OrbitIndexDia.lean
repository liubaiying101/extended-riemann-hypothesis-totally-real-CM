module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.TateConstTermNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TrueLevelCover
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspMapO
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-!
# Orbit Index, Component Quotient `OrbitQ`, `cuspDiaRayAct`, and `cuspStepG`

Group-theoretic and narrow-class-group constructions for `TrueOrbitCuspChartInput`:
1. `cuspDiaAct_eq_of_rayClassMk_eq`, `cuspDiaRayAct`: well-defined `NarrowRayClassGroup 𝔫` action
   on `CuspPUnramFin p 𝔫` with `cuspDiaSetoid_iff_exists_rayClass` and
   `rayClass_mem_diamondStab_of_cuspDiaAct_eq`.
2. `orbIdx`, `compQ`, `hlabel_class`: decomposes `(pkg.rep q).cl` into
   `orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) (compQ pkg q) = (pkg.rep q).cl`.
3. `cuspStepRay`, `cuspStepG`: explicit `TrueCoverGroup U.G 𝔫` elements mapping `Quotient.out ⟦c⟧`
   to `c` with `(levelCoverTrue U 𝔫).eDia (QuotientGroup.mk (cuspStepG U 𝔫 c)) = (cuspStepRay c)⁻¹`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section CuspRayAction

variable {F : Type} [Field F] [NumberField F]

private lemma scalarGL_comm_gl (z : 𝔸ᶠ[𝓞 F, F]ˣ) (a : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    a * scalarGL z = scalarGL z * a := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- `cuspDiaAct p 𝔞 c` depends only on `rayClassMk (narrowRayModulus 𝔫) 𝔞`. -/
theorem cuspDiaAct_eq_of_rayClassMk_eq {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)}
    (heq : rayClassMk (narrowRayModulus 𝔫) 𝔞₁ = rayClassMk (narrowRayModulus 𝔫) 𝔞₂)
    (c : CuspPUnramFin p 𝔫) :
    cuspDiaAct p 𝔞₁ c = cuspDiaAct p 𝔞₂ c := by
  obtain ⟨γ, hγ, hγ_id⟩ := mem_ray_iff.mp
    ((rayClassMk_eq_one_iff (I := 𝔞₁ * 𝔞₂⁻¹)).mp (by rw [map_mul, map_inv, heq, mul_inv_cancel]))
  let x : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔞₁
  let y : 𝔸ᶠ[𝓞 F, F]ˣ := primeToIdele 𝔫 𝔞₂
  let γ_𝔸 : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F γ
  let u : 𝔸ᶠ[𝓞 F, F]ˣ := (y * γ_𝔸)⁻¹ * x
  have hx_one : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
    fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞₁ hv
  have hy_one : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (y : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
    fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞₂ hv
  have hxy : toFractionalIdeal x = toPrincipalIdeal (𝓞 F) F γ * toFractionalIdeal y := by
    rw [toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, hγ_id]
    simp
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul,
      toFractionalIdeal_unitEmbedding, hxy]
    simp [mul_comm, mul_left_comm]
  have hu_int := (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈
      completedIdeal F 𝔫.1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
    rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v
    rw [FiniteAdeleRing.mul_apply, HeightOneSpectrum.mem_adicCompletionIntegers, map_mul]
    by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hγ_inv := mem_congruenceSubgroup.mp
        ((congruenceSubgroup (narrowRayModulus 𝔫)).inv_mem (mem_congruenceSubgroup.mpr hγ))
      have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by
        simp only [u, γ_𝔸, mul_inv_rev, Units.val_mul, FiniteAdeleRing.mul_apply,
          coe_units_inv_apply, hx_one v hv, hy_one v hv, inv_one, mul_one]
        rw [← coe_units_inv_apply, ← map_inv, unitEmbedding_apply]; rfl
      have hval := hγ_inv.valuation_sub_one_le (by simpa using hv)
      simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval
      have hsub : Valued.v (((⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1 : integralAdeles (𝓞 F) F) :
            𝔸ᶠ[𝓞 F, F]) v) ≤
          WithZero.exp (-(FractionalIdeal.count F v 𝔫.1 : ℤ)) := by
        change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
        rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]
        change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _
        rwa [v.valuedAdicCompletion_eq_valuation',
          FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2)]
      have hord := count_coe_toFractionalIdeal t v
      rw [ht, FractionalIdeal.coe_mk0, adicOrd_def] at hord
      have hne : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v) ≠ 0 :=
        (Valued.v).zero_iff.not.mpr (coe_units_apply_ne_zero t v)
      rw [valued_coe_units_inv_apply, ← WithZero.exp_log hne,
        ← neg_neg (Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) v)).log, ← hord, WithZero.exp_neg, inv_inv]
      exact (mul_le_mul_of_nonneg_left hsub zero_le).trans
        (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
    · have hord : adicOrd t v = 0 := by
        rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
        exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one, one_mul]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
        (mem_integralAdeles.mp (Subtype.prop _) v)
  let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ
  have hγ_borel : γ_mat ∈ BorelPlus F :=
    ⟨by rw [mem_GL2Plus_iff]; simp [γ_mat, sq], by simp [γ_mat]⟩
  have hdiag : diagEmb γ_mat = scalarGL γ_𝔸 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, γ_𝔸, unitEmbedding_apply]
  apply Subtype.ext
  change mkAdelicCusp 𝔫 (c.1.out * scalarGL x) = mkAdelicCusp 𝔫 (c.1.out * scalarGL y)
  refine Quotient.sound ⟨γ_mat⁻¹, inv_mem hγ_borel, (scalarGL u)⁻¹,
    inv_mem (scalarGL_mem_K1_of_sub_one_mem 𝔫 hu hu_mem), ?_⟩
  have hx_eq : x = y * γ_𝔸 * u := by simp [u, mul_assoc]
  calc c.1.out * scalarGL y
      = (scalarGL γ_𝔸)⁻¹ * (c.1.out * scalarGL y * scalarGL γ_𝔸) := by
          rw [scalarGL_comm_gl γ_𝔸 (c.1.out * scalarGL y), ← mul_assoc, inv_mul_cancel, one_mul]
    _ = diagEmb γ_mat⁻¹ * (c.1.out * scalarGL x) * (scalarGL u)⁻¹ := by
          rw [map_inv, hdiag, hx_eq, map_mul, map_mul]
          simp [mul_assoc]

/-- Well-defined `NarrowRayClassGroup 𝔫` action on `CuspPUnramFin p 𝔫` induced by `cuspDiaAct`. -/
def cuspDiaRayAct (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (d : NarrowRayClassGroup 𝔫)
    (c : CuspPUnramFin p 𝔫) : CuspPUnramFin p 𝔫 :=
  cuspDiaAct p (rayClassMk_surjective (narrowRayModulus 𝔫) d).choose c

theorem cuspDiaRayAct_rayClassMk (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRayAct p (rayClassMk (narrowRayModulus 𝔫) 𝔞) c = cuspDiaAct p 𝔞 c :=
  cuspDiaAct_eq_of_rayClassMk_eq
    (rayClassMk_surjective (narrowRayModulus 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞)).choose_spec c

theorem cuspDiaAct_one (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (c : CuspPUnramFin p 𝔫) :
    cuspDiaAct p 1 c = c := by
  have hu : scalarGL (primeToIdele 𝔫 (1 : idealsPrimeTo (narrowRayModulus 𝔫))) ∈ K1 𝔫 :=
    scalarGL_mem_K1_of_idele_one 𝔫 (by rw [toFractionalIdeal_primeToIdele]; rfl)
      (fun v hv ↦ primeToIdele_apply_eq_one 𝔫 1 hv)
  apply Subtype.ext
  have h1 : mkAdelicCusp 𝔫 (c.1.out * scalarGL (primeToIdele 𝔫 1)) = mkAdelicCusp 𝔫 c.1.out :=
    (Quotient.sound (s := adelicCuspSetoid F 𝔫)
      ⟨1, one_mem _, scalarGL (primeToIdele 𝔫 1), hu, by simp⟩).symm
  exact h1.trans (mkAdelicCusp_out_eq c)

theorem cuspDiaRayAct_one (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (c : CuspPUnramFin p 𝔫) :
    cuspDiaRayAct p 1 c = c := by
  rw [← map_one (rayClassMk (narrowRayModulus 𝔫)), cuspDiaRayAct_rayClassMk, cuspDiaAct_one]

theorem cuspDiaAct_mul (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    cuspDiaAct p (𝔞₁ * 𝔞₂) c = cuspDiaAct p 𝔞₁ (cuspDiaAct p 𝔞₂ c) := by
  let g := c.1.out
  let g₂ := g * scalarGL (primeToIdele 𝔫 𝔞₂)
  have hg₂_eq : mkAdelicCusp 𝔫 g₂ = (cuspDiaAct p 𝔞₂ c).1 := rfl
  obtain ⟨b, hb, u, hu, hgu⟩ := Quotient.exact (hg₂_eq.trans (Quotient.out_eq (cuspDiaAct p 𝔞₂ c).1).symm)
  let err : 𝔸ᶠ[𝓞 F, F]ˣ := (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))⁻¹ * (primeToIdele 𝔫 𝔞₂ * primeToIdele 𝔫 𝔞₁)
  have herr_K1 : scalarGL err ∈ K1 𝔫 := by
    refine scalarGL_mem_K1_of_idele_one 𝔫 ?_ fun v hv ↦ ?_
    · rw [map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele,
        toFractionalIdeal_primeToIdele, Subgroup.coe_mul, mul_inv_rev, mul_assoc,
        mul_left_comm (𝔞₁.1)⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel]
    · rw [Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, Units.val_mul,
        FiniteAdeleRing.mul_apply, primeToIdele_apply_eq_one 𝔫 (𝔞₁ * 𝔞₂) hv,
        primeToIdele_apply_eq_one 𝔫 𝔞₂ hv, primeToIdele_apply_eq_one 𝔫 𝔞₁ hv]
      simp
  have hprod : primeToIdele 𝔫 (𝔞₁ * 𝔞₂) * err = primeToIdele 𝔫 𝔞₂ * primeToIdele 𝔫 𝔞₁ := by
    simp [err]
  apply Subtype.ext
  change mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))) =
    mkAdelicCusp 𝔫 ((cuspDiaAct p 𝔞₂ c).1.out * scalarGL (primeToIdele 𝔫 𝔞₁))
  refine Quotient.sound ⟨b, hb, scalarGL err * u, mul_mem herr_K1 hu, ?_⟩
  rw [hgu]
  calc diagEmb b * g₂ * u * scalarGL (primeToIdele 𝔫 𝔞₁)
      = diagEmb b * g₂ * (u * scalarGL (primeToIdele 𝔫 𝔞₁)) := by simp [mul_assoc]
    _ = diagEmb b * g₂ * (scalarGL (primeToIdele 𝔫 𝔞₁) * u) := by
          rw [scalarGL_comm_gl (primeToIdele 𝔫 𝔞₁) u]
    _ = diagEmb b * (g * (scalarGL (primeToIdele 𝔫 𝔞₂) * scalarGL (primeToIdele 𝔫 𝔞₁))) * u := by
          simp [g₂, mul_assoc]
    _ = diagEmb b * (g * (scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂)) * scalarGL err)) * u := by
          rw [← map_mul, ← hprod, map_mul]
    _ = diagEmb b * (g * scalarGL (primeToIdele 𝔫 (𝔞₁ * 𝔞₂))) * (scalarGL err * u) := by
          simp [mul_assoc]

theorem cuspDiaRayAct_mul (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d₁ d₂ : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRayAct p (d₁ * d₂) c = cuspDiaRayAct p d₁ (cuspDiaRayAct p d₂ c) := by
  obtain ⟨𝔞₁, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d₁
  obtain ⟨𝔞₂, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d₂
  rw [← map_mul, cuspDiaRayAct_rayClassMk, cuspDiaRayAct_rayClassMk, cuspDiaRayAct_rayClassMk,
    cuspDiaAct_mul]

@[simp]
theorem cuspDiaRayAct_inv_cancel (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRayAct p d⁻¹ (cuspDiaRayAct p d c) = c := by
  rw [← cuspDiaRayAct_mul, inv_mul_cancel, cuspDiaRayAct_one]

@[simp]
theorem cuspDiaRayAct_cancel_inv (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRayAct p d (cuspDiaRayAct p d⁻¹ c) = c := by
  rw [← cuspDiaRayAct_mul, mul_inv_cancel, cuspDiaRayAct_one]

theorem cuspDiaRayAct_inv_eq_self_iff (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (d : NarrowRayClassGroup 𝔫) (c : CuspPUnramFin p 𝔫) :
    cuspDiaRayAct p d⁻¹ c = c ↔ cuspDiaRayAct p d c = c := by
  constructor
  · intro h; conv_lhs => rw [← h]; exact cuspDiaRayAct_cancel_inv p d c
  · intro h; conv_lhs => rw [← h]; exact cuspDiaRayAct_inv_cancel p d c

theorem cuspDiaSetoid_iff_exists_rayClass (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (c₁ c₂ : CuspPUnramFin p 𝔫) :
    (cuspDiaSetoid p 𝔫).r c₁ c₂ ↔ ∃ d : NarrowRayClassGroup 𝔫, cuspDiaRayAct p d c₁ = c₂ := by
  constructor
  · intro hrel
    change Relation.EqvGen (cuspDiaStep p 𝔫) c₁ c₂ at hrel
    induction hrel with
    | rel x y hxy =>
      rcases hxy with ⟨𝔞, g, hx, hy⟩
      refine ⟨rayClassMk (narrowRayModulus 𝔫) 𝔞, ?_⟩
      rw [cuspDiaRayAct_rayClassMk]
      apply Subtype.ext
      have hx' : mkAdelicCusp 𝔫 g = mkAdelicCusp 𝔫 x.1.out :=
        hx.symm.trans (Quotient.out_eq x.1).symm
      obtain ⟨b, hb, u, hu, hgu⟩ := Quotient.exact hx'
      change mkAdelicCusp 𝔫 (x.1.out * scalarGL (primeToIdele 𝔫 𝔞)) = y.1
      rw [hy]
      refine (Quotient.sound (show (adelicCuspSetoid F 𝔫).r
          (g * scalarGL (primeToIdele 𝔫 𝔞)) (x.1.out * scalarGL (primeToIdele 𝔫 𝔞)) from
        ⟨b, hb, u, hu, ?_⟩)).symm
      calc x.1.out * scalarGL (primeToIdele 𝔫 𝔞)
          = (diagEmb b * g * u) * scalarGL (primeToIdele 𝔫 𝔞) := by rw [hgu]
        _ = diagEmb b * (g * scalarGL (primeToIdele 𝔫 𝔞)) * u := by
              rw [mul_assoc, mul_assoc, scalarGL_comm_gl (primeToIdele 𝔫 𝔞) u]; simp [mul_assoc]
    | refl x => exact ⟨1, cuspDiaRayAct_one p x⟩
    | symm x y _ ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨d⁻¹, by rw [← hd, cuspDiaRayAct_inv_cancel]⟩
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁⟩ := ih₁
      obtain ⟨d₂, hd₂⟩ := ih₂
      exact ⟨d₂ * d₁, by rw [cuspDiaRayAct_mul, hd₁, hd₂]⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d
    rw [cuspDiaRayAct_rayClassMk]
    exact Quotient.exact (cuspDiaAct_mk p 𝔞 c₁).symm

/-- Any diamond class stabilizing a cusp `c` automatically lies in `diamondStab 𝔫`. -/
theorem rayClass_mem_diamondStab_of_cuspDiaAct_eq {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)} {c : CuspPUnramFin p 𝔫}
    (hc : cuspDiaAct p 𝔞 c = c) :
    rayClassMk (narrowRayModulus 𝔫) 𝔞 ∈ diamondStab 𝔫 := by
  have heq : mkAdelicCusp 𝔫 c.1.out = mkAdelicCusp 𝔫 (c.1.out * scalarGL (primeToIdele 𝔫 𝔞)) :=
    (mkAdelicCusp_out_eq c).trans (congrArg Subtype.val hc.symm)
  obtain ⟨b, hb, u, hu, hgu⟩ := Quotient.exact heq
  have hdet : (c.1.out * scalarGL (primeToIdele 𝔫 𝔞)).det =
      (diagEmb b * c.1.out * u).det := congrArg Matrix.GeneralLinearGroup.det hgu
  have hdet_lhs : (c.1.out * scalarGL (primeToIdele 𝔫 𝔞)).det =
      c.1.out.det * (primeToIdele 𝔫 𝔞) ^ 2 := by
    simp only [map_mul, scalarGL, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  have hdet_rhs : (diagEmb b * c.1.out * u).det =
      unitEmbedding (𝓞 F) F b.det * c.1.out.det * u.det := by
    simp [map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, unitEmbedding]
  have hdet_eq : (primeToIdele 𝔫 𝔞) ^ 2 = unitEmbedding (𝓞 F) F b.det * u.det := by
    have h0 : c.1.out.det * (primeToIdele 𝔫 𝔞) ^ 2 =
        c.1.out.det * (unitEmbedding (𝓞 F) F b.det * u.det) := by
      rw [← hdet_lhs, hdet, hdet_rhs, mul_assoc, mul_left_comm (unitEmbedding (𝓞 F) F b.det),
        ← mul_assoc]
    exact mul_left_cancel h0
  have hid : (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ 2 = toPrincipalIdeal (𝓞 F) F b.det := by
    have hu1 : toFractionalIdeal u.det = 1 :=
      (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge (det_K1 𝔫 ▸ Subgroup.mem_map_of_mem _ hu)
    have hfid := congrArg toFractionalIdeal hdet_eq
    rwa [map_pow, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_unitEmbedding,
      hu1, mul_one] at hfid
  have hmk := congrArg NarrowClassGroup.mk hid
  rw [map_pow, NarrowClassGroup.mk_eq_one_iff.mpr
    (mem_narrowPrincipalSubgroup.mpr ⟨b.det, mem_GL2Plus_iff.mp hb.1, rfl⟩)] at hmk
  change sqClass 𝔫 (rayClassMk (narrowRayModulus 𝔫) 𝔞) = 1
  rw [sqClass, MonoidHom.coe_mk, OneHom.coe_mk, narrowRayToNarrowClass_rayClassMk,
    inv_pow, hmk, inv_one]

theorem rayClass_mem_diamondStab_of_cuspDiaRayAct_eq {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {d : NarrowRayClassGroup 𝔫} {c : CuspPUnramFin p 𝔫}
    (hc : cuspDiaRayAct p d c = c) :
    d ∈ diamondStab 𝔫 := by
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d
  rw [cuspDiaRayAct_rayClassMk] at hc
  exact rayClass_mem_diamondStab_of_cuspDiaAct_eq hc

end CuspRayAction

section OrbitIndexAndCuspStepG

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
/-- `OrbitIndex 𝔫` attached to a `G_dia`-orbit `q : Quotient (cuspDiaSetoid p 𝔫)` via `(pkg.rep q).cl`. -/
def orbIdx {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) : OrbitIndex 𝔫 :=
  QuotientGroup.mk (s := (sqClass 𝔫).range) (pkg.rep q).cl

lemma exists_compQ_ray {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    ∃ d : NarrowRayClassGroup 𝔫,
      sqClass 𝔫 d = (pkg.rep q).cl * (orbitBaseClass 𝔫 (orbIdx pkg q))⁻¹ := by
  have hmk : (QuotientGroup.mk (s := (sqClass 𝔫).range) (orbitBaseClass 𝔫 (orbIdx pkg q)) :
        OrbitIndex 𝔫) = QuotientGroup.mk (pkg.rep q).cl :=
    Quotient.out_eq (orbIdx pkg q)
  obtain ⟨d, hd⟩ := QuotientGroup.eq.mp hmk
  refine ⟨d, ?_⟩
  rw [hd, mul_comm]

/-- `OrbitQ 𝔫` coset attached to `q : Quotient (cuspDiaSetoid p 𝔫)` so that `hlabel_class` holds
unconditionally. -/
def compQ {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) : OrbitQ 𝔫 :=
  QuotientGroup.mk (s := diamondStab 𝔫) (exists_compQ_ray pkg q).choose

/-- Unconditional narrow-class label identity `hlabel_class` for `orbIdx pkg` and `compQ pkg`. -/
theorem hlabel_class_of_pkg {𝔫 : (Ideal (𝓞 F))⁰} (pkg : PrimeToPCuspPackage F p 𝔫)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx pkg q)) (compQ pkg q) = (pkg.rep q).cl := by
  dsimp only [compQ]
  rw [orbitClass_mk, (exists_compQ_ray pkg q).choose_spec, inv_mul_cancel_right]

omit [NumberField.IsTotallyReal F] in
/-- Chosen `NarrowRayClassGroup 𝔫` step mapping `Quotient.out ⟦c⟧` to `c` (equal to `1` on
`Quotient.out q`). -/
def cuspStepRay (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (c : CuspPUnramFin p 𝔫) : NarrowRayClassGroup 𝔫 :=
  if c = Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫)) then 1
  else ((cuspDiaSetoid_iff_exists_rayClass p (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))) c).mp
    (Quotient.exact (Quotient.out_eq (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))))).choose

omit [NumberField.IsTotallyReal F] in
theorem cuspStepRay_spec (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (c : CuspPUnramFin p 𝔫) :
    cuspDiaRayAct p (cuspStepRay p c) (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))) = c := by
  dsimp only [cuspStepRay]
  split_ifs with h
  · rw [cuspDiaRayAct_one]; exact h.symm
  · exact ((cuspDiaSetoid_iff_exists_rayClass p (Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))) c).mp
      (Quotient.exact (Quotient.out_eq (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫))))).choose_spec

omit [NumberField.IsTotallyReal F] in
theorem cuspStepRay_out (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (q : Quotient (cuspDiaSetoid p 𝔫)) :
    cuspStepRay p (Quotient.out q) = 1 := by
  dsimp only [cuspStepRay]
  split_ifs with h
  · rfl
  · exact absurd (congrArg Quotient.out (Quotient.out_eq q)).symm h

lemma exists_eDia_eq (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) :
    ∃ g : (levelCoverTrue U 𝔫).G, (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) = d := by
  obtain ⟨q, hq⟩ := (levelCoverTrue U 𝔫).eDia.surjective d
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, hq⟩

/-- Explicit transport elements `cuspStepG : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).G`
satisfying `eDia (mk (cuspStepG c)) = (cuspStepRay p c)⁻¹` and `cuspStepG (Quotient.out q) = 1`. -/
def cuspStepG (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : CuspPUnramFin p 𝔫) : (levelCoverTrue U 𝔫).G :=
  if c = Quotient.out (⟦c⟧ : Quotient (cuspDiaSetoid p 𝔫)) then 1
  else (exists_eDia_eq U 𝔫 (cuspStepRay p c)⁻¹).choose

theorem eDia_cuspStepG (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : CuspPUnramFin p 𝔫) :
    (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk (cuspStepG U 𝔫 c)) = (cuspStepRay p c)⁻¹ := by
  dsimp only [cuspStepG]
  split_ifs with h
  · have h1 : cuspStepRay p c = 1 := by
      dsimp only [cuspStepRay]
      split_ifs
      rfl
    rw [h1, inv_one, QuotientGroup.mk_one, map_one]
  · exact (exists_eDia_eq U 𝔫 (cuspStepRay p c)⁻¹).choose_spec

theorem cuspStepG_out (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    cuspStepG U 𝔫 (Quotient.out q) = 1 := by
  dsimp only [cuspStepG]
  split_ifs with h
  · rfl
  · exact absurd (congrArg Quotient.out (Quotient.out_eq q)).symm h

end OrbitIndexAndCuspStepG

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
