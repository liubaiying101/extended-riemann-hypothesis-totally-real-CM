module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSepAux
public import Mathlib.Algebra.Ring.Action.Invariant
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Lemma

/-!
# `evalCusp`, `HOneKSubgroup`-Invariance, and `cuspEvalHom` Comparison (`g = 1`)

Constructs the `HOneKSubgroup`-action on `SMod`, `evalCusp : SMod →ₐ[CyclotomicField m ℚ] ℂ`,
normality of `ℚ(ζ_N)` over `ℚ`, and shows `cuspEvalHom ... A₁ = cuspEvalHom ... A₂` implies
`evalCusp A₁` and `evalCusp A₂` agree on `FixedPoints.subring SMod (HOneKSubgroup N m hmN)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped IntermediateField Matrix MatrixGroups

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section SModActionAndEval

variable {N m : ℕ} [NeZero N] [NeZero m]

theorem glAction_mem_sMod (hmN : m ∣ N) {γ : GL (Fin 2) (ZMod N)}
    (hcyc : ∀ r : CyclotomicField m ℚ,
      unop (modularFunctionFieldGLAction N γ) (cycToMod hmN r) = cycToMod hmN r)
    {x : modularFunctionField N} (hx : x ∈ SMod hmN) :
    unop (modularFunctionFieldGLAction N γ) x ∈ SMod hmN := by
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  let σ := (unop (modularFunctionFieldGLAction N γ)).toRingHom
  have hj_fix : σ (((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1) =
      ((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 := by
    have hj : σ (jMod N) = jMod N :=
      unop_modularFunctionFieldGLAction_modularFunctionFieldMapOfLevelOne γ _
    have hmul : jMod N * σ (((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1) = 1 := by
      rw [← hj, ← map_mul]
      simpa using congrArg σ (Units.mul_inv (jModUnit (N := N)))
    exact mul_left_cancel₀ (jMod_ne_zero N) (hmul.trans (Units.mul_inv (jModUnit (N := N))).symm)
  have hradj : ∀ y ∈ RAdj hmN, σ y = y := fun y hy ↦ by
    induction hy using Algebra.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact hj_fix
    | algebraMap r => exact hcyc r
    | add x z _ _ hx hz => rw [map_add, hx, hz]
    | mul x z _ _ hx hz => rw [map_mul, hx, hz]
  obtain ⟨P, hP_mon, hP_eval⟩ := hx
  refine ⟨P, hP_mon, ?_⟩
  have h1 := congrArg σ hP_eval
  rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum] at h1
  rw [Polynomial.eval₂_eq_sum_range]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
  rw [map_mul, map_pow, show (algebraMap (RAdj hmN) (modularFunctionField N)) (P.coeff i) =
      (P.coeff i : modularFunctionField N) from rfl, hradj (P.coeff i).1 (P.coeff i).2]
  rfl

theorem hOneK_mem_sMod (hmN : m ∣ N) (h : HOneKSubgroup N m hmN)
    {x : modularFunctionField N} (hx : x ∈ SMod hmN) :
    unop (modularFunctionFieldGLAction N h.1) x ∈ SMod hmN :=
  glAction_mem_sMod hmN (fun r ↦ (cycFieldToLOneK hmN r).2 h.1 h.2) hx

theorem slZMod_mem_sMod (hmN : m ∣ N) (g : SL(2, ZMod N))
    {x : modularFunctionField N} (hx : x ∈ SMod hmN) :
    unop (modularFunctionFieldActionZMod N g) x ∈ SMod hmN := by
  rw [← modularFunctionFieldGLAction_toGL]
  refine glAction_mem_sMod hmN (fun r ↦ ?_) hx
  rw [modularFunctionFieldGLAction_toGL]
  apply Subtype.ext
  rw [coe_unop_modularFunctionFieldActionZMod_apply,
    show (cycToMod hmN r).1 = (modularFunctionFieldConst N (cycFieldToCycN hmN r)).1 from rfl,
    coe_modularFunctionFieldConst_apply]
  change unop (modularFunctionActionZMod N g)
      (algebraMap ℂ (MeromorphicFunction _) (cyclotomicFieldToComplex m r)) = _
  rw [AlgEquiv.commutes]
  rfl

/-- `HOneKSubgroup N m hmN` acting on `SModRing hmN` (via `modularFunctionFieldGLAction N h.1⁻¹`). -/
@[instance_reducible]
def hOneKSMul (hmN : m ∣ N) :
    MulSemiringAction (HOneKSubgroup N m hmN) (SModRing hmN) where
  smul h x := ⟨unop (modularFunctionFieldGLAction N h.1⁻¹) x.1, hOneK_mem_sMod hmN h⁻¹ x.2⟩
  one_smul x := Subtype.ext <| by change unop (modularFunctionFieldGLAction N 1⁻¹) x.1 = x.1; simp
  mul_smul h₁ h₂ x := Subtype.ext <| by
    change unop (modularFunctionFieldGLAction N (h₁.1 * h₂.1)⁻¹) x.1 =
      unop (modularFunctionFieldGLAction N h₁.1⁻¹)
        (unop (modularFunctionFieldGLAction N h₂.1⁻¹) x.1)
    rw [mul_inv_rev, map_mul, unop_mul, RingAut.mul_apply]
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ _ _ := Subtype.ext (map_add _ _ _)
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ _ _ := Subtype.ext (map_mul _ _ _)

private lemma laurent_coeff_zero_mul (f g : LaurentSeries ℂ)
    (hf : ∀ t < 0, f.coeff t = 0) (hg : ∀ t < 0, g.coeff t = 0) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
  · rintro ⟨a, b⟩ hab hne
    have hsum := (Finset.mem_antidiagonal.mp hab).2.2
    by_cases ha : a < 0
    · rw [hf a ha, zero_mul]
    · have hb : b < 0 := by
        rcases eq_or_lt_of_le (not_lt.mp ha) with rfl | hpos
        · exact False.elim (hne (Prod.ext rfl (by omega)))
        · omega
      rw [hg b hb, mul_zero]
  · intro hmem
    by_contra
    rcases Classical.em (f.coeff 0 = 0) with hf0 | hf0
    · exact this (by simp [hf0])
    · rcases Classical.em (g.coeff 0 = 0) with hg0 | hg0
      · exact this (by simp [hg0])
      · exact hmem (Finset.mem_antidiagonal.mpr
          ⟨(HahnSeries.mem_support _ _).mpr hf0, (HahnSeries.mem_support _ _).mpr hg0, zero_add 0⟩)

/-- Cusp evaluation `SModRing hmN →+* ℂ` at `A • ∞`. -/
def evalCusp (hmN : m ∣ N) (A : SL(2, ℤ)) : SModRing hmN →+* ℂ :=
  let gA : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
  { toFun := fun F ↦ (laurentQExpansion (cuspDatumInftyGamma N)
      ((unop (modularFunctionFieldActionZMod N gA) F.1).1)).coeff 0
    map_one' := by
      simp only [OneMemClass.coe_one, map_one, HahnSeries.coeff_one, ↓reduceIte]
    map_mul' := fun F G ↦ by
      simp only [MulMemClass.coe_mul, map_mul]
      exact laurent_coeff_zero_mul _ _
        (fun t ht ↦ sMod_coeff_neg_eq_zero hmN (slZMod_mem_sMod hmN gA F.2) t ht)
        (fun t ht ↦ sMod_coeff_neg_eq_zero hmN (slZMod_mem_sMod hmN gA G.2) t ht)
    map_zero' := by simp only [ZeroMemClass.coe_zero, map_zero, HahnSeries.coeff_zero]
    map_add' := fun F G ↦ by simp only [AddMemClass.coe_add, map_add, HahnSeries.coeff_add] }

theorem evalCusp_cycToMod (hmN : m ∣ N) (A : SL(2, ℤ)) (r : CyclotomicField m ℚ) :
    evalCusp hmN A ⟨cycToMod hmN r, cycToMod_mem_sModRing hmN r⟩ = cyclotomicFieldToComplex m r := by
  let gA : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
  change (laurentQExpansion (cuspDatumInftyGamma N)
    ((unop (modularFunctionFieldActionZMod N gA) (cycToMod hmN r)).1)).coeff 0 =
    cyclotomicFieldToComplex m r
  have hact : (unop (modularFunctionFieldActionZMod N gA) (cycToMod hmN r)).1 =
      algebraMap ℂ (MeromorphicFunction _) (cyclotomicFieldToComplex m r) := by
    rw [coe_unop_modularFunctionFieldActionZMod_apply,
      show (cycToMod hmN r).1 = (modularFunctionFieldConst N (cycFieldToCycN hmN r)).1 from rfl,
      coe_modularFunctionFieldConst_apply]
    change unop (modularFunctionActionZMod N gA)
        (algebraMap ℂ (MeromorphicFunction _) (cyclotomicFieldToComplex m r)) = _
    exact AlgEquiv.commutes _ _
  rw [hact, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  simp

theorem evalCusp_mem_closure (hmN : m ∣ N) (A : SL(2, ℤ)) (F : SModRing hmN) :
    evalCusp hmN A F ∈ Subfield.closure {z : ℂ | z ^ N = 1} :=
  mem_modularFunctionField.mp (unop (modularFunctionFieldActionZMod N _) F.1).2 0

theorem isCyclotomicExtension_cycRoots (N : ℕ) [NeZero N] :
    IsCyclotomicExtension {N} ℚ (Subfield.closure {z : ℂ | z ^ N = 1}) := by
  let E := Subfield.closure {z : ℂ | z ^ N = 1}
  rw [isCyclotomicExtension_iff]
  refine ⟨fun {s} hs hne ↦ ?_, fun x ↦ ?_⟩
  · have hsn : s = N := Set.mem_singleton_iff.mp hs
    subst s
    let ζ : E := ⟨ZMod.stdAddChar (1 : ZMod N), Subfield.subset_closure
      ((ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one)⟩
    refine ⟨ζ, (IsPrimitiveRoot.coe_submonoidClass_iff (ζ := ζ)).mp
      (ZMod.isPrimitiveRoot_stdAddChar_one N)⟩
  · let S : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z : ℂ | z ^ N = 1}
    have hle : E ≤ S.toSubfield := Subfield.closure_le.mpr fun z hz ↦ IntermediateField.subset_adjoin ℚ _ hz
    have hleE : ∀ z ∈ Algebra.adjoin ℚ {z : ℂ | z ^ N = 1}, z ∈ E := fun z hz ↦
      Algebra.adjoin_induction (fun _ hw ↦ Subfield.subset_closure hw)
        (fun q ↦ SubfieldClass.ratCast_mem E q)
        (fun _ _ _ _ ha hb ↦ E.add_mem ha hb)
        (fun _ _ _ _ ha hb ↦ E.mul_mem ha hb) hz
    have hxS : (x : ℂ) ∈ S := hle x.2
    have hx_alg : (x : ℂ) ∈ Algebra.adjoin ℚ {z : ℂ | z ^ N = 1} := by
      rwa [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        fun z hz ↦ ⟨Polynomial.X ^ N - 1, Polynomial.X_pow_sub_C_ne_zero (NeZero.pos N) 1,
          by simp [sub_eq_zero.mpr hz]⟩]
    have key : ∀ z : ℂ, z ∈ Algebra.adjoin ℚ {w : ℂ | w ^ N = 1} → ∀ hz : z ∈ E,
        (⟨z, hz⟩ : E) ∈ Algebra.adjoin ℚ {ζ : E | ∃ n ∈ ({N} : Set ℕ), n ≠ 0 ∧ ζ ^ n = 1} := by
      intro z hz_alg
      induction hz_alg using Algebra.adjoin_induction with
      | mem y hy =>
        intro hyE
        exact Algebra.subset_adjoin ⟨N, Set.mem_singleton N, NeZero.ne N, Subtype.ext hy⟩
      | algebraMap q =>
        intro _
        change (⟨algebraMap ℚ ℂ q, SubfieldClass.ratCast_mem E q⟩ : E) ∈ _
        exact Subalgebra.algebraMap_mem _ q
      | add a b ha hb iha ihb =>
        intro _
        exact Subalgebra.add_mem _ (iha (hleE _ ha)) (ihb (hleE _ hb))
      | mul a b ha hb iha ihb =>
        intro _
        exact Subalgebra.mul_mem _ (iha (hleE _ ha)) (ihb (hleE _ hb))
    exact key x.1 hx_alg x.2

end SModActionAndEval

end Lib.HilbertModularForms.Silliman.DegreeOne
