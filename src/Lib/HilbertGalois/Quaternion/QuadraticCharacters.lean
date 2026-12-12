module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.ClassField.Local.InvariantMap
import Lib.HilbertGalois.Quaternion.Existence
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Quadratic Galois characters and local Hilbert symbols

Constructs `quadChar` on `Gal(New.Ω/K)` and relates local cyclic classes and local Artin symbols
to solvability of the conic `a x² + b y² = 1` over `K` and its completions.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

open Classical in
def quadChar {K : Type} [Field K] [NumberField K] [Algebra K New.Ω] (a : Kˣ) :
    New.QZChar Gal(New.Ω/K) :=
  let α := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose
  have hα : α ^ 2 = algebraMap K New.Ω a :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose_spec
  have hα_ne : α ≠ 0 := fun h0 ↦ (map_ne_zero (algebraMap K New.Ω)).mpr a.ne_zero (by rw [← hα, h0]; simp)
  have hmul : ∀ g h : Gal(New.Ω/K),
      (if (g * h) • α = α then (0 : New.QZ) else New.QZ.ofZMod 2 1) =
        (if g • α = α then 0 else New.QZ.ofZMod 2 1) +
        (if h • α = α then 0 else New.QZ.ofZMod 2 1) := by
    have hpm (k : Gal(New.Ω/K)) : k • α = α ∨ k • α = -α :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by
        change (k α) ^ 2 = α ^ 2; rw [← map_pow, hα, AlgEquiv.commutes])
    have hne : -α ≠ α := fun h ↦ hα_ne ((mul_eq_zero.mp (by linear_combination -h :
      (2 : New.Ω) * α = 0)).resolve_left two_ne_zero)
    intro g h
    rcases hpm g with hg | hg <;> rcases hpm h with hh | hh <;>
      simp [mul_smul, hg, hh, hne, ← map_add, show (1 + 1 : ZMod 2) = 0 by decide]
  let ψ : Gal(New.Ω/K) →* Multiplicative New.QZ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (if g • α = α then (0 : New.QZ) else New.QZ.ofZMod 2 1)
      map_one' := by simp
      map_mul' := fun g h ↦ by simpa [← ofAdd_add] using congrArg Multiplicative.ofAdd (hmul g h) }
  have hker : ψ.ker = MulAction.stabilizer Gal(New.Ω/K) α := by
    ext g
    have hne : New.QZ.ofZMod 2 (1 : ZMod 2) ≠ 0 := by
      rw [← map_zero (New.QZ.ofZMod 2)]; exact New.QZ.ofZMod_injective.ne (by decide)
    rw [MonoidHom.mem_ker, MulAction.mem_stabilizer_iff]
    change Multiplicative.ofAdd (if g • α = α then (0 : New.QZ) else New.QZ.ofZMod 2 1) = 1 ↔ _
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
    split_ifs with h
    · simp [h]
    · simp [hne]; exact h
  ⟨fun g ↦ (ψ g).toAdd,
    continuous_toAdd.comp (ψ.continuous_of_isOpen_ker
      (hker ▸ (inferInstance : New.IsProGalois Gal(New.Ω/K) K New.Ω).isOpen_stabilizer α)),
    hmul⟩

open Classical in
lemma quadChar_apply_eq {K : Type} [Field K] [NumberField K] [Algebra K New.Ω]
    (a : Kˣ) {β : New.Ω} (hβ : β ^ 2 = algebraMap K New.Ω a) (g : Gal(New.Ω/K)) :
    (quadChar a).val g = if g • β = β then (0 : New.QZ) else New.QZ.ofZMod 2 1 := by
  let α := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose
  have hα : α ^ 2 = algebraMap K New.Ω a :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose_spec
  change (if g • α = α then (0 : New.QZ) else New.QZ.ofZMod 2 1) =
    if g • β = β then 0 else New.QZ.ofZMod 2 1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hβ.trans hα.symm) with rfl | rfl
  · rfl
  · simp [smul_neg]

open Classical in
lemma quadChar_apply_eq_zero_iff {K : Type} [Field K] [NumberField K] [Algebra K New.Ω]
    (a : Kˣ) {β : New.Ω} (hβ : β ^ 2 = algebraMap K New.Ω a) (g : Gal(New.Ω/K)) :
    (quadChar a).val g = 0 ↔ g • β = β := by
  have hne : New.QZ.ofZMod 2 (1 : ZMod 2) ≠ 0 := by
    rw [← map_zero (New.QZ.ofZMod 2)]; exact New.QZ.ofZMod_injective.ne (by decide)
  rw [quadChar_apply_eq a hβ g]
  split_ifs with h
  · simp [h]
  · simp [hne]; exact h

open Classical in
lemma quadChar_mul {K : Type} [Field K] [NumberField K] [Algebra K New.Ω] (a b : Kˣ) :
    quadChar (a * b) = quadChar a + quadChar b := by
  let αa := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose
  have hαa : αa ^ 2 = algebraMap K New.Ω a :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose_spec
  let αb := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω b) two_pos).choose
  have hαb : αb ^ 2 = algebraMap K New.Ω b :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω b) two_pos).choose_spec
  have hαab : (αa * αb) ^ 2 = algebraMap K New.Ω (a * b) := by
    rw [mul_pow, hαa, hαb, ← map_mul]
  have hpm {x : New.Ω} {u : Kˣ} (hx : x ^ 2 = algebraMap K New.Ω u) (g : Gal(New.Ω/K)) :
      g • x = x ∨ g • x = -x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by change (g x) ^ 2 = x ^ 2; rw [← map_pow, hx, AlgEquiv.commutes])
  have hne (u : Kˣ) {x : New.Ω} (hx : x ^ 2 = algebraMap K New.Ω u) : -x ≠ x := fun h ↦ by
    have hx0 : x ≠ 0 := fun h0 ↦ (map_ne_zero (algebraMap K New.Ω)).mpr u.ne_zero (by rw [← hx, h0]; simp)
    exact hx0 ((mul_eq_zero.mp (by linear_combination -h : (2 : New.Ω) * x = 0)).resolve_left two_ne_zero)
  ext g
  change (quadChar (a * b)).val g = (quadChar a).val g + (quadChar b).val g
  rw [quadChar_apply_eq (a * b) hαab g, quadChar_apply_eq a hαa g, quadChar_apply_eq b hαb g]
  rcases hpm hαa g with ha | ha <;> rcases hpm hαb g with hb | hb <;>
    simp [smul_mul', ha, hb, hne a hαa, hne b hαb, hne (a * b) hαab, ← map_add,
      show (1 + 1 : ZMod 2) = 0 by decide]

open Classical in
lemma two_nsmul_quadChar {K : Type} [Field K] [NumberField K] [Algebra K New.Ω] (a : Kˣ) :
    2 • quadChar a = 0 := by
  let α := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose
  have hα : α ^ 2 = algebraMap K New.Ω a :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose_spec
  ext g
  change 2 • (quadChar a).val g = 0
  rw [quadChar_apply_eq a hα g]
  by_cases h : g • α = α <;> simp [h, ← map_nsmul, show (2 • (1 : ZMod 2)) = 0 by decide]

lemma cyclicClass_eq_zero_iff_conic
    {G K E : Type} [Group G] [TopologicalSpace G] [Field K] [CharZero K] [Field E]
    [IsAlgClosed E] [Algebra K E] [MulSemiringAction G E] [New.IsProGalois G K E]
    {χ : New.QZChar G} {a : Kˣ} {α : E} (hα : α ^ 2 = algebraMap K E a)
    (hχ : ∀ g : G, χ.val g = 0 ↔ g • α = α) (b : Kˣ) :
    New.cyclicClass New.unitsRep χ (New.DiscreteUnits.ofBase G E (Additive.ofMul b)) = 0 ↔
      ∃ x y : K, (a : K) * x ^ 2 + (b : K) * y ^ 2 = 1 := by
  by_cases hmem : α ∈ Set.range (algebraMap K E)
  · obtain ⟨r, hr⟩ := hmem
    have hχ0 : χ = 0 := by ext g; exact (hχ g).mpr (hr ▸ smul_algebraMap g r)
    have hr2 : r ^ 2 = a := (algebraMap K E).injective (by rw [map_pow, hr, hα])
    have hr_ne : r ≠ 0 := fun h0 ↦ a.ne_zero (by rw [← hr2, h0, zero_pow two_ne_zero])
    refine ⟨fun _ ↦ ⟨r⁻¹, 0, ?_⟩, fun _ ↦ by simp [hχ0]⟩
    rw [zero_pow two_ne_zero, mul_zero, add_zero, inv_pow, ← hr2, mul_inv_cancel₀ (pow_ne_zero 2 hr_ne)]
  · have hnsq : ¬ IsSquare (a : K) := fun ⟨r, hr⟩ ↦ hmem (by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hα.trans (by rw [hr, ← sq, map_pow])) with h | h
      · exact ⟨r, h.symm⟩
      · exact ⟨-r, by rw [map_neg, h]⟩)
    let M := IntermediateField.adjoin K ({α} : Set E)
    let αM : M := ⟨α, IntermediateField.subset_adjoin K {α} rfl⟩
    let _ : Fact (¬ IsSquare (a : K)) := ⟨hnsq⟩
    let φ : QuadraticAlgebra K (a : K) 0 →ₐ[K] M :=
      QuadraticAlgebra.lift ⟨αM, Subtype.ext (by simpa [Algebra.smul_def, sq] using hα)⟩
    have hsurj : Function.Surjective φ := by
      have hle : M ≤ φ.fieldRange.map M.val := IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ by
        obtain rfl := hx
        exact ⟨φ QuadraticAlgebra.omega, ⟨QuadraticAlgebra.omega, rfl⟩, by simp [φ, αM]⟩
      intro z
      obtain ⟨w, hw, hwz⟩ := hle z.property
      rw [Subtype.ext hwz] at hw
      exact AlgHom.mem_fieldRange.mp hw
    let e : QuadraticAlgebra K (a : K) 0 ≃ₐ[K] M := AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
    have hfin : Module.Finite K M := Module.Finite.equiv e.toLinearEquiv
    have hspan (z : M) : ∃ c d : K, z = algebraMap K M c + algebraMap K M d * αM := by
      obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective z
      refine ⟨c, d, ?_⟩
      change φ ⟨c, d⟩ = _
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_add, map_mul, AlgHom.commutes]
      simp [φ, αM]
    have hnorm (c d : K) : Algebra.norm K (algebraMap K M c + algebraMap K M d * αM) =
        c ^ 2 - (a : K) * d ^ 2 := by
      have harg : algebraMap K M c + algebraMap K M d * αM = e ⟨c, d⟩ := by
        change _ = φ ⟨c, d⟩
        rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, map_add, map_mul, AlgHom.commutes]
        simp [φ, αM]
      rw [harg, Algebra.norm_eq_of_algEquiv e, Algebra.norm_apply]
      change (DistribSMul.toLinearMap K (QuadraticAlgebra K (a : K) 0)
        ({ re := c, im := d } : QuadraticAlgebra K (a : K) 0)).det = _
      rw [QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def]
      simp; ring
    have hfix : _root_.fixingSubgroup G (Set.range (algebraMap M E)) = New.QZChar.ker χ := by
      ext g
      rw [_root_.mem_fixingSubgroup_iff, New.QZChar.mem_ker_iff_val_eq_zero, hχ g]
      refine ⟨fun h ↦ h α ⟨αM, rfl⟩, fun h _ ⟨x, hx⟩ ↦ ?_⟩
      subst hx
      obtain ⟨c, d, rfl⟩ := hspan x
      simp [map_add, map_mul, smul_add, smul_mul', smul_algebraMap, h, αM]
    have hgal : New.IsProGalois (New.QZChar.ker χ) M E :=
      New.IsProGalois.of_fixingSubgroup_eq (K := K) hfix
    rw [New.cyclicClass_eq_zero_iff_norm (L := M) b]
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨x, y, hxy⟩ ↦ ?_⟩
    · obtain ⟨c, d, hcd⟩ := hspan z.val
      have hn : c ^ 2 - (a : K) * d ^ 2 = (b : K) := by
        rw [← hnorm c d, ← hcd]; exact congrArg Units.val hz
      by_cases hc : c = 0
      · have hd : d ≠ 0 := fun hd ↦ b.ne_zero (by rw [hc, hd] at hn; simpa using hn.symm)
        refine ⟨(1 + a) / (2 * a), (1 - a) / (2 * a * d), ?_⟩
        rw [hc] at hn; field_simp [a.ne_zero, hd]; linear_combination -(1 - (a : K)) ^ 2 * hn
      · refine ⟨d / c, 1 / c, ?_⟩
        field_simp [hc]; linear_combination -hn
    · have hy : y ≠ 0 := fun hy0 ↦ hnsq ⟨x⁻¹, by
        have hax : (a : K) * x ^ 2 = 1 := by simpa [hy0] using hxy
        have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hax
        field_simp [hx0]; linear_combination hax⟩
      let z₀ : M := algebraMap K M (1 / y) + algebraMap K M (x / y) * αM
      have hnz : Algebra.norm K z₀ = (b : K) := by
        rw [hnorm]; field_simp [hy]; linear_combination -hxy
      exact ⟨Units.mk0 z₀ (fun h0 ↦ b.ne_zero (by rw [← hnz, h0, Algebra.norm_zero])), Units.ext hnz⟩

lemma abelianLift_artinAt_quadChar_eq_one_iff {K : Type} [Field K] [NumberField K]
    [Algebra K New.Ω] (D : QuatAlg K) (v : New.FinPlace K) :
    New.QZChar.abelianLift (quadChar (Units.mk0 D.a D.ha))
      (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele (Units.mk0 D.b D.hb)))) = 1 ↔
      D.IsSplitAtFinPlace v := by
  let a := Units.mk0 D.a D.ha
  let b := Units.mk0 D.b D.hb
  let A := New.placeOver v
  have hv : New.IsPlaceOver A v := v.isPlaceOver_placeOver
  obtain ⟨p, _, h_alg, j, ⟨emb⟩⟩ := hv.exists_isCompletionEmb Gal(New.Ω/K)
  let Dv := New.decompGroup Gal(New.Ω/K) A
  let χv := New.QZChar.comap (New.subgroupIncl Dv) (quadChar a)
  let av := Units.map (algebraMap K (New.LocField v)).toMonoidHom a
  let bv := Units.map (algebraMap K (New.LocField v)).toMonoidHom b
  rw [hv.abelianLift_artinAt (quadChar a) (New.ideleAt v (New.principalIdele b))]
  change New.QZChar.abelianLift χv (New.localArtin Gal(New.Ω/K) A v bv) = 1 ↔ _
  have hloc := (hv.isLocalArtin_localArtin emb).1 χv bv
  have hcyc : New.QZChar.abelianLift χv (New.localArtin Gal(New.Ω/K) A v bv) = 1 ↔
      New.cyclicClass New.unitsRep χv
        (New.DiscreteUnits.ofBase Dv (PadicAlgCl p) (Additive.ofMul bv)) = 0 := by
    rw [← neg_eq_zero, ← hloc]
    exact (map_eq_zero_iff _ emb.isClassOfInvariant_classOfInvariant.1).symm
  rw [hcyc, D.isSplitAtFinPlace_iff v]
  let α := (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose
  have hα : α ^ 2 = algebraMap K New.Ω a :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap K New.Ω a) two_pos).choose_spec
  let := emb.toMulSemiringAction
  have : New.IsProGalois (↥Dv) (New.LocField v) (PadicAlgCl p) := emb.toIsLocalGalois.toIsProGalois
  exact cyclicClass_eq_zero_iff_conic (a := av) (α := j α)
    (by rw [← map_pow, hα, emb.map_algebraMap]; rfl)
    (fun g ↦ (quadChar_apply_eq_zero_iff a hα g.1).trans
      ⟨fun h ↦ (emb.equivariant g α).symm.trans (congrArg j h),
        fun h ↦ j.injective ((emb.equivariant g α).trans h)⟩) bv

end Lib.HilbertGalois
