module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import Lib.AlgebraicGeometry.AbelianVariety.MulByDegree
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TraceSplit
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Fiberwise Ample Vanishing `H^q(A_k, ℳ_k^{⊗ m}) = 0` (`q > 0, m ≥ 1`)

Over any field `k`:
1. For any abelian scheme `A` over `Spec k` and `n : ℕ` with `(n : k) ≠ 0`, proves that
   `mulByOver A n : A ⟶ A` is finite, flat, locally of finite presentation, with
   `rank (pushforward [n] 𝒪_A) = n ^ (2 * g)` everywhere on `A`.
2. Deduces the `[n]`-trace-split vanishing criterion: for any `n : ℕ` with `(n : k) ≠ 0`,
   `Subsingleton (Cohomology (ℳ^{⊗ n²}) q) → Subsingleton (Cohomology ℳ q)` (and similarly for
   `ℳ⁻¹`, used for negative ample vanishing with `a = n²` coprime to `ℓ`).
3. Combining `[2^r]^*` with Serre vanishing proves `H^q(A_k, ℳ_k^{⊗ m}) = 0` for all `q > 0`,
   `m ≥ 1` whenever `(2 : k) ≠ 0` and `ℳ_k` is very ample with `ParallelogramLaw`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.AlgebraicGeometry.AbelianVariety
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {k : Type} [Field k]

/-- On an abelian scheme over a field `k`, `mulByOver A n` agrees with the `AbelianVariety`
multiplication-by-`n` morphism. -/
lemma mulByOver_eq_toAbelianVariety_mulBy (A : AbelianScheme (Spec (.of k))) (n : ℕ) :
    (mulByOver A n).left = (A.toAbelianVariety.mulBy (n : ℤ)).hom.hom.hom.hom.left := by
  let B := A.toAbelianVariety
  let _ : GrpObj A.toOver := A.grpObj
  suffices h : mulByOver A n = (B.mulBy (n : ℤ)).hom.hom.hom.hom from congrArg Over.Hom.left h
  induction n with
  | zero =>
    simp [mulByOver, AbelianVariety.mulBy_zero]
    rfl
  | succ n ih =>
    rw [mulByOver, pow_succ, show (𝟙 A.toOver : A.toOver ⟶ A.toOver) ^ n = mulByOver A n from rfl,
      ih, Nat.cast_succ, AbelianVariety.mulBy_add, AbelianVariety.mulBy_one]
    rfl

/-- For `n : ℕ` with `(n : k) ≠ 0`, `mulByOver A n` on an abelian scheme `A` over `Spec k` is
finite, étale (hence flat and lfp), and its pushforward structure sheaf has constant rank
`n ^ (2 * dim B)` everywhere on `A`. -/
theorem mulByOver_finite_etale_rank (A : AbelianScheme (Spec (.of k))) {n : ℕ}
    (hn : (n : k) ≠ 0) :
    let f : A.toScheme ⟶ A.toScheme := (mulByOver A n).left
    IsFinite f ∧ Etale f ∧ Flat f ∧ LocallyOfFinitePresentation f ∧
      ∃ (_hf : IsFinite f) (_hfl : Flat f) (_hlfp : LocallyOfFinitePresentation f),
        ∀ y : A.toScheme,
          ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf A.toScheme))).rank y =
            n ^ (2 * Module.finrank k A.toAbelianVariety.TangentSpace) := by
  let B := A.toAbelianVariety
  obtain ⟨hfin, het, hdeg⟩ := mulByDegree k B n hn
  have hfeq : (mulByOver A n).left = (B.mulBy (n : ℤ)).hom.hom.hom.hom.left :=
    mulByOver_eq_toAbelianVariety_mulBy A n
  have hfin' : IsFinite (mulByOver A n).left := hfeq ▸ hfin
  have het' : Etale (mulByOver A n).left := hfeq ▸ het
  have hfl' : Flat (mulByOver A n).left := inferInstance
  have hlfp' : LocallyOfFinitePresentation (mulByOver A n).left := inferInstance
  refine ⟨hfin', het', hfl', hlfp', hfin', hfl', hlfp', fun y ↦ ?_⟩
  let E := (FiniteLocallyFreeSheaf.pushforward (mulByOver A n).left).obj
    (𝟙_ (FiniteLocallyFreeSheaf A.toScheme))
  have hconn : PreconnectedSpace A.toScheme := by
    change PreconnectedSpace B.toScheme
    infer_instance
  let s₀ : Spec (.of k) := IsLocalRing.closedPoint k
  have hconst : E.rank y = E.rank (A.zeroSection s₀) :=
    E.rank.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ y)
      (Set.mem_univ (A.zeroSection s₀))
  rw [hconst, FiniteLocallyFreeSheaf.rank_pushforward_unit_apply]
  have hdeg0 := hdeg s₀
  rw [TauCeti.GroupScheme.degree_eq_finrank] at hdeg0
  change (mulByOver A n).left.finrank (A.zeroSection s₀) = _
  rw [← hdeg0]
  congr 1

/-- Over a field `k`, `normalizedClass A (LineBundleClass.mk M) = LineBundleClass.mk M` because
`Pic(Spec k) = 1`. -/
lemma normalizedClass_eq_self_field (A : AbelianScheme (Spec (.of k)))
    (M : InvertibleSheaf A.toScheme) :
    normalizedClass A (LineBundleClass.mk M) = LineBundleClass.mk M := by
  dsimp only [normalizedClass]
  have h1 : LineBundleClass.pullback A.zeroSection (LineBundleClass.mk M) = 1 :=
    Subsingleton.elim _ _
  rw [h1, LineBundleClass.pullback_one, inv_one, mul_one]

/-- Over a field `k`, for any `n : ℕ` with `(n : k) ≠ 0`, `M` satisfying `ParallelogramLaw`, and
any `q : ℕ`, vanishing of `H^q(A, M^{⊗ n²})` implies vanishing of `H^q(A, M)`. -/
theorem subsingleton_cohomology_of_mulBy_pow_field (A : AbelianScheme (Spec (.of k)))
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    {n : ℕ} (hn : (n : k) ≠ 0) (q : ℕ)
    [hsub : Subsingleton (Cohomology (TauCeti.tensorPow M (n ^ 2)).obj q)] :
    Subsingleton (Cohomology M.obj q) := by
  obtain ⟨_, _, _, _, hfin, hfl, hlfp, hrank⟩ := mulByOver_finite_etale_rank A hn
  have hN_unit : IsUnit ((n ^ (2 * Module.finrank k A.toAbelianVariety.TangentSpace) : ℕ) :
      Γ(A.toScheme, ⊤)) := by
    have hk_unit : IsUnit ((n ^ (2 * Module.finrank k A.toAbelianVariety.TangentSpace) : ℕ) : k) := by
      rw [Nat.cast_pow]; exact (Ne.isUnit hn).pow _
    have hmap : ((n ^ (2 * Module.finrank k A.toAbelianVariety.TangentSpace) : ℕ) :
        Γ(A.toScheme, ⊤)) =
        A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv
          ((n ^ (2 * Module.finrank k A.toAbelianVariety.TangentSpace) : ℕ) : k)) := by
      rw [map_natCast, map_natCast]
    rw [hmap]
    exact (hk_unit.map (Scheme.ΓSpecIso (.of k)).inv.hom).map A.toOver.hom.appTop.hom
  have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback (mulByOver A n).left).obj M) =
      LineBundleClass.mk (TauCeti.tensorPow M (n ^ 2)) := by
    rw [LineBundleClass.mk_tensorPow, ← LineBundleClass.pullback_mk,
      ← normalizedClass_eq_self_field A M,
      pullback_mulByOver_normalizedClass A (LineBundleClass.mk M) hpar n]
  obtain ⟨eIso⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls
  have hsubPull : Subsingleton (Cohomology ((Scheme.Modules.pullback (mulByOver A n).left).obj
      ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj M).obj) q) := by
    let e := (cohomologyFunctor A.toScheme q).mapIso eIso
    exact ⟨fun x y ↦ by
      have hxy : e.hom x = e.hom y := @Subsingleton.elim _ hsub _ _
      have hxy' := congrArg e.inv hxy
      have h1 : ∀ z, e.inv (e.hom z) = z := fun z ↦ ConcreteCategory.congr_hom e.hom_inv_id z
      erw [h1, h1] at hxy'; exact hxy'⟩
  exact subsingleton_cohomology_of_pullback_traceSplit (mulByOver A n).left hrank hN_unit
    ((InvertibleSheaf.toFiniteLocallyFree A.toScheme).obj M) q

lemma parallelogramLaw_pow {S : Scheme} (A : AbelianScheme S) {c : LineBundleClass A.toScheme}
    (hc : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj c) (m : ℕ) :
    @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (c ^ m) := by
  let _ : GrpObj A.toOver := A.grpObj
  induction m with
  | zero => simpa using LineBundleClass.ParallelogramLaw.one (G := A.toOver)
  | succ m ih => rw [pow_succ]; exact ih.mul hc

/-- **Link 2 (Fiberwise Ample Vanishing, arbitrary characteristic)**: on an abelian scheme `A` over
any field `k`, for any very ample invertible sheaf `M` (pullback of `𝒪(1)` along a closed immersion
into `Proj (Sym_k V)` with `Module.Finite k V`) satisfying `ParallelogramLaw`,
`H^q(A, M^{⊗ m}) = 0` for EVERY `m ≥ 1` and EVERY `q > 0`! -/
theorem subsingleton_cohomology_pos_of_veryAmple_parallelogram_anyChar
    (A : AbelianScheme (Spec (.of k)))
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    {V : Type} [AddCommMonoid V] [Module k V] [Module.Finite k V]
    (j : A.toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V))
    [IsClosedImmersion j]
    (hM : Nonempty (M.obj ≅ (Scheme.Modules.pullback j).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V) 1)))
    {m : ℕ} (hm : 0 < m) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology (TauCeti.tensorPow M m).obj q) := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k V
  obtain ⟨m₀, hm₀⟩ := j.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf
    (𝟙_ A.toScheme.Modules)
  -- Pick `q₀ ∈ {2, 3}` nonzero in `k`, and `r` large enough so `(q₀^r)^2 * m ≥ m₀`.
  classical
  let q₀ : ℕ := if (2 : k) = 0 then 3 else 2
  have hq0_ge : 2 ≤ q₀ := by dsimp [q₀]; split_ifs <;> norm_num
  have hq0_ne : (q₀ : k) ≠ 0 := by
    dsimp [q₀]; split_ifs with h2
    · have h3 : ((3 : ℕ) : k) = (2 : k) + 1 := by norm_num
      rw [h3, h2, zero_add]
      exact one_ne_zero
    · exact_mod_cast h2
  let r : ℕ := m₀.toNat + 1
  have hqrm : m₀ ≤ ((q₀ ^ r) ^ 2 * m : ℕ) := by
    have h1 : m₀ ≤ (m₀.toNat : ℤ) := Int.self_le_toNat m₀
    have hqr : r < q₀ ^ r := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq0_ge r)
    have hsq : r ≤ (q₀ ^ r) ^ 2 := le_trans hqr.le (Nat.le_self_pow (by norm_num) _)
    have hmul : (q₀ ^ r) ^ 2 ≤ (q₀ ^ r) ^ 2 * m := Nat.le_mul_of_pos_right _ hm
    omega
  have hqr_ne : ((q₀ ^ r : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero r hq0_ne
  -- Show `H^q(A, (M^{⊗ m})^{⊗ (q₀^r)^2}) = 0` via Serre vanishing!
  have hsub_big : Subsingleton (Cohomology
      (TauCeti.tensorPow (TauCeti.tensorPow M m) ((q₀ ^ r) ^ 2)).obj q) := by
    have hvan := hm₀ (((q₀ ^ r) ^ 2 * m : ℕ) : ℤ) hqrm q hq
    let ktot : ℕ := (q₀ ^ r) ^ 2 * m
    have hpow_iso : Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow M m) ((q₀ ^ r) ^ 2)).obj ≅
        (TauCeti.tensorPow M ktot).obj) := by
      have h1 := InvertibleSheaf.nonempty_tensorPow_tensorPow_iso M m ((q₀ ^ r) ^ 2)
      rw [mul_comm m ((q₀ ^ r) ^ 2)] at h1
      exact h1
    obtain ⟨ePow⟩ := hpow_iso
    obtain ⟨eM⟩ := hM
    let O1 : InvertibleSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 1, Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (_root_.SymmetricAlgebra.ι k V)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k V)
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k V id (by simp)) 1⟩
    let jO1 : InvertibleSheaf A.toScheme := (InvertibleSheaf.pullback j).obj O1
    obtain ⟨ePullPow⟩ := InvertibleSheaf.nonempty_pullback_tensorPow_iso j O1 ktot
    obtain ⟨eMpow⟩ := InvertibleSheaf.nonempty_tensorPow_obj_iso (L := M) (K := jO1) ⟨eM⟩ ktot
    let Ok : InvertibleSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 ktot, Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (_root_.SymmetricAlgebra.ι k V)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k V)
        (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k V id (by simp)) ktot⟩
    let eTwist : (TauCeti.tensorPow O1 ktot).obj ≅ Ok.obj :=
      (LineBundleClass.mk_eq_mk_iff.mp (by
        rw [LineBundleClass.mk_tensorPow]
        have h := Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι k V)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k V)
          (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top k V id (by simp)) (ktot : ℤ)
        simpa [O1, Ok] using h.symm)).some
    let eTot : (TauCeti.tensorPow (TauCeti.tensorPow M m) ((q₀ ^ r) ^ 2)).obj ≅
        𝟙_ A.toScheme.Modules ⊗ (Scheme.Modules.pullback j).obj (Proj.twistingSheaf 𝒜 ktot) :=
      ePow ≪≫ eMpow ≪≫ ePullPow.symm ≪≫
        (Scheme.Modules.pullback j).mapIso eTwist ≪≫ (λ_ _).symm
    let eH := (cohomologyFunctor A.toScheme q).mapIso eTot
    exact ⟨fun x y ↦ by
      have hxy : eH.hom x = eH.hom y := @Subsingleton.elim _ hvan _ _
      have hxy' := congrArg eH.inv hxy
      have h1 : ∀ z, eH.inv (eH.hom z) = z := fun z ↦ ConcreteCategory.congr_hom eH.hom_inv_id z
      erw [h1, h1] at hxy'; exact hxy'⟩
  have hpar_m : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj
      (LineBundleClass.mk (TauCeti.tensorPow M m)) := by
    rw [LineBundleClass.mk_tensorPow]
    exact parallelogramLaw_pow A hpar m
  exact subsingleton_cohomology_of_mulBy_pow_field A (TauCeti.tensorPow M m) hpar_m hqr_ne q

/-- **Link 2 (Fiberwise Ample Vanishing)**: on an abelian scheme `A` over a field `k` of
characteristic `≠ 2`, for any very ample invertible sheaf `M` (pullback of `𝒪(1)` along a closed
immersion into `Proj (Sym_k V)` with `Module.Finite k V`) satisfying `ParallelogramLaw`,
`H^q(A, M^{⊗ m}) = 0` for EVERY `m ≥ 1` and EVERY `q > 0`! -/
theorem subsingleton_cohomology_pos_of_veryAmple_parallelogram
    (A : AbelianScheme (Spec (.of k))) (_h2 : (2 : k) ≠ 0)
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    {V : Type} [AddCommMonoid V] [Module k V] [Module.Finite k V]
    (j : A.toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V))
    [IsClosedImmersion j]
    (hM : Nonempty (M.obj ≅ (Scheme.Modules.pullback j).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k V) 1)))
    {m : ℕ} (hm : 0 < m) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology (TauCeti.tensorPow M m).obj q) :=
  subsingleton_cohomology_pos_of_veryAmple_parallelogram_anyChar A M hpar j hM hm hq

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
