module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMTorsionGeneralFlat
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Finite `M_𝔫`-Torsion Lattice Index and Holomorphic Complex Torsion Points

For any nonzero ideal `𝔫 : (Ideal (𝓞 F))⁰` (even or odd, `M_𝔫 := Ideal.absNorm 𝔫.1 ≠ 0`):
1. `TorsIdx P 𝔫 c`: finite `M_𝔫`-torsion index `(1/M_𝔫 · Λ_c) / Λ_c`, proved finite via
   `Module.Finite ℤ` on `polarizationLattice`.
2. `isClosedImmersion_rmMTorsionι`: `(rmMTorsionι X hm).left` is a closed immersion into `X.A_U`.
3. `rmTorsionComplexPt`: complex `M_𝔫`-torsion points in `(rmMTorsion (M.X c) _).carrier`,
   proved holomorphic on `halfSpaceSet F` via `rmUniformisation_holomorphicAt` and
   `holomorphicAt_of_isClosedImmersion`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section TorsionIndex

variable {F : Type} [Field F] [NumberField F]

/-- Positive integer modulus `M_𝔫 := Ideal.absNorm 𝔫.1` annihilating `A[𝔫]` (even or odd `𝔫`). -/
abbrev torsNorm (𝔫 : (Ideal (𝓞 F))⁰) : ℕ := Ideal.absNorm 𝔫.1

theorem torsNorm_ne_zero (𝔫 : (Ideal (𝓞 F))⁰) : torsNorm 𝔫 ≠ 0 := by
  have hne : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  exact mt Ideal.absNorm_eq_zero_iff.mp hne

/-- `ℤ`-submodule `{u : Fin 2 → F | M_𝔫 • u ∈ polarizationLattice (P.t c)}`. -/
def torsSubmod (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Submodule ℤ (Fin 2 → F) :=
  ((polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ).comap
    ((torsNorm 𝔫 : ℤ) • (LinearMap.id : (Fin 2 → F) →ₗ[ℤ] (Fin 2 → F)))

/-- Finite `M_𝔫`-torsion index `(1/M_𝔫 · Λ_c) / Λ_c`. -/
abbrev TorsIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) : Type :=
  torsSubmod P 𝔫 c ⧸
    ((polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ).submoduleOf
      (torsSubmod P 𝔫 c)

/-- Chosen representative vector `u : Fin 2 → F` for `t : TorsIdx P 𝔫 c`. -/
def torsIdxRep {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    (t : TorsIdx P 𝔫 c) : Fin 2 → F :=
  (Submodule.Quotient.mk_surjective _ t).choose.1

theorem torsIdxRep_mem (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (t : TorsIdx P 𝔫 c) :
    (torsNorm 𝔫 : F) • torsIdxRep t ∈
      polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := (Submodule.Quotient.mk_surjective _ t).choose.2
  simpa [torsSubmod, torsIdxRep, zsmul_eq_mul, smul_eq_mul] using h

private lemma finite_quot_zsmul_of_moduleFinite {L : Type*} [AddCommGroup L] [Module.Finite ℤ L]
    {m : ℕ} (hm : m ≠ 0) :
    Finite (L ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))) := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' ℤ L
  let : NeZero m := ⟨hm⟩
  let Q := L ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))
  let g : (Fin k → ZMod m) → Q := fun v ↦
    Submodule.Quotient.mk (f fun i ↦ ((v i).val : ℤ))
  refine Finite.of_surjective g fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨w, rfl⟩ := hf x
  refine ⟨fun i ↦ (w i : ZMod m), (Submodule.Quotient.eq _).mpr ?_⟩
  have hsub (i : Fin k) : ∃ c : ℤ, (((w i : ZMod m).val : ℤ) - w i) = (m : ℤ) * c := by
    change (m : ℤ) ∣ (((w i : ZMod m).val : ℤ) - w i)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  choose c hc using hsub
  refine ⟨f c, ?_⟩
  change (m : ℤ) • f c = f (fun i ↦ ((w i : ZMod m).val : ℤ)) - f w
  rw [← map_smul, ← map_sub]
  congr 1; ext i; exact (hc i).symm

private lemma moduleFinite_fractionalIdeal (I : FractionalIdeal (𝓞 F)⁰ F) :
    Module.Finite ℤ (I : Submodule (𝓞 F) F) := by
  let S : Submodule (𝓞 F) F := I
  obtain ⟨a, ha0, ha⟩ := I.2
  have ha_ne : (a : F) ≠ 0 := by
    have : a ≠ 0 := nonZeroDivisors.ne_zero ha0
    exact (FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr this
  let emb : S →ₗ[𝓞 F] 𝓞 F :=
    { toFun := fun x ↦ (ha x.1 x.2).choose
      map_add' := fun x y ↦ FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
        rw [map_add, (ha (x.1 + y.1) (S.add_mem x.2 y.2)).choose_spec,
          (ha x.1 x.2).choose_spec, (ha y.1 y.2).choose_spec, smul_add]
      map_smul' := fun r x ↦ FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
        change algebraMap (𝓞 F) F (ha (r • x.1) (S.smul_mem r x.2)).choose =
          algebraMap (𝓞 F) F (r * (ha x.1 x.2).choose)
        rw [(ha (r • x.1) (S.smul_mem r x.2)).choose_spec, map_mul, (ha x.1 x.2).choose_spec,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring }
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ Subtype.ext <|
    mul_left_cancel₀ ha_ne <| by
      rw [← Algebra.smul_def, ← Algebra.smul_def, ← (ha x.1 x.2).choose_spec,
        ← (ha y.1 y.2).choose_spec]
      exact congrArg (algebraMap (𝓞 F) F) hxy
  have : Module.Finite (𝓞 F) S := Module.Finite.of_injective emb hemb_inj
  exact Module.Finite.trans (𝓞 F) S

instance finite_torsIdx (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Finite (TorsIdx P 𝔫 c) := by
  let I₁ : FractionalIdeal (𝓞 F)⁰ F := 1
  let I₂ : FractionalIdeal (𝓞 F)⁰ F := (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  let S₁ : Submodule (𝓞 F) F := I₁
  let S₂ : Submodule (𝓞 F) F := I₂
  have : Module.Finite ℤ S₁ := moduleFinite_fractionalIdeal I₁
  have : Module.Finite ℤ S₂ := moduleFinite_fractionalIdeal I₂
  let Λ := (polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ
  let eΛ : Λ ≃ₗ[ℤ] S₁ × S₂ :=
    { toFun := fun u ↦ (⟨u.1 0, (mem_polarizationLattice.mp u.2).1⟩,
        ⟨u.1 1, (mem_polarizationLattice.mp u.2).2⟩)
      invFun := fun p ↦ ⟨![p.1.1, p.2.1], mem_polarizationLattice.mpr ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun u ↦ Subtype.ext <| by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite ℤ Λ := Module.Finite.equiv eΛ.symm
  have : Finite (Λ ⧸ LinearMap.range ((torsNorm 𝔫 : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ))) :=
    finite_quot_zsmul_of_moduleFinite (torsNorm_ne_zero 𝔫)
  let φ : torsSubmod P 𝔫 c →ₗ[ℤ] Λ :=
    { toFun := fun u ↦ ⟨(torsNorm 𝔫 : ℤ) • u.1, u.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun r u ↦ Subtype.ext (smul_comm _ r u.1) }
  let ψ : TorsIdx P 𝔫 c →ₗ[ℤ] Λ ⧸ LinearMap.range ((torsNorm 𝔫 : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ)) :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp φ) fun u hu ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨u.1, hu⟩, rfl⟩
  refine Finite.of_injective ψ fun x y hxy ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hsub : φ (u - v) ∈ LinearMap.range ((torsNorm 𝔫 : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ)) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have h0 : ψ (Submodule.Quotient.mk (u - v)) = 0 := by
      rw [Submodule.Quotient.mk_sub, map_sub, sub_eq_zero]; exact hxy
    simpa [ψ] using h0
  obtain ⟨w, hw⟩ := hsub
  have hne : (torsNorm 𝔫 : F) ≠ 0 := Nat.cast_ne_zero.mpr (torsNorm_ne_zero 𝔫)
  have huv : u.1 - v.1 = w.1 := by
    ext i
    have hi := congrFun (congrArg Subtype.val hw) i
    exact mul_left_cancel₀ hne (by simpa [φ, Pi.smul_apply, zsmul_eq_mul] using hi.symm)
  exact (Submodule.Quotient.eq _).mpr (show u.1 - v.1 ∈ Λ from huv ▸ w.2)

end TorsionIndex

section ClosedImmersionAndComplexTorsion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `rmMTorsionι X hm` is a closed immersion of underlying schemes. -/
theorem isClosedImmersion_rmMTorsionι {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {m : ℕ} (hm : m ≠ 0) :
    IsClosedImmersion (rmMTorsionι X hm).left := by
  have : Mono (rmMTorsionι X hm) := mono_rmMTorsionι X hm
  have hmono : Mono (rmMTorsionι X hm).left := ⟨fun {T} a b hab ↦ by
    have hw : a ≫ (rmMTorsion X hm).structureMap = b ≫ (rmMTorsion X hm).structureMap := by
      have h1 : (rmMTorsionι X hm).left ≫ X.A_U.hom = (rmMTorsion X hm).structureMap :=
        (rmMTorsionι X hm).w
      rw [← h1, ← Category.assoc, hab, Category.assoc]
    have h_over : (Over.homMk a rfl : Over.mk (a ≫ (rmMTorsion X hm).structureMap) ⟶
        (rmMTorsion X hm).toOver) = Over.homMk b hw.symm :=
      (cancel_mono (rmMTorsionι X hm)).1 (Over.OverMorphism.ext hab)
    exact congrArg Over.Hom.left h_over⟩
  have : IsFinite (rmMTorsion X hm).structureMap := (rmMTorsion X hm).finite
  have : IsProper X.A_U.hom := X.isAbelian.toIsProper
  have : IsProper ((rmMTorsionι X hm).left ≫ X.A_U.hom) := by
    rw [(rmMTorsionι X hm).w]
    exact inferInstanceAs (IsProper (rmMTorsion X hm).structureMap)
  have hprop : IsProper (rmMTorsionι X hm).left := IsProper.of_comp (rmMTorsionι X hm).left X.A_U.hom
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, hmono⟩

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Complex `M_𝔫`-torsion point in `(rmMTorsion (M.X c) _).carrier` over `Spec M.OGlob`. -/
def rmTorsionComplexPt (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : TorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
    Over.mk (Spec.map (CommRingCat.ofHom M.ιO)) ⟶
      Over.mk ((rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap ≫
        (M.X c).U_ab.ι ≫ (M.C c).scheme.hom) :=
  let X := M.X c
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  let w := gbc.pointEquiv ((X.u τ).expMap (rmPeriodMap τ (torsIdxRep t)))
  have hw : torsNorm 𝔫 • w = 0 := by
    change torsNorm 𝔫 • gbc.pointEquiv _ = 0
    rw [← map_nsmul, ← map_nsmul, ← map_nsmul]
    have hlat : rmPeriodMap τ (torsNorm 𝔫 • torsIdxRep t) ∈ (X.u τ).lattice := by
      rw [X.u_lattice τ]
      exact ⟨(torsNorm 𝔫 : F) • torsIdxRep t, torsIdxRep_mem P 𝔫 c t, by
        rw [Nat.cast_smul_eq_nsmul]⟩
    rw [((X.u τ).eq_zero_iff _).mp hlat, map_zero]
  let pt := rmMTorsionLift X (torsNorm_ne_zero 𝔫) w hw
  Over.homMk pt.left (by
    change pt.left ≫ (rmMTorsion X (torsNorm_ne_zero 𝔫)).toOver.hom ≫ X.U_ab.ι ≫ (M.C c).scheme.hom = _
    rw [← Category.assoc, pt.w]
    change (𝟙 (Spec (.of ℂ)) ≫ X.ηU τ) ≫ X.U_ab.ι ≫ (M.C c).scheme.hom = _
    rw [Category.id_comp, ← Category.assoc, X.ηU_eq]
    exact ((M.C c).point τ).w)

lemma rmTorsionComplexPt_comp_ι (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : TorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
    (rmTorsionComplexPt M 𝔫 c t τ).left ≫ (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left =
      (((M.X c).u τ).expMap (rmPeriodMap τ (torsIdxRep t))).left ≫
        ((M.X c).toFamily ((M.X c).ηU τ)).left := by
  dsimp only [rmTorsionComplexPt]
  change (rmMTorsionLift (M.X c) (torsNorm_ne_zero 𝔫) _ _ ≫
      rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left = _
  rw [rmMTorsionLift_comp]
  exact congrArg Over.Hom.left
    ((isGroupBaseChange_counit (O := 𝓞 F) (A := (M.X c).A_U) ((M.X c).ηU τ)).pointEquiv_apply _)

theorem holomorphicAt_rmTorsionComplexPt (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : TorsIdx P 𝔫 c)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun z : InfinitePlace F → ℂ ↦
        (rmTorsionComplexPt M 𝔫 c t (fun w ↦ UpperHalfPlane.ofComplex (z w))).left) τ₀ := by
  have : IsClosedImmersion (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left :=
    isClosedImmersion_rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)
  refine holomorphicAt_of_isClosedImmersion (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left ?_
  let g : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) × RMComplexSpace F :=
    fun z ↦ (z, rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (z w)) (torsIdxRep t))
  have hcomp : (fun z : InfinitePlace F → ℂ ↦
      (rmTorsionComplexPt M 𝔫 c t (fun w ↦ UpperHalfPlane.ofComplex (z w))).left ≫
        (rmMTorsionι (M.X c) (torsNorm_ne_zero 𝔫)).left) =
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        atGeneric ((M.X c).u hτ).expMap q.2 ≫
          ((Over.mapPullbackAdj ((M.X c).ηU hτ)).counit.app (M.X c).A_U).left) ∘ g := by
    funext z
    rw [rmTorsionComplexPt_comp_ι]; rfl
  rw [hcomp]
  have hg : AnalyticAt ℂ g τ₀ :=
    ((ContinuousLinearMap.id ℂ (InfinitePlace F → ℂ)).analyticAt τ₀).prod
      (rmPeriodMap_ofHalfSpace_analyticAt (torsIdxRep t) hτ₀)
  exact (rmUniformisation_holomorphicAt (P.t c) (M.he c) odd_one (M.hr c)
    (by have := M.hr3 c; omega) (M.i c) M.ιO (M.X c) hτ₀ _).comp (g := g) hg

end ClosedImmersionAndComplexTorsion

end Lib.HilbertModularForms.Silliman.ConstTerm
