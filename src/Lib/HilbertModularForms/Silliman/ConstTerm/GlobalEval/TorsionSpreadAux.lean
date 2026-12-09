module

public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeMapIsoAux
public import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ComplexCompat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# Torsion Index & Fiber Rigidity Helpers (`GlobalEval/TorsionSpreadAux`)

1. `torsSubmodInt`, `TorsModInt`, `finite_torsModInt`, `torsModRep`, `torsModRep_sub_mem_iff`:
   finite quotient `((1/m) L(P)) ⧸ L(P)` for any `m ≠ 0`.
2. `fiberMorphOfOver`: fiber morphism `(rmAbelianScheme X₁)|_{η₁} ⟶ (rmAbelianScheme X₂)|_{η₂}`
   induced by a morphism `ψ` over `U`.
3. `fiberMorphOfOver_isAddMonHom`: zero-preserving `fiberMorphOfOver` is automatically `IsAddMonHom`
   by abelian-variety rigidity (`isMonHom_of_one_hom`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  New New.Variety
open scoped Classical MonObj nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section TorsionSpreadAux

variable {F : Type} [Field F] [NumberField F]

private lemma finite_quot_zsmul_int {L : Type*} [AddCommGroup L] [Module.Finite ℤ L]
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
  rw [← map_smul, ← map_sub]; congr 1; ext i; exact (hc i).symm

private lemma moduleFinite_fracIdeal (I : FractionalIdeal (𝓞 F)⁰ F) :
    Module.Finite ℤ (I : Submodule (𝓞 F) F) := by
  let S : Submodule (𝓞 F) F := I
  obtain ⟨a, ha0, ha⟩ := I.2
  have ha_ne : (a : F) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr (nonZeroDivisors.ne_zero ha0)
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

/-- `ℤ`-submodule `(1/m) L(P)` of `Fin 2 → F`. -/
def torsSubmodInt (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (m : ℕ) : Submodule ℤ (Fin 2 → F) where
  carrier := {v | (m : ℤ) • v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)}
  zero_mem' := by
    show (m : ℤ) • (0 : Fin 2 → F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [smul_zero]; exact Submodule.zero_mem _
  add_mem' {a b} ha hb := by
    show (m : ℤ) • (a + b) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [smul_add]; exact Submodule.add_mem _ ha hb
  smul_mem' r {x} hx := by
    show (m : ℤ) • (r • x) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)
    rw [smul_comm]
    exact (polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ |>.smul_mem r hx

/-- Finite quotient `((1/m) L(P)) ⧸ L(P)` indexing `m`-torsion points. -/
abbrev TorsModInt (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (m : ℕ) : Type :=
  torsSubmodInt P₀ m ⧸
    ((polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ).comap
      (torsSubmodInt P₀ m).subtype

theorem finite_torsModInt (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {m : ℕ} (hm : m ≠ 0) :
    Finite (TorsModInt P₀ m) := by
  let I₁ : FractionalIdeal (𝓞 F)⁰ F := 1
  let I₂ : FractionalIdeal (𝓞 F)⁰ F := (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  let S₁ : Submodule (𝓞 F) F := I₁; let S₂ : Submodule (𝓞 F) F := I₂
  have : Module.Finite ℤ S₁ := moduleFinite_fracIdeal I₁
  have : Module.Finite ℤ S₂ := moduleFinite_fracIdeal I₂
  let Λ := (polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ
  let eΛ : Λ ≃ₗ[ℤ] S₁ × S₂ :=
    { toFun := fun u ↦ (⟨u.1 0, (mem_polarizationLattice.mp u.2).1⟩,
        ⟨u.1 1, (mem_polarizationLattice.mp u.2).2⟩)
      invFun := fun p ↦ ⟨![p.1.1, p.2.1], mem_polarizationLattice.mpr ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun u ↦ Subtype.ext <| by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite ℤ Λ := Module.Finite.equiv eΛ.symm
  have : Finite (Λ ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ))) :=
    finite_quot_zsmul_int hm
  let φ : torsSubmodInt P₀ m →ₗ[ℤ] Λ :=
    { toFun := fun u ↦ ⟨(m : ℤ) • u.1, u.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun r u ↦ Subtype.ext (smul_comm _ r u.1) }
  let ψ : TorsModInt P₀ m →ₗ[ℤ] Λ ⧸ LinearMap.range ((m : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ)) :=
    Submodule.liftQ _ ((Submodule.mkQ _).comp φ) fun u hu ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨u.1, hu⟩, rfl⟩
  refine Finite.of_injective ψ fun x y hxy ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hsub : φ (u - v) ∈ LinearMap.range ((m : ℤ) • (LinearMap.id : Λ →ₗ[ℤ] Λ)) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have h0 : ψ (Submodule.Quotient.mk (u - v)) = 0 := by
      rw [Submodule.Quotient.mk_sub, map_sub, sub_eq_zero]; exact hxy
    simpa [ψ] using h0
  obtain ⟨⟨w, hw⟩, hw_eq⟩ := hsub
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hval : u.1 - v.1 = w := by
    have h1 : (m : ℤ) • w = (m : ℤ) • (u.1 - v.1) := congrArg Subtype.val hw_eq
    ext i
    have h2 : (m : F) * w i = (m : F) * (u.1 i - v.1 i) := by
      simpa [zsmul_eq_mul, Pi.smul_apply, Pi.sub_apply] using congrFun h1 i
    exact (mul_left_cancel₀ hmF h2).symm
  exact (Submodule.Quotient.eq _).mpr (show u.1 - v.1 ∈ polarizationLattice _ by rw [hval]; exact hw)

/-- Chosen representative in `Fin 2 → F` of `t : TorsModInt P₀ m`. -/
def torsModRep {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {m : ℕ} (t : TorsModInt P₀ m) : Fin 2 → F :=
  (Submodule.Quotient.mk_surjective _ t).choose.1

theorem torsModRep_sub_mem_iff {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {m : ℕ}
    (t₁ t₂ : TorsModInt P₀ m) :
    torsModRep t₁ - torsModRep t₂ ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
      t₁ = t₂ := by
  have h1 := (Submodule.Quotient.mk_surjective _ t₁).choose_spec
  have h2 := (Submodule.Quotient.mk_surjective _ t₂).choose_spec
  conv_rhs => rw [← h1, ← h2]
  exact (Submodule.Quotient.eq (((polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ).comap
    (torsSubmodInt P₀ m).subtype)).symm

/-- Induced fiber morphism `(rmAbelianScheme X₁)|_{η₁} ⟶ (rmAbelianScheme X₂)|_{η₂}` from a base
morphism `ψ : ((rmAbelianScheme X₁).baseChange p₁).toScheme ⟶ (rmAbelianScheme X₂).toScheme` over `p₂`. -/
def fiberMorphOfOver [NumberField.IsTotallyReal F]
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {U : Scheme.{0}} {p₁ : U ⟶ X₁.U_ab.toScheme} {p₂ : U ⟶ X₂.U_ab.toScheme}
    (ψ : ((rmAbelianScheme X₁).baseChange p₁).toScheme ⟶ (rmAbelianScheme X₂).toScheme)
    (hψ_over : ψ ≫ (rmAbelianScheme X₂).toOver.hom =
      ((rmAbelianScheme X₁).baseChange p₁).toOver.hom ≫ p₂)
    {pt : Spec (.of ℂ) ⟶ U} {η₁ : Spec (.of ℂ) ⟶ X₁.U_ab.toScheme}
    {η₂ : Spec (.of ℂ) ⟶ X₂.U_ab.toScheme}
    (h1 : pt ≫ p₁ = η₁) (h2 : pt ≫ p₂ = η₂) :
    ((rmAbelianScheme X₁).baseChange η₁).toOver ⟶
      ((rmAbelianScheme X₂).baseChange η₂).toOver :=
  let lift₁ : ((rmAbelianScheme X₁).baseChange η₁).toScheme ⟶
      ((rmAbelianScheme X₁).baseChange p₁).toScheme :=
    pullback.lift (BoundaryFrame.bcFst (rmAbelianScheme X₁) η₁)
      (((rmAbelianScheme X₁).baseChange η₁).toOver.hom ≫ pt)
      (by
        rw [Category.assoc, h1]
        exact pullback.condition (f := (rmAbelianScheme X₁).toOver.hom) (g := η₁))
  Over.homMk
    (pullback.lift (lift₁ ≫ ψ) ((rmAbelianScheme X₁).baseChange η₁).toOver.hom
      (by
        rw [Category.assoc, hψ_over, ← Category.assoc,
          show lift₁ ≫ ((rmAbelianScheme X₁).baseChange p₁).toOver.hom =
              ((rmAbelianScheme X₁).baseChange η₁).toOver.hom ≫ pt from pullback.lift_snd _ _ _,
          Category.assoc, h2]))
    (pullback.lift_snd _ _ _)

/-- A zero-preserving `fiberMorphOfOver` over `Spec ℂ` is automatically additive (`IsAddMonHom`)
by rigidity of abelian varieties (`isMonHom_of_one_hom`). -/
theorem fiberMorphOfOver_isAddMonHom [NumberField.IsTotallyReal F]
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {U : Scheme.{0}} {p₁ : U ⟶ X₁.U_ab.toScheme} {p₂ : U ⟶ X₂.U_ab.toScheme}
    (ψ : ((rmAbelianScheme X₁).baseChange p₁).toScheme ⟶ (rmAbelianScheme X₂).toScheme)
    (hψ_over : ψ ≫ (rmAbelianScheme X₂).toOver.hom =
      ((rmAbelianScheme X₁).baseChange p₁).toOver.hom ≫ p₂)
    (hψ_zero : ((rmAbelianScheme X₁).baseChange p₁).zeroSection ≫ ψ =
      p₂ ≫ (rmAbelianScheme X₂).zeroSection)
    {pt : Spec (.of ℂ) ⟶ U} {η₁ : Spec (.of ℂ) ⟶ X₁.U_ab.toScheme}
    {η₂ : Spec (.of ℂ) ⟶ X₂.U_ab.toScheme}
    (h1 : pt ≫ p₁ = η₁) (h2 : pt ≫ p₂ = η₂) :
    letI : New.AddObj ((rmAbelianScheme X₁).baseChange η₁).toOver :=
      New.pullbackAddObj (A := X₁.A_U) η₁
    letI : New.AddObj ((rmAbelianScheme X₂).baseChange η₂).toOver :=
      New.pullbackAddObj (A := X₂.A_U) η₂
    IsAddMonHom (fiberMorphOfOver X₁ X₂ ψ hψ_over h1 h2) := by
  let A₁ := (rmAbelianScheme X₁).baseChange η₁
  let A₂ := (rmAbelianScheme X₂).baseChange η₂
  let : New.AddObj A₁.toOver := New.pullbackAddObj (A := X₁.A_U) η₁
  let : New.AddObj A₂.toOver := New.pullbackAddObj (A := X₂.A_U) η₂
  let grp₁ : GrpObj A₁.toOver :=
    { one := AddMonObj.zero (X := A₁.toOver)
      mul := AddMonObj.add (X := A₁.toOver)
      inv := AddGrpObj.neg (X := A₁.toOver)
      one_mul := AddMonObj.zero_add (X := A₁.toOver)
      mul_one := AddMonObj.add_zero (X := A₁.toOver)
      mul_assoc := AddMonObj.add_assoc (X := A₁.toOver)
      left_inv := AddGrpObj.left_neg (X := A₁.toOver)
      right_inv := AddGrpObj.right_neg (X := A₁.toOver) }
  let grp₂ : GrpObj A₂.toOver :=
    { one := AddMonObj.zero (X := A₂.toOver)
      mul := AddMonObj.add (X := A₂.toOver)
      inv := AddGrpObj.neg (X := A₂.toOver)
      one_mul := AddMonObj.zero_add (X := A₂.toOver)
      mul_one := AddMonObj.add_zero (X := A₂.toOver)
      mul_assoc := AddMonObj.add_assoc (X := A₂.toOver)
      left_inv := AddGrpObj.left_neg (X := A₂.toOver)
      right_inv := AddGrpObj.right_neg (X := A₂.toOver) }
  let φ := fiberMorphOfOver X₁ X₂ ψ hψ_over h1 h2
  have hzero_fst : ∀ {S' T' : Scheme.{0}} (A : AbelianScheme S') (f : T' ⟶ S'),
      (A.baseChange f).zeroSection ≫ BoundaryFrame.bcFst A f = f ≫ A.zeroSection := fun A f ↦
    (congrArg (· ≫ pullback.fst A.toOver.hom f) (AbelianScheme.zeroSection_baseChange A f)).trans
      (pullback.lift_fst _ _ _)
  have hzero_l : A₁.zeroSection ≫ φ.left = A₂.zeroSection := by
    refine BoundaryFrame.bc_hom_ext ?_ ?_
    · have hl_cond : BoundaryFrame.bcFst (rmAbelianScheme X₁) η₁ ≫ (rmAbelianScheme X₁).toOver.hom =
          (A₁.toOver.hom ≫ pt) ≫ p₁ := by rw [Category.assoc, h1]; exact pullback.condition
      let lift₁ : A₁.toScheme ⟶ ((rmAbelianScheme X₁).baseChange p₁).toScheme :=
        pullback.lift (BoundaryFrame.bcFst (rmAbelianScheme X₁) η₁) (A₁.toOver.hom ≫ pt) hl_cond
      have hfst : φ.left ≫ BoundaryFrame.bcFst (rmAbelianScheme X₂) η₂ = lift₁ ≫ ψ :=
        pullback.lift_fst _ _ _
      rw [Category.assoc, hfst, ← Category.assoc]
      have hl : A₁.zeroSection ≫ lift₁ = pt ≫ ((rmAbelianScheme X₁).baseChange p₁).zeroSection := by
        refine BoundaryFrame.bc_hom_ext ?_ ?_
        · rw [Category.assoc, show lift₁ ≫ BoundaryFrame.bcFst (rmAbelianScheme X₁) p₁ =
              BoundaryFrame.bcFst (rmAbelianScheme X₁) η₁ from pullback.lift_fst _ _ _,
            hzero_fst, Category.assoc, hzero_fst, ← Category.assoc, h1]
        · rw [Category.assoc, show lift₁ ≫ BoundaryFrame.bcSnd (rmAbelianScheme X₁) p₁ =
              A₁.toOver.hom ≫ pt from pullback.lift_snd _ _ _,
            ← Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom, Category.id_comp,
            Category.assoc, show ((rmAbelianScheme X₁).baseChange p₁).zeroSection ≫
              BoundaryFrame.bcSnd (rmAbelianScheme X₁) p₁ = 𝟙 _ from
              AbelianScheme.zeroSection_comp_toOver_hom _, Category.comp_id]
      rw [hl, Category.assoc, hψ_zero, ← Category.assoc, h2, hzero_fst]
    · have hsnd : φ.left ≫ BoundaryFrame.bcSnd (rmAbelianScheme X₂) η₂ = A₁.toOver.hom :=
        pullback.lift_snd _ _ _
      rw [Category.assoc, hsnd, AbelianScheme.zeroSection_comp_toOver_hom]
      exact (AbelianScheme.zeroSection_comp_toOver_hom A₂).symm
  have h0_eq : ∀ {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
      {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
      [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
      {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
      (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C) (η₀ : Spec (.of ℂ) ⟶ X.U_ab.toScheme),
      letI : New.AddObj ((rmAbelianScheme X).baseChange η₀).toOver :=
        New.pullbackAddObj (A := X.A_U) η₀
      (AddMonObj.zero (X := ((rmAbelianScheme X).baseChange η₀).toOver)).left =
        ((rmAbelianScheme X).baseChange η₀).zeroSection := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ X η₀
    let : New.AddObj ((Over.pullback η₀).obj X.A_U) := New.pullbackAddObj (A := X.A_U) η₀
    let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) η₀
    refine BoundaryFrame.bc_hom_ext ?_ ?_
    · have h0 : (AddMonObj.zero : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback η₀).obj X.A_U) = 0 := by
        rw [Hom.zero_def, SemiCartesianMonoidalCategory.toUnit_unique
          (SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (.of ℂ))))) (𝟙 _), Category.id_comp]
      have hpt := congrArg Over.Hom.left (by rw [h0, LinearEquiv.map_zero] :
        hbc.pointEquiv (AddMonObj.zero : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback η₀).obj X.A_U) = 0)
      change (AddMonObj.zero (X := (Over.pullback η₀).obj X.A_U)).left ≫
        BoundaryFrame.bcFst (rmAbelianScheme X) η₀ = _ at hpt
      rw [hzero_fst]
      exact hpt.trans (by rw [Hom.zero_def, Over.comp_left]; rfl)
    · rw [show ((rmAbelianScheme X).baseChange η₀).zeroSection ≫
          BoundaryFrame.bcSnd (rmAbelianScheme X) η₀ = 𝟙 _ from
          AbelianScheme.zeroSection_comp_toOver_hom _]
      exact Over.w (AddMonObj.zero (X := (Over.pullback η₀).obj X.A_U))
  have hone : grp₁.one ≫ φ = grp₂.one := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    change (AddMonObj.zero (X := A₁.toOver)).left ≫ φ.left = (AddMonObj.zero (X := A₂.toOver)).left
    rw [h0_eq X₁ η₁, h0_eq X₂ η₂, hzero_l]
  have hmon : IsMonHom φ := by
    have : IsProper A₁.toOver.hom := A₁.isProper
    have : Smooth A₁.toOver.hom := A₁.smooth
    have : GeometricallyConnected A₁.toOver.hom := A₁.geometricallyConnected
    exact isMonHom_of_one_hom φ hone
  exact ⟨hmon.one_hom, hmon.mul_hom⟩

end TorsionSpreadAux

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
