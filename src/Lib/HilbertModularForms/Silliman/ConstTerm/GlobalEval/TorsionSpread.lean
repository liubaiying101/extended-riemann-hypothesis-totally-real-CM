module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TorsionSpreadAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ZeroSectionClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.UniformisationLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext

/-!
# Locally Constant Torsion Spread Across Complex Balls (`GlobalEval/TorsionSpread`)

Proves `torsion_spread_ball`: if a zero-preserving morphism `ψ` over `U` matches
`rmMoebiusMap 1 γ τ₁` on `expMap` at `z₁`, then its induced fiber morphism matches
`rmMoebiusMap 1 γ τ` on `expMap` at EVERY `z ∈ Metric.ball z₁ ε`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits Metric MonoidalCategory NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section TorsionSpread

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Main Torsion-Spread Theorem:** if `ψ` over `U` matches `rmMoebiusMap 1 γ τ₁` at `z₁`, then
its induced fiber morphism matches `rmMoebiusMap 1 γ τ` at EVERY `z ∈ Metric.ball z₁ ε`. -/
theorem torsion_spread_ball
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
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hlat : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) →
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
        polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    {U : Scheme.{0}} {p₁ : U ⟶ X₁.U_ab.toScheme} {p₂ : U ⟶ X₂.U_ab.toScheme}
    (ψ : ((rmAbelianScheme X₁).baseChange p₁).toScheme ⟶ (rmAbelianScheme X₂).toScheme)
    (hψ_over : ψ ≫ (rmAbelianScheme X₂).toOver.hom =
      ((rmAbelianScheme X₁).baseChange p₁).toOver.hom ≫ p₂)
    (hψ_zero : ((rmAbelianScheme X₁).baseChange p₁).zeroSection ≫ ψ =
      p₂ ≫ (rmAbelianScheme X₂).zeroSection)
    {z₁ : InfinitePlace F → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hB_sub : Metric.ball z₁ ε ⊆ halfSpaceSet F)
    (f : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ U))
    (hf_hol : ∀ z ∈ Metric.ball z₁ ε, New.HolomorphicAt f z)
    (hf_p₁ : ∀ z ∈ Metric.ball z₁ ε, f z ≫ p₁ = X₁.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)))
    (hf_p₂ : ∀ z ∈ Metric.ball z₁ ε,
      f z ≫ p₂ = X₂.ηU (γ • fun w ↦ UpperHalfPlane.ofComplex (z w)))
    (h_at_z₁ : ∀ v : RMComplexSpace F,
      let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₁ w)
      (X₁.u τ₁).expMap v ≫
          fiberMorphOfOver X₁ X₂ ψ hψ_over (hf_p₁ z₁ (mem_ball_self hε))
            (hf_p₂ z₁ (mem_ball_self hε)) =
        (X₂.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ v))
    {z : InfinitePlace F → ℂ} (hz : z ∈ Metric.ball z₁ ε) (v : RMComplexSpace F) :
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    (X₁.u τ).expMap v ≫ fiberMorphOfOver X₁ X₂ ψ hψ_over (hf_p₁ z hz) (hf_p₂ z hz) =
      (X₂.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ v) := by
  intro τ
  let B := Metric.ball z₁ ε
  have hz₁B : z₁ ∈ B := mem_ball_self hε
  let τOf : (InfinitePlace F → ℂ) → HilbertHalfSpace F :=
    fun w j ↦ UpperHalfPlane.ofComplex (w j)
  let φ (w : InfinitePlace F → ℂ) (hw : w ∈ B) :
      (Over.pullback (X₁.ηU (τOf w))).obj X₁.A_U ⟶
        (Over.pullback (X₂.ηU (γ • τOf w))).obj X₂.A_U :=
    fiberMorphOfOver X₁ X₂ ψ hψ_over (hf_p₁ w hw) (hf_p₂ w hw)
  have hexp₁_snd (τ' : HilbertHalfSpace F) (x : RMComplexSpace F) :
      ((X₁.u τ').expMap x).left ≫ pullback.snd X₁.A_U.hom (X₁.ηU τ') = 𝟙 (Spec (.of ℂ)) :=
    Over.w ((X₁.u τ').expMap x)
  have hexp₂_snd (τ' : HilbertHalfSpace F) (x : RMComplexSpace F) :
      ((X₂.u τ').expMap x).left ≫ pullback.snd X₂.A_U.hom (X₂.ηU τ') = 𝟙 (Spec (.of ℂ)) :=
    Over.w ((X₂.u τ').expMap x)
  have hexp₂_eq_of_sub (τ' : HilbertHalfSpace F) {v₁ v₂ : Fin 2 → F}
      (h : v₁ - v₂ ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) :
      (X₂.u τ').expMap (rmPeriodMap τ' v₁) = (X₂.u τ').expMap (rmPeriodMap τ' v₂) := by
    let : New.AddObj ((Over.pullback (X₂.ηU τ')).obj X₂.A_U) :=
      New.pullbackAddObj (A := X₂.A_U) (X₂.ηU τ')
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    exact ((X₂.u τ').eq_zero_iff _).mp (by rw [X₂.u_lattice]; exact ⟨_, h, rfl⟩)
  have hG_ex (w : InfinitePlace F → ℂ) (hw : w ∈ B) :
      ∃ G : RMComplexSpace F →L[ℂ] RMComplexSpace F,
        (∀ x : RMComplexSpace F,
          (X₂.u (γ • τOf w)).expMap (G x) = (X₁.u (τOf w)).expMap x ≫ φ w hw) ∧
        (∀ l ∈ (X₁.u (τOf w)).lattice, G l ∈ (X₂.u (γ • τOf w)).lattice) := by
    let add₁ : New.AddObj ((Over.pullback (X₁.ηU (τOf w))).obj X₁.A_U) :=
      New.pullbackAddObj (A := X₁.A_U) (X₁.ηU (τOf w))
    let add₂ : New.AddObj ((Over.pullback (X₂.ηU (γ • τOf w))).obj X₂.A_U) :=
      New.pullbackAddObj (A := X₂.A_U) (X₂.ηU (γ • τOf w))
    have hadd : @IsAdditive _ _ _ add₁ add₂ (φ w hw) :=
      fiberMorphOfOver_isAddMonHom X₁ X₂ ψ hψ_over hψ_zero (hf_p₁ w hw) (hf_p₂ w hw)
    exact @uniformisation_lift_exists _ _ add₁ add₂ _ _ _ _ (X₁.u (τOf w)) (X₂.u (γ • τOf w))
      (φ w hw) hadd
  have htor_eq (u : Fin 2 → F) (hu : u ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F))
      (m : ℕ) (hm : m ≠ 0) :
      let v₀ : Fin 2 → F := (m : F)⁻¹ • u
      (X₁.u (τOf z)).expMap (rmPeriodMap (τOf z) v₀) ≫ φ z hz =
        (X₂.u (γ • τOf z)).expMap (rmMoebiusMap 1 γ (τOf z) (rmPeriodMap (τOf z) v₀)) := by
    intro v₀
    have : Finite (TorsModInt P₂ m) := finite_torsModInt P₂ hm
    have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hrep_sub (w' : Fin 2 → F)
        (hw' : (m : ℤ) • w' ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) :
        w' - torsModRep (Submodule.Quotient.mk ⟨w', hw'⟩ : TorsModInt P₂ m) ∈
          polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      let t : TorsModInt P₂ m := Submodule.Quotient.mk ⟨w', hw'⟩
      have hmk : (Submodule.Quotient.mk ⟨w', hw'⟩ : TorsModInt P₂ m) =
          Submodule.Quotient.mk (Submodule.Quotient.mk_surjective _ t).choose :=
        (Submodule.Quotient.mk_surjective _ t).choose_spec.symm
      exact (Submodule.Quotient.eq (((polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)).restrictScalars ℤ).comap
        (torsSubmodInt P₂ m).subtype)).mp hmk
    have hv₀_m : (m : ℤ) • v₀ = u := by
      ext i; simp only [v₀, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, smul_eq_mul,
        mul_inv_cancel_left₀ hmF]
    have hv₀_img : (m : ℤ) • (v₀ ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← Matrix.smul_vecMul, hv₀_m]; exact hlat u hu
    let t₀ : TorsModInt P₂ m := Submodule.Quotient.mk ⟨v₀ ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F), hv₀_img⟩
    let a₁Raw : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ (rmAbelianScheme X₁).toScheme) := fun w ↦
      ((X₁.u (τOf w)).expMap (rmPeriodMap (τOf w) v₀)).left ≫
        pullback.fst X₁.A_U.hom (X₁.ηU (τOf w))
    let a₁ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ (rmAbelianScheme X₁).toScheme) := fun w ↦
      if w ∈ B then a₁Raw w else a₁Raw z₁
    let f' : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ U) := fun w ↦
      if w ∈ B then f w else f z₁
    have ha₁f : ∀ w, a₁ w ≫ (rmAbelianScheme X₁).toOver.hom = f' w ≫ p₁ := fun w ↦ by
      by_cases hw : w ∈ B
      · simp only [a₁, f', a₁Raw, hw, ↓reduceIte]
        change (((X₁.u (τOf w)).expMap (rmPeriodMap (τOf w) v₀)).left ≫
          pullback.fst X₁.A_U.hom (X₁.ηU (τOf w))) ≫ X₁.A_U.hom = f w ≫ p₁
        rw [Category.assoc, pullback.condition, ← Category.assoc, hexp₁_snd]
        exact (Category.id_comp _).trans (hf_p₁ w hw).symm
      · simp only [a₁, f', a₁Raw, hw, ↓reduceIte]
        change (((X₁.u (τOf z₁)).expMap (rmPeriodMap (τOf z₁) v₀)).left ≫
          pullback.fst X₁.A_U.hom (X₁.ηU (τOf z₁))) ≫ X₁.A_U.hom = f z₁ ≫ p₁
        rw [Category.assoc, pullback.condition, ← Category.assoc, hexp₁_snd]
        exact (Category.id_comp _).trans (hf_p₁ z₁ hz₁B).symm
    let q : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ X₂.A_U.left) := fun w ↦
      (pullback.lift (a₁ w) (f' w) (ha₁f w) : Spec (.of ℂ) ⟶ ((rmAbelianScheme X₁).baseChange p₁).toScheme) ≫ ψ
    have hq_hol : ∀ w ∈ B, New.HolomorphicAt q w := fun w hw ↦ by
      have ha₁_raw_hol : New.HolomorphicAt a₁Raw w := by
        let g₁ : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) × RMComplexSpace F :=
          fun x ↦ (x, rmPeriodMap (τOf x) v₀)
        have hg₁ : AnalyticAt ℂ g₁ w :=
          ((ContinuousLinearMap.id ℂ _).analyticAt w).prod
            (rmPeriodMap_ofHalfSpace_analyticAt v₀ (hB_sub hw))
        have hcomp : a₁Raw = (fun p : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
            atGeneric (X₁.u (τOf p.1)).expMap p.2 ≫
              ((Over.mapPullbackAdj (X₁.ηU (τOf p.1))).counit.app X₁.A_U).left) ∘ g₁ := rfl
        rw [hcomp]
        exact (rmUniformisation_holomorphicAt P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO X₁ (hB_sub hw) _).comp
          (g := g₁) hg₁
      have ha₁_hol : New.HolomorphicAt a₁ w :=
        holomorphicAt_congr ha₁_raw_hol (by
          filter_upwards [isOpen_ball.mem_nhds hw] with x hx; simp only [a₁, B, hx, ↓reduceIte])
      have hf'_hol : New.HolomorphicAt f' w :=
        holomorphicAt_congr (hf_hol w hw) (by
          filter_upwards [isOpen_ball.mem_nhds hw] with x hx; simp only [f', B, hx, ↓reduceIte])
      exact (holomorphicAt_pullback_lift ha₁f ha₁_hol hf'_hol).comp_hom ψ
    let rRaw (t : TorsModInt P₂ m) : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ X₂.A_U.left) :=
      fun w ↦ ((X₂.u (γ • τOf w)).expMap (rmPeriodMap (γ • τOf w) (torsModRep t))).left ≫
        pullback.fst X₂.A_U.hom (X₂.ηU (γ • τOf w))
    let r (t : TorsModInt P₂ m) : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ X₂.A_U.left) :=
      fun w ↦ if w ∈ B then rRaw t w else rRaw t z₁
    have hqr (t : TorsModInt P₂ m) (w : InfinitePlace F → ℂ) :
        q w ≫ X₂.A_U.hom = r t w ≫ X₂.A_U.hom := by
      have hL : q w ≫ X₂.A_U.hom = f' w ≫ p₂ := by
        let lw : Spec (.of ℂ) ⟶ ((rmAbelianScheme X₁).baseChange p₁).toScheme :=
          pullback.lift (a₁ w) (f' w) (ha₁f w)
        change (lw ≫ ψ) ≫ (rmAbelianScheme X₂).toOver.hom = f' w ≫ p₂
        rw [Category.assoc, hψ_over, ← Category.assoc]
        exact congrArg (· ≫ p₂) (pullback.lift_snd (a₁ w) (f' w) (ha₁f w))
      rw [hL]
      by_cases hw : w ∈ B
      · simp only [r, rRaw, f', hw, ↓reduceIte]
        rw [hf_p₂ w hw, Category.assoc, pullback.condition, ← Category.assoc, hexp₂_snd,
          Category.id_comp]
      · simp only [r, rRaw, f', hw, ↓reduceIte]
        rw [hf_p₂ z₁ hz₁B, Category.assoc, pullback.condition, ← Category.assoc, hexp₂_snd,
          Category.id_comp]
    have hr_hol (t : TorsModInt P₂ m) (w : InfinitePlace F → ℂ) (hw : w ∈ B) :
        New.HolomorphicAt (r t) w := by
      let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
        fun x j ↦ ((γ • τOf x) j : ℂ)
      have hmob_mem : mob w ∈ halfSpaceSet F := fun j ↦ ((γ • τOf w) j).im_pos
      have hmob_an : AnalyticAt ℂ mob w := analyticAt_gl2Plus_mobius hγ (hB_sub hw)
      let g₂ : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) × RMComplexSpace F :=
        fun x ↦ (mob x, rmPeriodMap (τOf (mob x)) (torsModRep t))
      have hg₂ : AnalyticAt ℂ g₂ w :=
        hmob_an.prod ((rmPeriodMap_ofHalfSpace_analyticAt (torsModRep t) hmob_mem).comp hmob_an)
      have hr_raw : New.HolomorphicAt (rRaw t) w := by
        have hcomp : rRaw t = (fun p : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
            atGeneric (X₂.u (τOf p.1)).expMap p.2 ≫
              ((Over.mapPullbackAdj (X₂.ηU (τOf p.1))).counit.app X₂.A_U).left) ∘ g₂ := by
          funext x
          have hof : τOf (mob x) = γ • τOf x :=
            funext fun j ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ • τOf x) j).im_pos
          dsimp only [rRaw, g₂, Function.comp_apply]; rw [hof]; rfl
        rw [hcomp]
        exact (rmUniformisation_holomorphicAt P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO X₂ hmob_mem _).comp
          (g := g₂) hg₂
      exact holomorphicAt_congr hr_raw (by
        filter_upwards [isOpen_ball.mem_nhds hw] with x hx; simp only [r, B, hx, ↓reduceIte])
    have : IsProper X₂.A_U.hom := (rmAbelianScheme X₂).isProper
    let Z (t : TorsModInt P₂ m) : Set B := {x : B | q x.1 = r t x.1}
    have hZ_closed (t : TorsModInt P₂ m) : IsClosed (Z t) :=
      isClosed_eq_of_holomorphicAt_separated X₂.A_U.hom (hqr t) hq_hol (hr_hol t)
    have hq_eq_fib (w : InfinitePlace F → ℂ) (hw : w ∈ B) :
        q w = (((X₁.u (τOf w)).expMap (rmPeriodMap (τOf w) v₀) ≫ φ w hw).left) ≫
          pullback.fst X₂.A_U.hom (X₂.ηU (γ • τOf w)) := by
      let lift₁ : ((rmAbelianScheme X₁).baseChange (X₁.ηU (τOf w))).toScheme ⟶
          ((rmAbelianScheme X₁).baseChange p₁).toScheme :=
        pullback.lift (BoundaryFrame.bcFst (rmAbelianScheme X₁) (X₁.ηU (τOf w)))
          (((rmAbelianScheme X₁).baseChange (X₁.ηU (τOf w))).toOver.hom ≫ f w)
          (by rw [Category.assoc, hf_p₁ w hw]; exact pullback.condition)
      have hfst : (φ w hw).left ≫ pullback.fst X₂.A_U.hom (X₂.ηU (γ • τOf w)) = lift₁ ≫ ψ :=
        pullback.lift_fst _ _ _
      rw [Over.comp_left, Category.assoc, hfst]
      let eL : Spec (.of ℂ) ⟶ ((rmAbelianScheme X₁).baseChange (X₁.ηU (τOf w))).toScheme :=
        ((X₁.u (τOf w)).expMap (rmPeriodMap (τOf w) v₀)).left
      change q w = eL ≫ lift₁ ≫ ψ
      rw [← Category.assoc]
      dsimp only [q]
      refine congrArg (· ≫ ψ) (BoundaryFrame.bc_hom_ext ?_ ?_)
      · change pullback.lift (a₁ w) (f' w) (ha₁f w) ≫ pullback.fst _ _ =
          eL ≫ (lift₁ ≫ BoundaryFrame.bcFst (rmAbelianScheme X₁) p₁)
        rw [pullback.lift_fst, show lift₁ ≫ BoundaryFrame.bcFst (rmAbelianScheme X₁) p₁ =
          BoundaryFrame.bcFst (rmAbelianScheme X₁) (X₁.ηU (τOf w)) from pullback.lift_fst _ _ _]
        simp only [a₁, a₁Raw, hw, ↓reduceIte]; rfl
      · change pullback.lift (a₁ w) (f' w) (ha₁f w) ≫ pullback.snd _ _ =
          eL ≫ (lift₁ ≫ BoundaryFrame.bcSnd (rmAbelianScheme X₁) p₁)
        rw [pullback.lift_snd, show lift₁ ≫ BoundaryFrame.bcSnd (rmAbelianScheme X₁) p₁ =
          ((rmAbelianScheme X₁).baseChange (X₁.ηU (τOf w))).toOver.hom ≫ f w from
          pullback.lift_snd _ _ _, ← Category.assoc,
          show eL ≫ ((rmAbelianScheme X₁).baseChange (X₁.ηU (τOf w))).toOver.hom = 𝟙 (Spec (.of ℂ))
            from hexp₁_snd _ _]
        exact (by simp only [f', hw, ↓reduceIte] : f' w = f w).trans (Category.id_comp (f w)).symm
    have hZ_cover (x : B) : ∃ t : TorsModInt P₂ m, x ∈ Z t := by
      obtain ⟨G, hG_exp, hG_lat⟩ := hG_ex x.1 x.2
      have hmul_mem : (m : ℤ) • G (rmPeriodMap (τOf x.1) v₀) ∈ rmLattice P₂ (γ • τOf x.1) := by
        rw [← X₂.u_lattice, ← map_zsmul, ← map_zsmul, hv₀_m]
        exact hG_lat _ (by rw [X₁.u_lattice]; exact ⟨u, hu, rfl⟩)
      obtain ⟨w₂, hw₂, hw₂_eq⟩ := hmul_mem
      let w' : Fin 2 → F := (m : F)⁻¹ • w₂
      have hw'_m : (m : ℤ) • w' ∈ polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1 : (m : ℤ) • w' = w₂ := by
          ext i; simp only [w', Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, smul_eq_mul,
            mul_inv_cancel_left₀ hmF]
        rwa [h1]
      let t : TorsModInt P₂ m := Submodule.Quotient.mk ⟨w', hw'_m⟩
      refine ⟨t, ?_⟩
      change q x.1 = r t x.1
      rw [hq_eq_fib x.1 x.2, ← hG_exp]; simp only [r, rRaw, x.2, ↓reduceIte]
      congr 1; apply congrArg Over.Hom.left
      have hG_eq : G (rmPeriodMap (τOf x.1) v₀) = rmPeriodMap (γ • τOf x.1) w' := by
        apply smul_right_injective (RMComplexSpace F) (Nat.cast_ne_zero.mpr hm : (m : ℂ) ≠ 0)
        dsimp only
        have hL : (m : ℂ) • G (rmPeriodMap (τOf x.1) v₀) = (m : ℤ) • G (rmPeriodMap (τOf x.1) v₀) := by
          ext j; simp [zsmul_eq_mul]
        have hR : (m : ℂ) • rmPeriodMap (γ • τOf x.1) w' = rmPeriodMap (γ • τOf x.1) w₂ := by
          rw [show (m : ℂ) • rmPeriodMap (γ • τOf x.1) w' = (m : ℤ) • rmPeriodMap (γ • τOf x.1) w' by
            ext j; simp [zsmul_eq_mul], ← map_zsmul]
          congr 1; ext i; simp only [w', Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
            smul_eq_mul, mul_inv_cancel_left₀ hmF]
        rw [hL, hR, ← hw₂_eq]
      rw [hG_eq]
      exact hexp₂_eq_of_sub (γ • τOf x.1) (hrep_sub w' hw'_m)
    have hZ_disj {t₁ t₂ : TorsModInt P₂ m} (hne : t₁ ≠ t₂) : Disjoint (Z t₁) (Z t₂) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| (torsModRep_sub_mem_iff t₁ t₂).mp <| by
        have heq : rRaw t₁ x.1 = rRaw t₂ x.1 := by
          have h1 : q x.1 = r t₁ x.1 := hx₁; have h2 : q x.1 = r t₂ x.1 := hx₂
          simpa only [r, x.2, ↓reduceIte] using h1.symm.trans h2
        have hexp : (X₂.u (γ • τOf x.1)).expMap (rmPeriodMap (γ • τOf x.1) (torsModRep t₁)) =
            (X₂.u (γ • τOf x.1)).expMap (rmPeriodMap (γ • τOf x.1) (torsModRep t₂)) :=
          Over.OverMorphism.ext (pullback.hom_ext heq ((hexp₂_snd _ _).trans (hexp₂_snd _ _).symm))
        let : New.AddObj ((Over.pullback (X₂.ηU (γ • τOf x.1))).obj X₂.A_U) :=
          New.pullbackAddObj (A := X₂.A_U) (X₂.ηU (γ • τOf x.1))
        have hmem : rmPeriodMap (γ • τOf x.1) (torsModRep t₁ - torsModRep t₂) ∈
            rmLattice P₂ (γ • τOf x.1) := by
          rw [← X₂.u_lattice, (X₂.u _).eq_zero_iff, map_sub, map_sub, sub_eq_zero]; exact hexp
        obtain ⟨y, hy, hy_eq⟩ := hmem
        rwa [← rmPeriodMap_injective (γ • τOf x.1) hy_eq]
    have hZ_clopen : IsClopen (Z t₀) := by
      refine ⟨hZ_closed t₀, ?_⟩
      rw [← isClosed_compl_iff]
      have hcompl : (Z t₀)ᶜ = ⋃ t ∈ ({t : TorsModInt P₂ m | t ≠ t₀} : Set _), Z t := by
        ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hx; obtain ⟨t, ht⟩ := hZ_cover x
          exact ⟨t, fun hteq ↦ hx (hteq ▸ ht), ht⟩
        · rintro ⟨t, hne, ht⟩ ht0; exact (Set.disjoint_left.mp (hZ_disj hne)) ht ht0
      rw [hcompl]
      exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun t _ ↦ hZ_closed t
    have hz₁_mem : (⟨z₁, hz₁B⟩ : B) ∈ Z t₀ := by
      change q z₁ = r t₀ z₁
      rw [hq_eq_fib z₁ hz₁B, show (X₁.u (τOf z₁)).expMap (rmPeriodMap (τOf z₁) v₀) ≫ φ z₁ hz₁B =
          (X₂.u (γ • τOf z₁)).expMap (rmMoebiusMap 1 γ (τOf z₁) (rmPeriodMap (τOf z₁) v₀)) from
          h_at_z₁ _, rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
      simp only [r, rRaw, hz₁B, ↓reduceIte]
      congr 1; apply congrArg Over.Hom.left
      exact hexp₂_eq_of_sub (γ • τOf z₁) (hrep_sub _ hv₀_img)
    have : PreconnectedSpace B := Subtype.preconnectedSpace (convex_ball z₁ ε).isPreconnected
    have hZ_univ : Z t₀ = Set.univ := hZ_clopen.eq_univ ⟨⟨z₁, hz₁B⟩, hz₁_mem⟩
    have hq_r : q z = r t₀ z := by
      have hm : (⟨z, hz⟩ : B) ∈ Z t₀ := by rw [hZ_univ]; trivial
      exact hm
    rw [hq_eq_fib z hz] at hq_r; simp only [r, rRaw, B, hz, ↓reduceIte] at hq_r
    have hexp_t₀ : (X₁.u (τOf z)).expMap (rmPeriodMap (τOf z) v₀) ≫ φ z hz =
        (X₂.u (γ • τOf z)).expMap (rmPeriodMap (γ • τOf z) (torsModRep t₀)) :=
      Over.OverMorphism.ext (pullback.hom_ext hq_r ((Over.w _).trans (hexp₂_snd _ _).symm))
    rw [hexp_t₀, rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
    exact (hexp₂_eq_of_sub (γ • τOf z) (hrep_sub _ hv₀_img)).symm
  obtain ⟨G, hG_exp, -⟩ := hG_ex z hz
  change (X₁.u (τOf z)).expMap v ≫ φ z hz = (X₂.u (γ • τOf z)).expMap (rmMoebiusMap 1 γ (τOf z) v)
  rw [← hG_exp]; congr 1
  let H : RMComplexSpace F →L[ℂ] RMComplexSpace F := G - rmMoebiusMap 1 γ (τOf z)
  suffices hH : H = 0 by exact sub_eq_zero.mp (congrFun (congrArg DFunLike.coe hH) v)
  have hH_lat : ∀ x ∈ rmLattice P₁ (τOf z), H x = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    let w : RMComplexSpace F := H (rmPeriodMap (τOf z) u)
    have hmem (m : ℕ) (hm : m ≠ 0) : ((m : ℝ)⁻¹) • w ∈ (X₂.u (γ • τOf z)).lattice := by
      have hmC : ((m : ℝ)⁻¹ : ℂ) • w = H (rmPeriodMap (τOf z) ((m : F)⁻¹ • u)) := by
        have hpm : rmPeriodMap (τOf z) ((m : F)⁻¹ • u) = ((m : ℝ)⁻¹ : ℂ) • rmPeriodMap (τOf z) u := by
          ext j; simp [rmPeriodMap, mul_add, mul_assoc]
        rw [hpm, map_smul]
      have hsmul : ((m : ℝ)⁻¹) • w = ((m : ℝ)⁻¹ : ℂ) • w := by ext j; simp
      rw [hsmul, hmC, (X₂.u (γ • τOf z)).eq_zero_iff]
      change (X₂.u (γ • τOf z)).expMap
        (G (rmPeriodMap (τOf z) ((m : F)⁻¹ • u)) -
          rmMoebiusMap 1 γ (τOf z) (rmPeriodMap (τOf z) ((m : F)⁻¹ • u))) = 0
      rw [map_sub, hG_exp, htor_eq u hu m hm, sub_self]
    have hopen : IsOpen ({(0 : (X₂.u (γ • τOf z)).lattice)} : Set (X₂.u (γ • τOf z)).lattice) :=
      isOpen_discrete _
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U₀, hU₀_open, hU₀_pre⟩ := hopen
    have h0U : (0 : RMComplexSpace F) ∈ U₀ := by
      have : (0 : (X₂.u (γ • τOf z)).lattice) ∈ Subtype.val ⁻¹' U₀ := by
        rw [hU₀_pre]; exact Set.mem_singleton 0
      exact this
    have htend : Tendsto (fun m : ℕ ↦ ((m : ℝ)⁻¹) • w) atTop (𝓝 (0 : RMComplexSpace F)) := by
      have h0 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const w
      rwa [zero_smul] at h0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (hU₀_open.mem_nhds h0U))
    have hN1_mem : (⟨((N + 1 : ℕ) : ℝ)⁻¹ • w, hmem (N + 1) (Nat.succ_ne_zero N)⟩ :
        (X₂.u (γ • τOf z)).lattice) ∈ Subtype.val ⁻¹' U₀ := hN (N + 1) (Nat.le_succ N)
    rw [hU₀_pre, Set.mem_singleton_iff] at hN1_mem
    have h0 : (((N + 1 : ℕ) : ℝ)⁻¹) • w = 0 := congrArg Subtype.val hN1_mem
    exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)))
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx_span : x ∈ Submodule.span ℝ (rmLattice P₁ (τOf z) : Set (RMComplexSpace F)) := by
    rw [(rmLattice_isZLattice P₁ (τOf z)).span_top]; trivial
  let H_R : RMComplexSpace F →ₗ[ℝ] RMComplexSpace F := H.toLinearMap.restrictScalars ℝ
  exact (Submodule.span_le (p := LinearMap.ker H_R)).mpr (fun y hy ↦ hH_lat y hy) hx_span

end TorsionSpread

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
