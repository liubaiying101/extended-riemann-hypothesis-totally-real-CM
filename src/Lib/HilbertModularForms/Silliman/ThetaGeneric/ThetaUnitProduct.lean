module

public import Lib.HilbertModularForms.Analytic.Components
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaUnitProductAux
import Lib.HilbertModularForms.Silliman.Theta.ThetaUnitProduct
import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesLimit
import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesTransform
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `U⁺ / U²` Coset Product and Global Theta Modular Form for `ThetaLatticeData`

Defines `thetaUnscaled D P cl`, `thetaScaled D P cl`, and `thetaForm D P`, proves
`Gamma P 1 cl`-invariance, holomorphy, and cusp boundedness for all `γ ∈ GL₂⁺(F)`, and assembles
`thetaForm D P ∈ ModularForms (thetaWeight D) (K1 1)`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn UPlusQuot toFUnit cosetRep mk_cosetRep
  diag_toFUnit_mem_GL2Plus diagEmbSL)

section ThetaProduct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma slash_prod_weight {ι : Type*} (s : Finset ι) (k : ι → ℤ) (γ : GL (Fin 2) F)
    (f : ι → HilbertHalfSpace F → ℂ) :
    slash (∑ i ∈ s, k i) γ (fun z ↦ ∏ i ∈ s, f i z) =
      fun z ↦ ∏ i ∈ s, slash (k i) γ (f i) z := by
  induction s using Finset.induction_on with
  | empty => ext z; simp [slash, automorphyFactor, detNormFactor]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [slash_add_weight (k a) (∑ i ∈ s, k i) γ (f a) (fun z ↦ ∏ i ∈ s, f i z), ih]

/-- Unscaled `U⁺ / U²` coset product of `thetaTwist D P cl`. -/
def thetaUnscaled {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) : ℂ :=
  ∏ g : UPlusQuot F, thetaTwist D P cl (cosetRep g) z

/-- Properly normalized classical theta product on polarization component `cl`. -/
def thetaScaled {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) : HilbertHalfSpace F → ℂ :=
  ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
    ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) • thetaUnscaled D P cl

theorem thetaScaled_slash_gamma {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 1 cl) :
    slash (thetaWeight D) γ (thetaScaled D P cl) = thetaScaled D P cl := by
  have hun : slash (thetaWeight D) γ (thetaUnscaled D P cl) = thetaUnscaled D P cl := by
    have hk : thetaWeight D = ∑ _g : UPlusQuot F, (m : ℤ) := by
      rw [thetaWeight, Nat.card_eq_fintype_card]; simp [mul_comm]
    rw [hk, show thetaUnscaled D P cl =
        fun z ↦ ∏ g : UPlusQuot F, thetaTwist D P cl (cosetRep g) z from rfl,
      slash_prod_weight]
    ext z
    obtain ⟨hγGL, _, _, _, _, _, u₀, hu₀⟩ := (mem_Gamma_iff P 1 cl).mp hγ
    have hu₀_tp : u₀ ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
      rw [NumberField.mem_totallyPositiveIntegerUnits]
      rw [mem_GL2Plus_iff] at hγGL; rwa [← hu₀] at hγGL
    let u : NumberField.totallyPositiveIntegerUnits (K := F) := ⟨u₀, hu₀_tp⟩
    have hu : toFUnit u = γ.det := hu₀
    have hact : ∀ g : UPlusQuot F,
        slash (m : ℤ) γ (thetaTwist D P cl (cosetRep g)) z =
          thetaTwist D P cl (cosetRep (QuotientGroup.mk u * g)) z := fun g ↦ by
      rw [thetaTwist_slash_gamma D P cl hγ hu (cosetRep g)]
      refine congrFun (thetaTwist_eq_of_mk_eq D P cl ?_) z
      rw [QuotientGroup.mk_mul, mk_cosetRep, mk_cosetRep, mul_comm]
    simp_rw [hact]
    exact Fintype.prod_equiv (Equiv.mulLeft (QuotientGroup.mk u)) _ _ fun _ ↦ rfl
  ext z
  have hsc : slash (thetaWeight D) γ (thetaScaled D P cl) z =
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) * slash (thetaWeight D) γ (thetaUnscaled D P cl) z := by
    simp [thetaScaled, slash]; ring
  rw [hsc, hun]; rfl

theorem thetaScaled_isHolomorphic {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) :
    IsHolomorphic (thetaScaled D P cl) := by
  refine IsHolomorphic.smul _ ?_
  have hprod : ∀ s : Finset (UPlusQuot F),
      IsHolomorphic (fun z ↦ ∏ g ∈ s, thetaTwist D P cl (cosetRep g) z) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using isHolomorphic_const (1 : ℂ)
    | @insert g s hg ih =>
      simp_rw [Finset.prod_insert hg]
      exact IsHolomorphic.mul ((isHolomorphic_thetaAdelic D
        (L_adelic_indicator_mem_TestFn D (P.t cl))).slash (m : ℤ)
          (diag_toFUnit_mem_GL2Plus (cosetRep g))) ih
  exact hprod Finset.univ

theorem thetaScaled_bounded {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    slash (thetaWeight D) γ (thetaScaled D P cl) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  have hfac_bdd : ∀ g : UPlusQuot F,
      slash (m : ℤ) γ (thetaTwist D P cl (cosetRep g)) =O[atImInfty] fun _ ↦ (1 : ℂ) := fun g ↦ by
    let γ₁ : GL (Fin 2) F := diagGLF (toFUnit (cosetRep g)) 1 * γ
    have hγ₁ : γ₁ ∈ GL2Plus F := mul_mem (diag_toFUnit_mem_GL2Plus (cosetRep g)) hγ
    let d : Fˣ := γ₁.det
    have hd_pos : NumberField.IsTotallyPositive (d : F) := mem_GL2Plus_iff.mp hγ₁
    let dGL : GL (Fin 2) F := diagGLF d 1
    have hdGL_mem : dGL ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff]
      simpa [dGL, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two] using hd_pos
    let sGL : GL (Fin 2) F := γ₁ * dGL⁻¹
    have hs_det : sGL.1.det = 1 := by
      have h1 : sGL.det = 1 := by
        simp [sGL, dGL, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, d]
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1
    let s : Matrix.SpecialLinearGroup (Fin 2) F := ⟨sGL.1, hs_det⟩
    have hsGL_eq : (s : GL (Fin 2) F) = sGL := Units.ext rfl
    have hs_mem : (s : GL (Fin 2) F) ∈ GL2Plus F := sl_mem_GL2Plus' s
    have hγ₁_eq : γ₁ = (s : GL (Fin 2) F) * dGL := by rw [hsGL_eq]; simp [sGL]
    let Ψ := weilFinite D (diagEmbSL s)
      ((L_adelic D (P.t cl) : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
    have hΨ : Ψ ∈ TestFn F (m + m) :=
      weilFinite_mem_TestFn D _ (L_adelic_indicator_mem_TestFn D (P.t cl))
    have hslash_eq : slash (m : ℤ) γ (thetaTwist D P cl (cosetRep g)) =
        slash (m : ℤ) dGL (thetaAdelic D Ψ) := by
      rw [thetaTwist, ← slash_mul (m : ℤ) (diag_toFUnit_mem_GL2Plus (cosetRep g)) hγ]
      change slash (m : ℤ) γ₁ (thetaComponent D P cl) = _
      rw [hγ₁_eq, slash_mul (m : ℤ) hs_mem hdGL_mem, thetaComponent,
        slash_m_thetaAdelic D (L_adelic_indicator_mem_TestFn D (P.t cl)) s]
    have htend_smul : Tendsto (fun z : HilbertHalfSpace F ↦ dGL • z) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]
      intro w
      have hpos_w : 0 < realEmb w (d : F) :=
        NumberField.isTotallyPositive_iff.mp hd_pos w (IsTotallyReal.isReal w)
      have him : ∀ z : HilbertHalfSpace F, ((dGL • z) w).im = realEmb w (d : F) * (z w).im := by
        intro z
        change ((toGLReal w dGL • z w : UpperHalfPlane) : ℂ).im = _
        rw [UpperHalfPlane.coe_smul_of_det_pos]
        · rw [UpperHalfPlane.num, UpperHalfPlane.denom]
          change (((realEmb w (dGL.1 0 0) : ℂ) * (z w : ℂ) + (realEmb w (dGL.1 0 1) : ℂ)) /
            ((realEmb w (dGL.1 1 0) : ℂ) * (z w : ℂ) + (realEmb w (dGL.1 1 1) : ℂ))).im = _
          simp [dGL, diagGLF, Complex.mul_im]
        · change 0 < ((realEmb w).mapMatrix dGL.1).det
          rw [← RingHom.map_det]; simpa [dGL, diagGLF] using hpos_w
      have ht_w : Tendsto (fun z : HilbertHalfSpace F ↦ (z w).im) atImInfty Filter.atTop :=
        (Filter.tendsto_pi.mp (Filter.tendsto_id
          (x := Filter.pi fun _ : InfinitePlace F ↦ (Filter.atTop : Filter ℝ))) w).comp
          Filter.tendsto_comap
      change Tendsto (fun z : HilbertHalfSpace F ↦ (toGLReal w dGL • z w).im)
          atImInfty Filter.atTop
      simp_rw [show ∀ z : HilbertHalfSpace F,
          (toGLReal w dGL • z w).im = realEmb w (d : F) * (z w).im from him]
      exact Filter.Tendsto.const_mul_atTop hpos_w ht_w
    have hc : slash (m : ℤ) dGL (thetaAdelic D Ψ) =
        fun z ↦ detNormFactor (m : ℤ) dGL * thetaAdelic D Ψ (dGL • z) := by
      ext z
      have hdenom (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w dGL) (z w) = 1 := by
        simp [UpperHalfPlane.denom, toGLReal, dGL, diagGLF, TauCeti.diagGL_apply]
      simp [slash, automorphyFactor, hdenom]
    rw [hslash_eq, hc]
    exact (((tendsto_atImInfty_thetaAdelic D hΨ).comp htend_smul).const_mul _).isBigO_one ℂ
  have hk : thetaWeight D = ∑ _g : UPlusQuot F, (m : ℤ) := by
    rw [thetaWeight, Nat.card_eq_fintype_card]; simp [mul_comm]
  have hsc : slash (thetaWeight D) γ (thetaScaled D P cl) =
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) • slash (thetaWeight D) γ (thetaUnscaled D P cl) := by
    ext z; simp [thetaScaled, slash]; ring
  rw [hsc]
  refine Asymptotics.IsBigO.const_smul_left ?_ _
  rw [hk, show thetaUnscaled D P cl =
      fun z ↦ ∏ g : UPlusQuot F, thetaTwist D P cl (cosetRep g) z from rfl,
    slash_prod_weight]
  have hprod : ∀ s : Finset (UPlusQuot F),
      (fun z ↦ ∏ g ∈ s, slash (m : ℤ) γ (thetaTwist D P cl (cosetRep g)) z) =O[atImInfty]
        fun _ ↦ (1 : ℂ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [Asymptotics.isBigO_refl]
    | @insert g s hg ih => simp_rw [Finset.prod_insert hg]; simpa using (hfac_bdd g).mul ih
  exact hprod Finset.univ

/-- Global adelic theta modular form `Θ_{D,P} ∈ M_{k₀}(K₁(1))`. -/
def thetaForm {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F) : AdelicFn F :=
  ofComponents P (thetaWeight D) 1 (thetaScaled D P)

theorem thetaForm_mem_ModularForms {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F) :
    thetaForm D P ∈ ModularForms (thetaWeight D) (K1 (1 : (Ideal (𝓞 F))⁰)) :=
  ofComponents_mem_ModularForms P (thetaScaled_slash_gamma D P)
    (thetaScaled_isHolomorphic D P) (fun cl _ hγ ↦ thetaScaled_bounded D P cl hγ)

theorem component_thetaForm {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) :
    component P cl (thetaForm D P) = thetaScaled D P cl :=
  component_ofComponents P (thetaScaled_slash_gamma D P) cl

end ThetaProduct

end Lib.HilbertModularForms.Silliman.ThetaGeneric
