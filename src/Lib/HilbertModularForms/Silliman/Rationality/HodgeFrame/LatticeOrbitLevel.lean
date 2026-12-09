module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Silliman.Rationality.RMLatticeOrbit
import Mathlib.Tactic.Lemma

/-!
# Congruence Level-`K` Orbit Matrix from Uniformisation (`LatticeOrbitLevel`)

Extracts the `ℂ`-linear equivalence `Φ` between transported uniformisations when
`X.ηU τ₁ = X.ηU τ₂`, proves that `Φ` preserves `rmLattice (P.t cl)` and torsion points `X.σ`,
and extracts `γ_Φ ∈ GammaPrincipal P (natIdeal F hK) cl` (`K = r * r * n`) with
`γ_Φ • τ₂ = τ₁` and `Φ(1)_w = UpperHalfPlane.denom (toGLReal w γ_Φ) (τ₂ w)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
  New.Variety TauCeti TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Transport a `Uniformisation` along an equality `η₁ = η₂` of base points. -/
def transportUniformisation {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ S} (hη : η₁ = η₂)
    (u : Uniformisation ((Over.pullback η₁).obj A) (RMComplexSpace F)) :
    Uniformisation ((Over.pullback η₂).obj A) (RMComplexSpace F) :=
  hη ▸ u

omit [IsTotallyReal F] in
private lemma transportUniformisation_lattice {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ S} (hη : η₁ = η₂)
    (u : Uniformisation ((Over.pullback η₁).obj A) (RMComplexSpace F)) :
    (transportUniformisation hη u).lattice = u.lattice := by
  subst hη; rfl

lemma transportUniformisation_smul {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] [ModuleObj (𝓞 F) A] {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ S}
    (hη : η₁ = η₂) (u : Uniformisation ((Over.pullback η₁).obj A) (RMComplexSpace F))
    (hs : ∀ (d : 𝓞 F) (z : RMComplexSpace F), u.expMap (rmIntAction d z) = d • u.expMap z)
    (d : 𝓞 F) (z : RMComplexSpace F) :
    (transportUniformisation hη u).expMap (rmIntAction d z) =
      d • (transportUniformisation hη u).expMap z := by
  subst hη; exact hs d z

omit [IsTotallyReal F] in
private lemma transportUniformisation_σ_at {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] [ModuleObj (𝓞 F) A]
    {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ S} (hη : η₁ = η₂)
    (u₁ : Uniformisation ((Over.pullback η₁).obj A) (RMComplexSpace F))
    (u₂ : Uniformisation ((Over.pullback η₂).obj A) (RMComplexSpace F))
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z, (transportUniformisation hη u₁).expMap z = u₂.expMap (Φ z))
    (σ : 𝟙_ (Over S) ⟶ A) (x₁ x₂ : RMComplexSpace F)
    (h₁ : toUnit (Over.mk η₁) ≫ σ =
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) η₁).pointEquiv (u₁.expMap x₁))
    (h₂ : toUnit (Over.mk η₂) ≫ σ =
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) η₂).pointEquiv (u₂.expMap x₂)) :
    Φ x₁ - x₂ ∈ u₂.lattice := by
  subst hη
  have h1' : toUnit (Over.mk η₁) ≫ σ =
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) η₁).pointEquiv (u₂.expMap (Φ x₁)) := by
    rw [← hΦ x₁]; exact h₁
  have hpt : u₂.expMap (Φ x₁) = u₂.expMap x₂ :=
    (isGroupBaseChange_counit (O := 𝓞 F) (A := A) η₁).pointEquiv.injective (h1'.symm.trans h₂)
  rw [u₂.eq_zero_iff, map_sub, hpt, sub_self]

/-- Two uniformisations `u₁, u₂` of the same fibre differ by `Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F`
with `u₁.expMap z = u₂.expMap (Φ z)`. -/
lemma uniformisation_pair_with_expMap {S : Scheme.{0}} {A : Over S}
    [New.IsAbelianScheme A] [ModuleObj (𝓞 F) A] {η : Spec (CommRingCat.of ℂ) ⟶ S}
    (u₁ u₂ : Uniformisation ((Over.pullback η).obj A) (RMComplexSpace F))
    (hs₁ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), u₁.expMap (rmIntAction d z) = d • u₁.expMap z)
    (hs₂ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), u₂.expMap (rmIntAction d z) = d • u₂.expMap z) :
    ∃ Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F,
      (∀ z, u₁.expMap z = u₂.expMap (Φ z)) ∧
      (∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z)) ∧
      (∀ z, z ∈ u₁.lattice → Φ z ∈ u₂.lattice) ∧
      (∀ z, z ∈ u₂.lattice → Φ.symm z ∈ u₁.lattice) := by
  obtain ⟨Fm, hF⟩ := u₂.universal u₁.expMap (u₁.immersive 0).1
  obtain ⟨Gm, hG⟩ := u₁.universal u₂.expMap (u₂.immersive 0).1
  have hGF : Gm.comp Fm = ContinuousLinearMap.id ℂ (RMComplexSpace F) :=
    u₁.linear_ext fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, hG, hF, ContinuousLinearMap.id_apply]
  have hFG : Fm.comp Gm = ContinuousLinearMap.id ℂ (RMComplexSpace F) :=
    u₂.linear_ext fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, hF, hG, ContinuousLinearMap.id_apply]
  let Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F :=
    ContinuousLinearEquiv.ofContinuousLinearMap Fm Gm hFG hGF
  refine ⟨Φ, fun z ↦ (hF z).symm, fun d z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hcomm : Fm.comp (rmIntAction d) = (rmIntAction d).comp Fm :=
      u₂.linear_ext fun y ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hF, hs₁, hs₂, hF]
    exact congrArg (fun T : RMComplexSpace F →L[ℂ] RMComplexSpace F ↦ T z) hcomm
  · rw [u₂.eq_zero_iff]; change u₂.expMap (Fm z) = 0; rw [hF]; exact (u₁.eq_zero_iff z).mp hz
  · rw [u₁.eq_zero_iff]; change u₁.expMap (Gm z) = 0; rw [hG]; exact (u₂.eq_zero_iff z).mp hz

/-- If `X.ηU τ₁ = X.ηU τ₂`, extract `Φ` matching `(transportUniformisation hη (X.u τ₁)).expMap`
and `(X.u τ₂).expMap`, commuting with `𝓞 F`, preserving `rmLattice (P.t cl)`, and matching `X.σ`. -/
theorem exists_equiv_of_transported_uniformisation (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ}
    {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) {τ₁ τ₂ : HilbertHalfSpace F}
    (hη : X.ηU τ₁ = X.ηU τ₂) :
    ∃ Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F,
      (∀ z, (transportUniformisation hη (X.u τ₁)).expMap z = (X.u τ₂).expMap (Φ z)) ∧
      (∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z)) ∧
      (∀ z, z ∈ rmLattice (P.t cl) τ₁ → Φ z ∈ rmLattice (P.t cl) τ₂) ∧
      (∀ z, z ∈ rmLattice (P.t cl) τ₂ → Φ.symm z ∈ rmLattice (P.t cl) τ₁) ∧
      (∀ ω : RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)),
        Φ (rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ₁ ω) -
          rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ₂ ω ∈ rmLattice (P.t cl) τ₂) := by
  obtain ⟨Φ, hΦ, hd, hl, hl'⟩ := uniformisation_pair_with_expMap
    (transportUniformisation hη (X.u τ₁)) (X.u τ₂)
    (transportUniformisation_smul hη (X.u τ₁) (X.u_smul τ₁)) (X.u_smul τ₂)
  rw [transportUniformisation_lattice hη (X.u τ₁), X.u_lattice τ₁, X.u_lattice τ₂] at hl hl'
  refine ⟨Φ, hΦ, hd, hl, hl', fun ω ↦ ?_⟩
  rw [← X.u_lattice τ₂]
  exact transportUniformisation_σ_at hη (X.u τ₁) (X.u τ₂) Φ hΦ (X.σ ω) _ _
    (X.σ_at ω τ₁) (X.σ_at ω τ₂)

private lemma rmLevelLift_sub_periodMap_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (M : ℕ)
    (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e M) {x₀ x₁ : F}
    (hx₀ : x₀ ∈ rmDualIdeal0 P e M) (hq₀ : ω.1 = Submodule.Quotient.mk ⟨x₀, hx₀⟩)
    (hx₁ : x₁ ∈ rmDualIdeal1 e M) (hq₁ : ω.2 = Submodule.Quotient.mk ⟨x₁, hx₁⟩) :
    rmPeriodMap τ ![x₀, x₁] - rmLevelLift P e M τ ω ∈ rmLattice P τ := by
  classical
  let y₀ : F := if ω.1 = 0 then 0 else rmThetaLift P e M ω.1
  let y₁ : F := if ω.2 = 0 then 0 else rmDualLift1 P e M ω.2
  have hl₀ : rmThetaLift P e M ω.1 - y₀ ∈ rmLatIdeal0 (F := F) := by
    dsimp only [y₀]; split_ifs with h
    · simpa [h] using rmThetaLift_zero_mem_lat P e M
    · simp
  have hl₁ : rmDualLift1 P e M ω.2 - y₁ ∈ rmLatIdeal1 P := by
    dsimp only [y₁]; split_ifs with h
    · simpa [h] using (show rmDualLift1 P e M (0 : RMDualIndex1 P e M) ∈ rmLatIdeal1 P from
        (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e M))).mp
          (Quotient.out_eq (0 : RMDualIndex1 P e M)))
    · simp
  have h₀ : x₀ - y₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hq : x₀ - rmThetaLift P e M ω.1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (Submodule.Quotient.eq ((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e M))).mp
        (hq₀.symm.trans (Quotient.out_eq ω.1).symm)
    rw [show x₀ - y₀ = (x₀ - rmThetaLift P e M ω.1) + (rmThetaLift P e M ω.1 - y₀) by ring]
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hq hl₀
  have h₁ : x₁ - y₁ ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal P :
      FractionalIdeal (𝓞 F)⁰ F) := by
    have hq : x₁ - rmDualLift1 P e M ω.2 ∈
        (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) :=
      (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e M))).mp
        (hq₁.symm.trans (Quotient.out_eq ω.2).symm)
    rw [show x₁ - y₁ = (x₁ - rmDualLift1 P e M ω.2) + (rmDualLift1 P e M ω.2 - y₁) by ring]
    exact ((TauCeti.HilbertModular.polarizationCoordinateIdeal P :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hq hl₁
  have hper : rmPeriodMap τ ![x₀, x₁] - rmLevelLift P e M τ ω =
      rmPeriodMap τ ![x₀ - y₀, x₁ - y₁] := by
    rw [rmLevelLift, ← map_sub]; congr 1; ext j; fin_cases j <;> rfl
  rw [hper]
  exact ⟨![x₀ - y₀, x₁ - y₁], TauCeti.HilbertModular.mem_polarizationLattice.mpr
    ⟨h₀, (TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P) ▸ h₁⟩, rfl⟩

/-- Extract `γ_Φ ∈ GammaPrincipal P (natIdeal F hK) cl` (`K = r * r * n`) with `γ_Φ • τ₂ = τ₁`
and `Φ(1)_w = UpperHalfPlane.denom (toGLReal w γ_Φ) (τ₂ w)`. -/
theorem exists_gammaPrincipal_level_with_denom (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ}
    (_hn : Odd n) (_hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    (hK : r * r * n ≠ 0) {τ₁ τ₂ : HilbertHalfSpace F}
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ (d : 𝓞 F) (z : RMComplexSpace F), Φ (rmIntAction d z) = rmIntAction d (Φ z))
    (hl : ∀ z, z ∈ rmLattice (P.t cl) τ₁ → Φ z ∈ rmLattice (P.t cl) τ₂)
    (hl' : ∀ z, z ∈ rmLattice (P.t cl) τ₂ → Φ.symm z ∈ rmLattice (P.t cl) τ₁)
    (htor : ∀ ω : RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)),
      Φ (rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ₁ ω) -
        rmLevelLift (P.t cl) e (r ^ i * (r * r * n)) τ₂ ω ∈ rmLattice (P.t cl) τ₂) :
    ∃ γ_Φ ∈ GammaPrincipal P (natIdeal F hK) cl,
      γ_Φ • τ₂ = τ₁ ∧
      ∀ w : InfinitePlace F, Φ (fun _ ↦ 1) w = UpperHalfPlane.denom (toGLReal w γ_Φ) (τ₂ w) := by
  set K : ℕ := r * r * n
  set M₀ : ℕ := r ^ i * K
  have hM₀ : M₀ ≠ 0 := mul_ne_zero (pow_ne_zero i (by omega)) hK
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  set 𝔟 : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)
  have h𝔟_eq : 𝔟 = ((P.t cl : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      FractionalIdeal.dual ℤ ℚ 1 := by
    rw [show 𝔟 = (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) from rfl,
      periodIdeal, coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
      inv_one, mul_one]
  have h𝔟_ne : 𝔟 ≠ 0 := by
    rw [h𝔟_eq]; exact mul_ne_zero (inv_ne_zero (P.t cl).ne_zero)
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  have hΦ' (d : 𝓞 F) (z : RMComplexSpace F) :
      Φ.symm (rmIntAction d z) = rmIntAction d (Φ.symm z) :=
    Φ.injective (by rw [Φ.apply_symm_apply, hΦ, Φ.apply_symm_apply])
  obtain ⟨a, b, c, d, ha, hb, hc, hd, h⟩ :=
    exists_matrix_of_lattice_map (P.t cl) (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ hl
  obtain ⟨a', b', c', d', ha', hb', hc', hd', h'⟩ :=
    exists_matrix_of_lattice_map (P.t cl) (Φ.symm : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ' hl'
  simp only [ContinuousLinearEquiv.coe_coe] at h h'
  rw [← h𝔟_eq] at hb hc hb' hc'
  have hmul (w : InfinitePlace F) : Φ (fun _ ↦ 1) w * Φ.symm (fun _ ↦ 1) w = 1 := by
    have h1 := apply_eq_mul_of_comm_rmIntAction (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ
      (Φ.symm (fun _ ↦ 1)) w
    rw [ContinuousLinearEquiv.coe_coe, Φ.apply_symm_apply] at h1
    exact h1.symm
  have hE1 : ![c' * a + d' * c, c' * b + d' * d] = ![(0 : F), 1] := by
    refine rmPeriodMap_injective τ₂ (funext fun w ↦ ?_)
    rw [rmPeriodMap_apply, rmPeriodMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_zero, map_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
      zero_add]
    linear_combination -(realEmb w c' : ℂ) * (h w).1 - (realEmb w d' : ℂ) * (h w).2 -
      Φ (fun _ ↦ 1) w * (h' w).2 + hmul w
  have hE2 : ![a' * a + b' * c, a' * b + b' * d] = ![(1 : F), 0] := by
    refine rmPeriodMap_injective τ₂ (funext fun w ↦ ?_)
    rw [rmPeriodMap_apply, rmPeriodMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_zero, map_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_one, one_mul,
      add_zero]
    linear_combination -(realEmb w a' : ℂ) * (h w).1 - (realEmb w b' : ℂ) * (h w).2 -
      Φ (fun _ ↦ 1) w * (h' w).1 + (τ₂ w : ℂ) * hmul w
  have h3 : c' * a + d' * c = 0 := by simpa using congrFun hE1 0
  have h4 : c' * b + d' * d = 1 := by simpa using congrFun hE1 1
  have h1 : a' * a + b' * c = 1 := by simpa using congrFun hE2 0
  have h2 : a' * b + b' * d = 0 := by simpa using congrFun hE2 1
  have hdet : (a' * d' - b' * c') * (a * d - b * c) = 1 := by
    linear_combination (c' * b + d' * d) * h1 + h4 - (c' * a + d' * c) * h2
  have hint {x y z w : F} (hx : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) (hy : y ∈ 𝔟)
      (hz : z ∈ 𝔟⁻¹) (hw : w ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      x * w - y * z ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hxw : x * w ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa using FractionalIdeal.mul_mem_mul hx hw
    have hyz : y * z ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have := FractionalIdeal.mul_mem_mul hy hz; rwa [mul_inv_cancel₀ h𝔟_ne] at this
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hxw hyz
  obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hint ha hb hc hd)
  obtain ⟨x', hx'⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hint ha' hb' hc' hd')
  have hxx' : x' * x = 1 := IsFractionRing.injective (𝓞 F) F (by rw [map_mul, hx, hx', hdet, map_one])
  let u : (𝓞 F)ˣ := ⟨x, x', by rw [mul_comm]; exact hxx', hxx'⟩
  have hD_ne : a * d - b * c ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  have hlam_ne (w : InfinitePlace F) : Φ (fun _ ↦ 1) w ≠ 0 := left_ne_zero_of_mul_eq_one (hmul w)
  have hpos (w : InfinitePlace F) : 0 < realEmb w (a * d - b * c) := by
    have him₁ := (τ₁ w).im_pos; have him₂ := (τ₂ w).im_pos
    have hns : 0 < Complex.normSq (Φ (fun _ ↦ 1) w) := Complex.normSq_pos.mpr (hlam_ne w)
    have key : (((τ₁ w : ℂ)) * Φ (fun _ ↦ 1) w * (starRingEnd ℂ) (Φ (fun _ ↦ 1) w)).im =
        (τ₁ w).im * Complex.normSq (Φ (fun _ ↦ 1) w) := by
      rw [mul_assoc, Complex.mul_conj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, UpperHalfPlane.coe_im]
    have key2 : (((τ₁ w : ℂ)) * Φ (fun _ ↦ 1) w * (starRingEnd ℂ) (Φ (fun _ ↦ 1) w)).im =
        realEmb w (a * d - b * c) * (τ₂ w).im := by
      rw [mul_comm (τ₁ w : ℂ), (h w).1]; conv_lhs => rw [(h w).2]
      simp only [map_add, map_mul, map_sub, Complex.conj_ofReal, Complex.add_im, Complex.mul_im,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
      ring
    exact (mul_pos_iff_of_pos_right him₂).mp (by rw [← key2, key]; exact mul_pos him₁ hns)
  let γ_Φ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d]
    (by rw [Matrix.det_fin_two_of]; exact hD_ne)
  have hγ_det : (γ_Φ.det : F) = a * d - b * c := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]; exact Matrix.det_fin_two_of a b c d
  have hγ_pos : γ_Φ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, hγ_det]; exact isTotallyPositive_iff.mpr fun w _ ↦ hpos w
  have hK0 : (K : F) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hdiff_lat {x₀ x₁ : F} (hx₀ : x₀ ∈ rmDualIdeal0 (P.t cl) e M₀)
      (hx₁ : x₁ ∈ rmDualIdeal1 e M₀) :
      Φ (rmPeriodMap τ₁ ![x₀, x₁]) - rmPeriodMap τ₂ ![x₀, x₁] ∈ rmLattice (P.t cl) τ₂ := by
    let ω : RMLevelIndex (P.t cl) e M₀ :=
      (Submodule.Quotient.mk ⟨x₀, hx₀⟩, Submodule.Quotient.mk ⟨x₁, hx₁⟩)
    have h₁ := hl _ (rmLevelLift_sub_periodMap_mem (P.t cl) e M₀ τ₁ ω hx₀ rfl hx₁ rfl)
    have h₂ := htor ω
    have h₃ := rmLevelLift_sub_periodMap_mem (P.t cl) e M₀ τ₂ ω hx₀ rfl hx₁ rfl
    have heq : Φ (rmPeriodMap τ₁ ![x₀, x₁]) - rmPeriodMap τ₂ ![x₀, x₁] =
        Φ (rmPeriodMap τ₁ ![x₀, x₁] - rmLevelLift (P.t cl) e M₀ τ₁ ω) +
          (Φ (rmLevelLift (P.t cl) e M₀ τ₁ ω) - rmLevelLift (P.t cl) e M₀ τ₂ ω) -
          (rmPeriodMap τ₂ ![x₀, x₁] - rmLevelLift (P.t cl) e M₀ τ₂ ω) := by
      rw [map_sub]; abel
    rw [heq]
    exact (rmLattice (P.t cl) τ₂).sub_mem ((rmLattice (P.t cl) τ₂).add_mem h₁ h₂) h₃
  have hri0 : ((r ^ i : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero i (by omega))
  have hx0_mem : (1 : F) / K ∈ rmDualIdeal0 (P.t cl) e M₀ := by
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    have hmulP : ((r ^ i : ℕ) : F) * e ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show ((r ^ i : ℕ) : F) * e = ((r ^ i : ℕ) : 𝓞 F) • e by rw [Algebra.smul_def, map_natCast]]
      exact Submodule.smul_mem _ _ he.1
    refine ⟨((r ^ i : ℕ) : F) * e, hmulP, ?_⟩
    rw [show (M₀ : F) = ((r ^ i : ℕ) : F) * (K : F) by simp [M₀, Nat.cast_mul]]
    field_simp [hK0, he0, hri0]
  have hx1_mem (t : F) (ht : t ∈ 𝔟) : t / K ∈ rmDualIdeal1 e M₀ := by
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    rw [h𝔟_eq] at ht
    have hmul : ((r ^ i : ℕ) : F) * e * t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have he_r : ((r ^ i : ℕ) : F) * e ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show ((r ^ i : ℕ) : F) * e = ((r ^ i : ℕ) : 𝓞 F) • e by rw [Algebra.smul_def, map_natCast]]
        exact Submodule.smul_mem _ _ he.1
      have hprod := FractionalIdeal.mul_mem_mul he_r ht
      rwa [← mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, one_mul] at hprod
    refine ⟨((r ^ i : ℕ) : F) * e * t, hmul, ?_⟩
    rw [show (M₀ : F) = ((r ^ i : ℕ) : F) * (K : F) by simp [M₀, Nat.cast_mul]]
    field_simp [hK0, he0, hri0]
  have hdiff1 : Φ (rmPeriodMap τ₁ ![(1 : F) / K, 0]) - rmPeriodMap τ₂ ![(1 : F) / K, 0] =
      rmPeriodMap τ₂ ![(a - 1) / K, b / K] := by
    ext w
    rw [Pi.sub_apply, rmPeriodMap_apply, rmPeriodMap_apply]
    change (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) (rmPeriodMap τ₁ ![(1 : F) / K, 0]) w - _ = _
    rw [apply_eq_mul_of_comm_rmIntAction (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ,
      ContinuousLinearEquiv.coe_coe, rmPeriodMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_one, map_zero, map_sub,
      map_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_sub,
      Complex.ofReal_natCast, add_zero]
    linear_combination (1 / (K : ℂ)) * (h w).1
  obtain ⟨v₁, hv₁0, hv₁1, hv₁⟩ := mem_rmLattice_iff.mp
    (hdiff1 ▸ hdiff_lat hx0_mem ((rmDualIdeal1 e M₀).zero_mem))
  have hv₁_eq : ![v₁ 0, v₁ 1] = ![(a - 1) / K, b / K] :=
    rmPeriodMap_injective τ₂
      ((show ![v₁ 0, v₁ 1] = v₁ from funext fun j ↦ by fin_cases j <;> rfl).symm ▸ hv₁)
  have ha1_div : (a - 1) / K ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (show v₁ 0 = (a - 1) / K from congrFun hv₁_eq 0) ▸ hv₁0
  have hb_div : b / K ∈ 𝔟 := by
    rw [h𝔟_eq]; exact (show v₁ 1 = b / K from congrFun hv₁_eq 1) ▸ hv₁1
  have hdiff2 (t : F) (ht : t ∈ 𝔟) :
      Φ (rmPeriodMap τ₁ ![0, t / K]) - rmPeriodMap τ₂ ![0, t / K] =
      rmPeriodMap τ₂ ![c * t / K, (d - 1) * t / K] := by
    ext w
    rw [Pi.sub_apply, rmPeriodMap_apply, rmPeriodMap_apply]
    change (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) (rmPeriodMap τ₁ ![0, t / K]) w - _ = _
    rw [apply_eq_mul_of_comm_rmIntAction (Φ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ,
      ContinuousLinearEquiv.coe_coe, rmPeriodMap_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_mul, map_sub, map_one,
      map_zero, map_natCast, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_natCast, zero_mul, zero_add]
    linear_combination ((realEmb w t : ℂ) / (K : ℂ)) * (h w).2
  have hcd_div (t : F) (ht : t ∈ 𝔟) : c * t / K ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (d - 1) * t / K ∈ 𝔟 := by
    obtain ⟨v, hv0, hv1, hv⟩ := mem_rmLattice_iff.mp
      (hdiff2 t ht ▸ hdiff_lat (rmDualIdeal0 (P.t cl) e M₀).zero_mem (hx1_mem t ht))
    have hv_eq : ![v 0, v 1] = ![c * t / K, (d - 1) * t / K] :=
      rmPeriodMap_injective τ₂
        ((show ![v 0, v 1] = v from funext fun j ↦ by fin_cases j <;> rfl).symm ▸ hv)
    have hv0' : v 0 = c * t / K := congrFun hv_eq 0
    have hv1' : v 1 = (d - 1) * t / K := congrFun hv_eq 1
    exact ⟨hv0' ▸ hv0, by rw [h𝔟_eq]; exact hv1' ▸ hv1⟩
  have hK_eq : ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (K : F) := by
    rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  have hmulK {J : FractionalIdeal (𝓞 F)⁰ F} {y : F} (hy : y / K ∈ J) :
      y ∈ J * ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hK_eq, ← div_mul_cancel₀ y hK0]
    exact FractionalIdeal.mul_mem_mul hy (FractionalIdeal.mem_spanSingleton_self _ _)
  have hc_div : c / K ∈ 𝔟⁻¹ := (FractionalIdeal.mem_inv_iff h𝔟_ne).mpr fun t ht ↦ by
    simpa [div_mul_eq_mul_div] using (hcd_div t ht).1
  have hd_div : (d - 1) / K ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hone : (1 : F) ∈ 𝔟 * 𝔟⁻¹ := by
      rw [mul_inv_cancel₀ h𝔟_ne]; exact (FractionalIdeal.one_mem_one (𝓞 F)⁰)
    have hd1 : (d - 1) / K * 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      FractionalIdeal.mul_induction_on
        (C := fun z ↦ (d - 1) / K * z ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
        hone
        (fun s hs t ht ↦ by
          rw [← mul_assoc, ← mul_inv_cancel₀ h𝔟_ne]
          exact FractionalIdeal.mul_mem_mul
            (by simpa [div_mul_eq_mul_div] using (hcd_div s hs).2) ht)
        (fun z₁ z₂ hz₁ hz₂ ↦ by
          rw [mul_add]; exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hz₁ hz₂)
    rwa [mul_one] at hd1
  refine ⟨γ_Φ, (mem_GammaPrincipal_iff P (natIdeal F hK) cl).mpr
    ⟨hγ_pos, ha, by change a - 1 ∈ _; simpa [one_mul] using hmulK ha1_div,
      hmulK hb_div, hmulK hc_div,
      hd, by change d - 1 ∈ _; simpa [one_mul] using hmulK hd_div,
      ⟨u, Units.ext (by
        change (algebraMap (𝓞 F) F (u : 𝓞 F)) = (γ_Φ.det : F)
        exact hx.trans hγ_det.symm)⟩⟩,
    funext fun w ↦ ?_, fun w ↦ ?_⟩
  · apply UpperHalfPlane.ext
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ_pos w)]
    have hnum : UpperHalfPlane.num (toGLReal w γ_Φ) (τ₂ w) =
        (realEmb w a : ℂ) * (τ₂ w : ℂ) + (realEmb w b : ℂ) := rfl
    have hden : UpperHalfPlane.denom (toGLReal w γ_Φ) (τ₂ w) =
        (realEmb w c : ℂ) * (τ₂ w : ℂ) + (realEmb w d : ℂ) := rfl
    rw [hnum, hden, ← (h w).1, ← (h w).2, mul_div_cancel_left₀ _ (hlam_ne w)]
  · exact (h w).2

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
