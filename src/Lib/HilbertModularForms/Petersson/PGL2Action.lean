module

public import Lib.HilbertModularForms.Analytic.Forms
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis

/-!
# `PGL₂(F)` action, double-coset spaces, and Petersson integrand definitions

Defines `PGL2 F`, proves `mem_center_GL2_isScalar` and `PGL₂(F)`-invariance of the hyperbolic
measure on `HilbertHalfSpace F`, defines `doubleCosetSetoid`, `DoubleCosetSpace`, `GammaAt`,
`PGammaAt`, `centerIn`, `quotMeasureAt`, and `peterssonIntegrand`, and proves finiteness of
`DoubleCosetSpace U` and countability of `PGammaAt U g`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField
open UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Projective general linear group `PGL₂(F) = GL₂(F) / Z(GL₂(F))`. -/
abbrev PGL2 (F : Type*) [Field F] : Type _ :=
  GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)

/-- Quotient projection `GL₂(F) →* PGL₂(F)`. -/
def pgl2Mk : GL (Fin 2) F →* PGL2 F :=
  QuotientGroup.mk' (Subgroup.center (GL (Fin 2) F))

omit [NumberField F] in
theorem mem_center_GL2_isScalar {γ : GL (Fin 2) F}
    (hγ : γ ∈ Subgroup.center (GL (Fin 2) F)) :
    ∃ a : Fˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  have hcomm := Subgroup.mem_center_iff.mp hγ
  have h1 := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F))
    (hcomm (Matrix.GeneralLinearGroup.upperRightHom (1 : F)))
  have h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 0) 0
  have h0011 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    have h := congrFun (congrFun h1 0) 1
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_mul] at h
    exact (add_right_cancel (by rw [add_comm, h])).symm
  let swap : GL (Fin 2) F := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have h2 := congrArg (fun M : GL (Fin 2) F ↦ (M : Matrix (Fin 2) (Fin 2) F)) (hcomm swap)
  have h01 : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 :=
    (by simpa [swap, Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun h2 0) 0 :
      0 = (γ : Matrix (Fin 2) (Fin 2) F) 0 1).symm
  have ha0 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h0 ↦
    γ.det.ne_zero (by simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h01, h10, h0])
  exact ⟨Units.mk0 _ ha0, Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h0011])⟩

section TotallyReal

variable [NumberField.IsTotallyReal F]

theorem smul_eq_self_of_mem_center {γ : GL (Fin 2) F}
    (hγ : γ ∈ Subgroup.center (GL (Fin 2) F)) (z : HilbertHalfSpace F) : γ • z = z := by
  obtain ⟨a, rfl⟩ := mem_center_GL2_isScalar hγ
  ext w
  have hto : toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (realEmb w).toMonoidHom a) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal]
  have ha0 : (realEmb w (a : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero_iff (realEmb w) (realEmb w).injective).mpr a.ne_zero)
  have hdet : 0 < ((Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (realEmb w).toMonoidHom a)).det : ℝ) := by simp [sq_pos_iff, a.ne_zero]
  rw [smul_apply, hto, UpperHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom,
    UpperHalfPlane.σ, ite_eq_left hdet]
  simp [mul_div_cancel_left₀ _ ha0]

/-- Well-defined Möbius action of `PGL₂(F)` on `HilbertHalfSpace F`. -/
instance instMulActionPGL2HalfSpace : MulAction (PGL2 F) (HilbertHalfSpace F) where
  smul q z := Quotient.liftOn' q (fun γ ↦ γ • z) fun γ₁ γ₂ h ↦ by
    have hrel : γ₁⁻¹ * γ₂ ∈ Subgroup.center (GL (Fin 2) F) := QuotientGroup.leftRel_apply.mp h
    rw [show γ₂ = γ₁ * (γ₁⁻¹ * γ₂) by group, mul_smul, smul_eq_self_of_mem_center hrel]
  one_smul z := one_smul (GL (Fin 2) F) z
  mul_smul q₁ q₂ z := Quotient.inductionOn₂' q₁ q₂ fun γ₁ γ₂ ↦ mul_smul γ₁ γ₂ z

@[simp]
theorem pgl2Mk_smul (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) : pgl2Mk γ • z = γ • z := rfl

theorem measurePreserving_smul_PGL2 (q : PGL2 F) :
    MeasurePreserving (fun z : HilbertHalfSpace F ↦ q • z) volume volume :=
  Quotient.inductionOn' q fun γ ↦ by
    have hsf : ∀ w : InfinitePlace F, SigmaFinite (map (fun x : ℍ ↦ toGLReal w γ • x) volume) :=
      fun w ↦ by rw [(MeasureTheory.measurePreserving_smul (toGLReal w γ) (volume : Measure ℍ)).map_eq]; infer_instance
    exact ⟨measurable_pi_iff.mpr fun w ↦ (measurable_const_smul (toGLReal w γ)).comp (measurable_pi_apply w),
      (Measure.pi_map_pi fun w ↦ (measurable_const_smul (toGLReal w γ)).aemeasurable).trans <| by
        congr 1; funext w; exact (MeasureTheory.measurePreserving_smul (toGLReal w γ) (volume : Measure ℍ)).map_eq⟩

/-- The product hyperbolic measure on `HilbertHalfSpace F` is `PGL₂(F)`-invariant. -/
theorem smulInvariantMeasure_PGL2 : SMulInvariantMeasure (PGL2 F) (HilbertHalfSpace F) volume :=
  ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q).measure_preimage hs.nullMeasurableSet⟩

instance instSMulInvariantMeasurePGL2 :
    SMulInvariantMeasure (PGL2 F) (HilbertHalfSpace F) volume := smulInvariantMeasure_PGL2

/-- Setoid on `GL₂(𝔸ᶠ)` for the double-coset space `GL₂⁺(F) \ GL₂(𝔸ᶠ) / U`. -/
def doubleCosetSetoid (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) :
    Setoid (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) where
  r g₁ g₂ := ∃ γ ∈ GL2Plus F, ∃ u ∈ U, g₂ = diagEmb γ * g₁ * u
  iseqv :=
    { refl := fun g ↦ ⟨1, one_mem _, 1, one_mem _, by simp⟩
      symm := fun ⟨γ, hγ, u, hu, h⟩ ↦ ⟨γ⁻¹, inv_mem hγ, u⁻¹, inv_mem hu, by rw [h]; simp [mul_assoc]⟩
      trans := fun ⟨γ₁, hγ₁, u₁, hu₁, h₁⟩ ⟨γ₂, hγ₂, u₂, hu₂, h₂⟩ ↦
        ⟨γ₂ * γ₁, mul_mem hγ₂ hγ₁, u₁ * u₂, mul_mem hu₁ hu₂, by rw [h₂, h₁]; simp [mul_assoc]⟩ }

/-- The finite double-coset space `GL₂⁺(F) \ GL₂(𝔸ᶠ) / U`. -/
abbrev DoubleCosetSpace (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Type _ :=
  Quotient (doubleCosetSetoid (F := F) U)
/-- Arithmetic subgroup `Γ_g(U) = GL₂⁺(F) ∩ g U g⁻¹`. -/
def GammaAt (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Subgroup (GL (Fin 2) F) := GL2Plus F ⊓ (U.map (MulAut.conj g).toMonoidHom).comap diagEmb
/-- Projective arithmetic subgroup `PΓ_g(U) ≤ PGL₂(F)`. -/
def PGammaAt (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Subgroup (PGL2 F) := (GammaAt U g).map pgl2Mk
/-- Central subgroup `Z(U) = Z(GL₂(F)) ∩ diagEmb⁻¹(U)` (independent of `g`). -/
def centerIn (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Subgroup (GL (Fin 2) F) :=
  Subgroup.center (GL (Fin 2) F) ⊓ U.comap diagEmb
/-- Invariant orbit-cutoff measure on `PΓ_g(U) \ ℍ^F` (integrated over `ℍ^F`). -/
def quotMeasureAt (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Measure (HilbertHalfSpace F) :=
  @MeasureTheory.Measure.cutoffMeasure (PGammaAt U g) (HilbertHalfSpace F) ⊤ _ _
    (@Measure.count (PGammaAt U g) ⊤) volume
/-- Weight-`k` Petersson integrand `conj(f(z, h)) * g(z, h) * (∏_w Im z_w)^k`. -/
def peterssonIntegrand (k : ℤ) (f g : AdelicFn F) (z : HilbertHalfSpace F)
    (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : ℂ :=
  starRingEnd ℂ (f z h) * g z h * ((((∏ w : InfinitePlace F, (z w).im) ^ k : ℝ) : ℂ))

theorem finite_doubleCosetSpace_of_isOpen {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) :
    Finite (DoubleCosetSpace (F := F) U) := by
  classical
  obtain ⟨M, hM, hMU⟩ := (hasBasis_nhds_one_principalLevel F (Fin 2)).mem_iff.mp
    (hopen.mem_nhds (one_mem U))
  obtain ⟨V, hV⟩ := exists_finset_integralGL_cover (F := F) M hM
  let P : PolarizationData F := Classical.arbitrary _
  let f : NarrowClassGroup F × V → DoubleCosetSpace (F := F) U :=
    fun p ↦ Quotient.mk _ (componentRep P p.1 * integralGL F (Fin 2) p.2.1)
  refine Finite.of_surjective f fun q ↦ Quotient.inductionOn q fun g ↦ ?_
  obtain ⟨c, ⟨γ, hγ, u, hu, rfl⟩, -⟩ := exists_eq_mul_componentRep_mul P 1 g
  have hu' : u ∈ (integralGL F (Fin 2)).range := by
    simpa [K1, Ideal.one_eq_top, level1_top] using hu
  obtain ⟨u', rfl⟩ := hu'
  obtain ⟨u₀, hu₀, hk⟩ := hV u'
  refine ⟨(c, ⟨u₀, hu₀⟩), Quotient.sound ⟨γ, hγ, _, hMU hk, ?_⟩⟩
  calc diagEmb γ * componentRep P c * integralGL F (Fin 2) u'
      = diagEmb γ * componentRep P c *
          (integralGL F (Fin 2) u₀ * integralGL F (Fin 2) (u₀⁻¹ * u')) := by
        rw [← map_mul, mul_inv_cancel_left]
    _ = diagEmb γ * (componentRep P c * integralGL F (Fin 2) u₀) *
          integralGL F (Fin 2) (u₀⁻¹ * u') := by simp only [mul_assoc]

omit [IsTotallyReal F] in
theorem countable_PGammaAt (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Countable (PGammaAt U g) := by
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
  have : Countable (Matrix (Fin 2) (Fin 2) F) :=
    Countable.of_equiv (Fin 2 → Fin 2 → F) (Equiv.refl _)
  have : Countable (GL (Fin 2) F) := Function.Injective.countable Units.val_injective
  have : Countable (PGL2 F) := Function.Surjective.countable QuotientGroup.mk_surjective
  exact Subtype.countable

end TotallyReal

end Lib.HilbertModularForms
