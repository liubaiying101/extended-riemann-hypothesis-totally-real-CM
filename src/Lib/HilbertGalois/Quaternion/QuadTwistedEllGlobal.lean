module

public import Lib.HilbertGalois.Quaternion.GL2EllipticArch
public import Lib.HilbertGalois.Quaternion.QuadPlacePairing
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedKernelSplit
import Lib.HilbertGalois.Quaternion.BergmanTwistedSpectral
import Lib.HilbertGalois.Quaternion.QuadTwistedEllOrbit
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Global assembly of the twisted elliptic contribution

* `quadTwisted_out_smul_rel`: representatives along a twisted `Γ_c(𝔫₀)`-orbit lie in one
  `quadTwistedConjSetoid` class; `isQuadTwistedElliptic_out_smul_iff`: the twisted elliptic
  predicate is constant along such orbits.
* `integral_quadTwisted_elliptic_global`: given finiteness of the twisted elliptic orbit support
  at the component `c`, the elliptic part of the twisted diagonal kernel is integrable over
  `Γ_c(𝔫₀) \ ℍ^{F₀}` and its integral is the finite sum of the twisted orbit integrals.
* `quadTwisted_elliptic_part_eq_orbitalSum`: given moreover the per-class bookkeeping identity,
  the sum over components of these integrals is `∑' c', quadTwistedEllOrbitalTerm F d k 𝔫 φ c'`.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- A set with a group action is the disjoint union of the orbits of chosen representatives. -/
private def orbitSigmaEquivEllGlobal (G Y : Type*) [Group G] [MulAction G Y] :
    (Σ o : MulAction.orbitRel.Quotient G Y, MulAction.orbit G o.out) ≃ Y where
  toFun p := p.2.1
  invFun y := ⟨Quotient.mk (MulAction.orbitRel G Y) y,
    ⟨y, (MulAction.orbitRel_apply).mp
      ((MulAction.orbitRel G Y).symm (Quotient.exact (Quotient.out_eq _)))⟩⟩
  left_inv := fun ⟨o, ⟨y, hy⟩⟩ ↦ by
    have hq : Quotient.mk (MulAction.orbitRel G Y) y = o :=
      (Quotient.sound ((MulAction.orbitRel_apply).mpr hy)).trans (Quotient.out_eq o)
    cases hq; rfl
  right_inv _ := rfl

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

omit [NumberField.IsTotallyReal (quadExtField F d)] in
/-- Representatives along a twisted `Γ_c(𝔫₀)`-orbit are twisted conjugate modulo the centre. -/
theorem quadTwisted_out_smul_rel
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d))
    (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫) :
    (quadTwistedConjSetoid F d 𝔫).r (QuadTwistedQuot.out F y).1
      (QuadTwistedQuot.out F (q • y)).1 := by
  set γ' : GL2Plus (quadExtField F d) :=
    quadTwistedConjPlus F ⟨q.out.1, q.out.2.1⟩ (QuadTwistedQuot.out F y) with hγ'
  have hqy : q • y = QuadTwistedQuot.mk F 𝔫 γ' := by
    conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuadTwistedQuot.mk_out F y]
    rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul
    ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d))) γ'
  have ha_mem : a.1.1 ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := Subgroup.mem_subgroupOf.mp a.2
  have hout : (QuadTwistedQuot.out F (q • y)).1 = γ'.1 * a.1.1 := by
    rw [hqy]; exact congrArg Subtype.val ha
  refine ⟨quadSigmaGL2 F d q.out.1, ⟨a.1.1, ha_mem⟩, ?_⟩
  rw [hout, quadSigmaGL2_involutive F hσ]
  rfl

variable [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal (quadExtField F d)] in
/-- The twisted elliptic predicate is constant along twisted `Γ_c(𝔫₀)`-orbits. -/
theorem isQuadTwistedElliptic_out_smul_iff
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d))
    (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫) :
    IsQuadTwistedElliptic F d (QuadTwistedQuot.out F (q • y)).1 ↔
      IsQuadTwistedElliptic F d (QuadTwistedQuot.out F y).1 :=
  (quadTwisted_type_of_rel F h2 hσ 𝔫 (quadTwisted_out_smul_rel F hσ P₀ 𝔫 c q y)).2.2.symm

/-- The twisted summand of the class `y`, cut off to twisted elliptic classes. -/
def quadTwistedEllIntegrand (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    {𝔫 : (Ideal (𝓞 F))⁰} (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ)
    (c : NarrowClassGroup (quadExtField F d)) (y : QuadTwistedQuot F d 𝔫)
    (z : HilbertHalfSpace (quadExtField F d)) : ℂ :=
  if IsQuadTwistedElliptic F d (QuadTwistedQuot.out F y).1 then
    quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z else 0

/-- Invariance of the elliptic twisted summand under `(γ, z) ↦ (δ ⋆ γ, δ z)`. -/
theorem quadTwistedEllIntegrand_smul
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫)
    (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedEllIntegrand F P₀ k φ c (q • y) (q • z) =
      quadTwistedEllIntegrand F P₀ k φ c y z := by
  have hiff := isQuadTwistedElliptic_out_smul_iff F h2 hσ P₀ 𝔫 c q y
  dsimp only [quadTwistedEllIntegrand]
  by_cases hy : IsQuadTwistedElliptic F d (QuadTwistedQuot.out F y).1
  · simp only [hy, hiff.mpr hy, ↓reduceIte]
    exact quadTwistedTerm_out_smul F hσ P₀ 𝔫 hZ₀ hφ c q y z
  · simp only [hy, hiff, ↓reduceIte]

/-- **Global twisted elliptic integral at a component**, conditional on finiteness of the twisted
elliptic orbit support. -/
theorem integral_quadTwisted_elliptic_global
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d))
    (hfin : Set.Finite {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot F d 𝔫) |
      IsQuadTwistedElliptic F d (QuadTwistedQuot.out F o.out).1 ∧
        φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
          diagEmb (QuadTwistedQuot.out F o.out).1 * componentRep P₀ c) ≠ 0}) :
    Integrable (fun z ↦ bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
        (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ))
        (hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) ∧
      ∫ z, bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
          (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
          (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
          ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) =
        ∑ o ∈ hfin.toFinset,
          (Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) o.out) : ℂ)⁻¹ *
            (φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
                diagEmb (QuadTwistedQuot.out F o.out).1 * componentRep P₀ c) *
              ∏ τ : InfinitePlace F, ellOrbital1D k
                (ellOrientSign (quadSigmaGL2 F d (QuadTwistedQuot.out F o.out).1 *
                    (QuadTwistedQuot.out F o.out).1) (quadPlaceSection F d τ) *
                  ellAngle (quadSigmaGL2 F d (QuadTwistedQuot.out F o.out).1 *
                    (QuadTwistedQuot.out F o.out).1) (quadPlaceSection F d τ))) := by
  let orbSum (o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
      (QuadTwistedQuot F d 𝔫)) (z : HilbertHalfSpace (quadExtField F d)) : ℂ :=
    ∑' w : MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c) o.out,
      quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F w.1).1 z
  have h_eq (z : HilbertHalfSpace (quadExtField F d)) :
      bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
        (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
        (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ) =
      ∑ o ∈ hfin.toFinset, orbSum o z := by
    obtain ⟨hγ₀, u, hu, hg⟩ := twistGamma_spec P₀ (quadExtLevel F d 𝔫)
      (quadSigmaGL2Adele F d (componentRep P₀ c))
    have hnorm : Summable fun γ : QuadTwistedQuot F d 𝔫 ↦
        ‖bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
          (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F γ).1‖ :=
      summable_bergmanTranslateTerm_norm P₀ hk (quadExtLevel F d 𝔫) hZ₀ hφ c _ hγ₀ hu hg
        (quadSigmaHalfSpace F d z) z
    have hsumm_raw : Summable fun γ : QuadTwistedQuot F d 𝔫 ↦
        if IsQuadTwistedElliptic F d (QuadTwistedQuot.out F γ).1 then
          bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
            (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F γ).1
        else 0 := by
      refine Summable.of_norm_bounded hnorm fun γ ↦ ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    have hsumm_ell : Summable fun γ : QuadTwistedQuot F d 𝔫 ↦
        quadTwistedEllIntegrand F P₀ k φ c γ z := by
      refine (hsumm_raw.mul_right ((prodIm z) ^ k : ℂ)).congr fun γ ↦ ?_
      dsimp only [quadTwistedEllIntegrand, quadTwistedTerm]; split_ifs <;> ring
    have hg_tsum : bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
          (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
          (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ) =
        ∑' γ : QuadTwistedQuot F d 𝔫, quadTwistedEllIntegrand F P₀ k φ c γ z := by
      rw [← tsum_congr fun γ : QuadTwistedQuot F d 𝔫 ↦ show
        (if IsQuadTwistedElliptic F d (QuadTwistedQuot.out F γ).1 then
          bergmanTranslateTerm P₀ k φ (quadSigmaGL2Adele F d (componentRep P₀ c)) c
            (quadSigmaHalfSpace F d z) z (QuadTwistedQuot.out F γ).1
        else 0) * ((prodIm z) ^ k : ℂ) = quadTwistedEllIntegrand F P₀ k φ c γ z by
          dsimp only [quadTwistedEllIntegrand, quadTwistedTerm]; split_ifs <;> ring,
        hsumm_raw.tsum_mul_right]
      rfl
    let e := orbitSigmaEquivEllGlobal (projGamma P₀ (quadExtLevel F d 𝔫) c) (QuadTwistedQuot F d 𝔫)
    have he_app : ∀ p, e p = p.2.1 := fun _ ↦ rfl
    rw [hg_tsum, ← e.tsum_eq]
    simp_rw [he_app]
    have hsumm_sigma : Summable fun p : Σ o :
        MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c) (QuadTwistedQuot F d 𝔫),
        MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c) o.out ↦
        quadTwistedEllIntegrand F P₀ k φ c p.2.1 z :=
      hsumm_ell.comp_injective e.injective
    rw [hsumm_sigma.tsum_sigma' fun o ↦
      hsumm_sigma.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2]
    rw [tsum_eq_sum (s := hfin.toFinset) fun o ho ↦ ?_]
    · refine Finset.sum_congr rfl fun o ho ↦ tsum_congr fun w ↦ ?_
      obtain ⟨δ, hδ⟩ := w.2
      have hw : IsQuadTwistedElliptic F d (QuadTwistedQuot.out F w.1).1 := by
        rw [← hδ]
        exact (isQuadTwistedElliptic_out_smul_iff F h2 hσ P₀ 𝔫 c δ o.out).mpr
          ((Set.Finite.mem_toFinset _).mp ho).1
      simp only [quadTwistedEllIntegrand, hw, ↓reduceIte]
    · have ho_zero : ∀ w : MulAction.orbit (projGamma P₀ (quadExtLevel F d 𝔫) c) o.out,
          quadTwistedEllIntegrand F P₀ k φ c w.1 z = 0 := fun w ↦ by
        obtain ⟨δ, hδ⟩ := w.2
        have hsm : quadTwistedEllIntegrand F P₀ k φ c (δ • o.out) z =
            quadTwistedEllIntegrand F P₀ k φ c o.out (δ⁻¹ • z) := by
          simpa only [smul_inv_smul] using
            quadTwistedEllIntegrand_smul F h2 hσ P₀ 𝔫 hZ₀ hφ c δ o.out (δ⁻¹ • z)
        rw [← hδ]
        refine hsm.trans ?_
        dsimp only [quadTwistedEllIntegrand]
        by_cases h1 : IsQuadTwistedElliptic F d (QuadTwistedQuot.out F o.out).1
        · have h0 : φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
              diagEmb (QuadTwistedQuot.out F o.out).1 * componentRep P₀ c) = 0 :=
            not_not.mp fun hne ↦ ho ((Set.Finite.mem_toFinset _).mpr ⟨h1, hne⟩)
          simp only [h1, ↓reduceIte]
          rw [quadTwistedTerm_eq_mul_arch, h0, zero_mul]
        · simp only [h1, ↓reduceIte]
      simp only [ho_zero, tsum_zero]
  have h_orb (o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
      (QuadTwistedQuot F d 𝔫)) (ho : o ∈ hfin.toFinset) :=
    integral_quadTwisted_elliptic_orbit F h2 hσ P₀ hk 𝔫 hZ₀ hφ c o.out
      ((Set.Finite.mem_toFinset _).mp ho).1
  refine ⟨(integrable_finsetSum _ fun o ho ↦ (h_orb o ho).1).congr
    (ae_of_all _ fun z ↦ (h_eq z).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ h_eq), integral_finsetSum _ fun o ho ↦ (h_orb o ho).1]
  exact Finset.sum_congr rfl fun o ho ↦ (h_orb o ho).2

/-- **Twisted elliptic part as a sum of twisted elliptic orbital terms**, conditional on finiteness
of the twisted elliptic orbit supports and on the per-class bookkeeping identity. -/
theorem quadTwisted_elliptic_part_eq_orbitalSum
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ₀ : ∀ ε : (𝓞 (quadExtField F d))ˣ,
      scalarGL (Units.map (algebraMap (𝓞 (quadExtField F d))
        (New.𝔸f (quadExtField F d))).toMonoidHom ε) ∈ K1 (quadExtLevel F d 𝔫) →
      0 < Algebra.norm ℚ ((ε : 𝓞 (quadExtField F d)) : quadExtField F d) ∨ Even k)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (hfin : ∀ c : NarrowClassGroup (quadExtField F d),
      Set.Finite {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
          (QuadTwistedQuot F d 𝔫) |
        IsQuadTwistedElliptic F d (QuadTwistedQuot.out F o.out).1 ∧
          φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
            diagEmb (QuadTwistedQuot.out F o.out).1 * componentRep P₀ c) ≠ 0})
    (hcls : ∀ c' : Quotient (quadTwistedConjSetoid F d 𝔫), IsQuadTwistedElliptic F d c'.out →
      ∑' c : NarrowClassGroup (quadExtField F d),
        ∑' o : {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
            (QuadTwistedQuot F d 𝔫) //
          Quotient.mk (quadTwistedConjSetoid F d 𝔫) (QuadTwistedQuot.out F o.out).1 = c'},
          (Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) o.1.out) : ℂ)⁻¹ *
            (φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
                diagEmb (QuadTwistedQuot.out F o.1.out).1 * componentRep P₀ c) *
              ∏ τ : InfinitePlace F, ellOrbital1D k
                (ellOrientSign (quadSigmaGL2 F d (QuadTwistedQuot.out F o.1.out).1 *
                    (QuadTwistedQuot.out F o.1.out).1) (quadPlaceSection F d τ) *
                  ellAngle (quadSigmaGL2 F d (QuadTwistedQuot.out F o.1.out).1 *
                    (QuadTwistedQuot.out F o.1.out).1) (quadPlaceSection F d τ))) =
        quadTwistedEllOrbitalTerm F d k 𝔫 φ c') :
    ∑' c : NarrowClassGroup (quadExtField F d),
      ∫ z, bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
          (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
          (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
          ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c) =
      ∑' c' : Quotient (quadTwistedConjSetoid F d 𝔫), quadTwistedEllOrbitalTerm F d k 𝔫 φ c' := by
  let _ : Fintype (NarrowClassGroup (quadExtField F d)) := Fintype.ofFinite _
  let orbTerm (c : NarrowClassGroup (quadExtField F d))
      (o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot F d 𝔫)) : ℂ :=
    (Nat.card (MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) o.out) : ℂ)⁻¹ *
      (φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
          diagEmb (QuadTwistedQuot.out F o.out).1 * componentRep P₀ c) *
        ∏ τ : InfinitePlace F, ellOrbital1D k
          (ellOrientSign (quadSigmaGL2 F d (QuadTwistedQuot.out F o.out).1 *
              (QuadTwistedQuot.out F o.out).1) (quadPlaceSection F d τ) *
            ellAngle (quadSigmaGL2 F d (QuadTwistedQuot.out F o.out).1 *
              (QuadTwistedQuot.out F o.out).1) (quadPlaceSection F d τ)))
  let O_fin (c : NarrowClassGroup (quadExtField F d)) :
      Finset (MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot F d 𝔫)) := (hfin c).toFinset
  let classOf {c : NarrowClassGroup (quadExtField F d)}
      (o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot F d 𝔫)) : Quotient (quadTwistedConjSetoid F d 𝔫) :=
    Quotient.mk (quadTwistedConjSetoid F d 𝔫) (QuadTwistedQuot.out F o.out).1
  have h_ell_eq {c : NarrowClassGroup (quadExtField F d)}
      {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot F d 𝔫)} {c' : Quotient (quadTwistedConjSetoid F d 𝔫)}
      (ho : classOf o = c') :
      IsQuadTwistedElliptic F d (QuadTwistedQuot.out F o.out).1 ↔
        IsQuadTwistedElliptic F d c'.out :=
    (quadTwisted_type_of_rel F h2 hσ 𝔫
      (Quotient.exact (ho.trans (Quotient.out_eq c').symm))).2.2
  have h_term (c' : Quotient (quadTwistedConjSetoid F d 𝔫)) :
      quadTwistedEllOrbitalTerm F d k 𝔫 φ c' =
        ∑ c : NarrowClassGroup (quadExtField F d),
          ∑ o ∈ (O_fin c).filter (fun o ↦ classOf o = c'), orbTerm c o := by
    by_cases hc' : IsQuadTwistedElliptic F d c'.out
    · rw [← hcls c' hc', tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      let S_c := ((O_fin c).filter (fun o ↦ classOf o = c')).subtype (fun o ↦ classOf o = c')
      change ∑' o : {o // classOf o = c'}, orbTerm c o.1 = _
      rw [tsum_eq_sum (s := S_c) fun o ho ↦ ?_]
      · exact Finset.sum_nbij (s := S_c) (t := (O_fin c).filter (fun o ↦ classOf o = c'))
          (fun o ↦ o.1) (fun _ h ↦ Finset.mem_subtype.mp h) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun o ho ↦ ⟨⟨o, (Finset.mem_filter.mp ho).2⟩, Finset.mem_subtype.mpr ho, rfl⟩)
          (fun _ _ ↦ rfl)
      · have ho_not : o.1 ∉ O_fin c := fun hm ↦
          ho (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hm, o.2⟩))
        have hφ0 : φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
            diagEmb (QuadTwistedQuot.out F o.1.out).1 * componentRep P₀ c) = 0 := by
          by_contra hne
          exact ho_not ((Set.Finite.mem_toFinset _).mpr ⟨(h_ell_eq o.2).mpr hc', hne⟩)
        simp only [orbTerm, hφ0, zero_mul, mul_zero]
    · have h0 : quadTwistedEllOrbitalTerm F d k 𝔫 φ c' = 0 :=
        dite_eq_right_of_eq_false (eq_false (mt (isQuadTwistedElliptic_iff F h2 hσ c'.out).mpr hc'))
      rw [h0]; symm
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun o ho ↦ ?_
      exact absurd ((h_ell_eq (Finset.mem_filter.mp ho).2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp ho).1).1) hc'
  let C_all : Finset (Quotient (quadTwistedConjSetoid F d 𝔫)) :=
    Finset.univ.biUnion fun c ↦ (O_fin c).image classOf
  have hmem {c : NarrowClassGroup (quadExtField F d)}
      {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot F d 𝔫)} (ho : o ∈ O_fin c) : classOf o ∈ C_all :=
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ ho⟩
  rw [tsum_fintype]
  calc ∑ c : NarrowClassGroup (quadExtField F d),
        ∫ z, bergmanTranslateKernelOn P₀ k (quadExtLevel F d 𝔫) φ
          (quadSigmaGL2Adele F d (componentRep P₀ c)) c (quadSigmaHalfSpace F d z) z
          (IsQuadTwistedElliptic F d) * ((prodIm z) ^ k : ℂ)
          ∂(hilbertQuotMeasure P₀ (quadExtLevel F d 𝔫) c)
      = ∑ c : NarrowClassGroup (quadExtField F d), ∑ o ∈ O_fin c, orbTerm c o :=
        Finset.sum_congr rfl fun c _ ↦
          (integral_quadTwisted_elliptic_global F h2 hσ P₀ hk 𝔫 hZ₀ hφ c (hfin c)).2
    _ = ∑ c : NarrowClassGroup (quadExtField F d), ∑ c' ∈ C_all,
          ∑ o ∈ (O_fin c).filter (fun o ↦ classOf o = c'), orbTerm c o :=
        Finset.sum_congr rfl fun c _ ↦
          (Finset.sum_fiberwise_of_maps_to (fun o ho ↦ hmem ho) _).symm
    _ = ∑ c' ∈ C_all, ∑ c : NarrowClassGroup (quadExtField F d),
          ∑ o ∈ (O_fin c).filter (fun o ↦ classOf o = c'), orbTerm c o := Finset.sum_comm
    _ = ∑ c' ∈ C_all, quadTwistedEllOrbitalTerm F d k 𝔫 φ c' :=
        Finset.sum_congr rfl fun c' _ ↦ (h_term c').symm
    _ = ∑' c' : Quotient (quadTwistedConjSetoid F d 𝔫), quadTwistedEllOrbitalTerm F d k 𝔫 φ c' :=
        (tsum_eq_sum fun c' hc' ↦ by
          rw [h_term c']
          refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun o ho ↦ ?_
          exact absurd ((Finset.mem_filter.mp ho).2 ▸ hmem (Finset.mem_filter.mp ho).1) hc').symm

end Lib.HilbertGalois
