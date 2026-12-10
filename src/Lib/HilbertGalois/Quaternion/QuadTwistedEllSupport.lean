module

public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.GL2EllipticSign
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedEllOrbit
import Lib.HilbertGalois.Quaternion.QuadTwistedEllSupportAux
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Finiteness of twisted elliptic orbit support

For a `K₁(𝔫₀)`-bi-invariant test function `φ` on `GL₂(𝔸f(F₀))`, only finitely many twisted
`PΓ_c(𝔫₀)`-orbits of twisted elliptic classes `γ ∈ GL₂⁺(F₀)/Z` satisfy
`φ(σ(g_c)⁻¹ γ g_c) ≠ 0` (`finite_quadTwisted_elliptic_orbits_support`).

## Proof outline
1. For twisted elliptic `γ`, the norm `σ(γ) γ` is totally imaginary elliptic over `F₀`; its
   unique fixed point `z₀ ∈ ℍ^{F₀}` satisfies `γ • z₀ = σ(z₀)`.
2. Moving `z₀` into a Siegel fundamental cover via `s • (q • z₀)` (`s ∈ S`, `q ∈ PΓ_c(𝔫₀)`)
   places both `w := (s δ) • z₀` and `σ(w)` in the same Siegel set, and
   `η₀ := σ(s δ) γ (s δ)⁻¹` sends `w` to `σ(w)`.
3. Balancing `det η₀` by a central unit in `Z` yields `η = η₀ · scalar a` with bounded
   `det η` at all real places, bounded denominators `N₀³ ηᵢⱼ ∈ 𝓞_{F₀}`, and `η₁₀ ≠ 0`.
4. The upper bound `|η₁₀|_v ≤ √B / y₀` and the norm lower bound `1 ≤ |N(N₀³ η₁₀)|` give a
   uniform lower bound on `|η₁₀|_v`, hence uniform archimedean bounds on `η₀₀, η₁₀, η₁₁, det η`.
5. `finite_norm_le_real` and `ellSupportToGL_eq` leave finitely many `η`, hence finitely many
   orbits `o`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- For a nonzero algebraic integer with bounded real embeddings, the inverse of each embedding
is uniformly bounded in terms of the denominator and archimedean bound. -/
private theorem inv_abs_realEmb_le_QES {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {x : K} (hx0 : x ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (hint : IsIntegral ℤ ((N : K) * x)) {B : ℝ} (hbd : ∀ v : InfinitePlace K, |realEmb v x| ≤ B)
    (τ : InfinitePlace K) :
    |realEmb τ x|⁻¹ ≤ (N : ℝ) * ((N : ℝ) * B) ^ (Fintype.card (InfinitePlace K) - 1) := by
  let α : 𝓞 K := ⟨(N : K) * x, hint⟩
  have hα_val : (α : K) = (N : K) * x := rfl
  have hα0 : (α : K) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hN) hx0
  have hα_abs (v : InfinitePlace K) : |realEmb v (α : K)| = (N : ℝ) * |realEmb v x| := by
    rw [hα_val, map_mul, map_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  have hprod_eq : ∏ v : InfinitePlace K, |realEmb v (α : K)| = |(Algebra.norm ℤ α : ℝ)| := by
    rw [← Finset.abs_prod, Lib.HilbertModularForms.prod_realEmb_eq_norm,
      ← Algebra.coe_norm_int α, Rat.cast_intCast]
  have hnorm_ne : Algebra.norm ℤ α ≠ 0 := by
    intro h0
    have hpos : 0 < ∏ v : InfinitePlace K, |realEmb v (α : K)| :=
      Finset.prod_pos fun v _ ↦ abs_pos.mpr ((map_ne_zero (realEmb v)).mpr hα0)
    rw [hprod_eq, h0, Int.cast_zero, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have h1 : (1 : ℝ) ≤ ∏ v : InfinitePlace K, |realEmb v (α : K)| := by
    rw [hprod_eq, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnorm_ne
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)] at h1
  have her : ∏ v ∈ Finset.univ.erase τ, |realEmb v (α : K)| ≤
      ((N : ℝ) * B) ^ (Fintype.card (InfinitePlace K) - 1) := by
    calc ∏ v ∈ Finset.univ.erase τ, |realEmb v (α : K)|
        ≤ ∏ _v ∈ Finset.univ.erase τ, ((N : ℝ) * B) :=
          Finset.prod_le_prod₀ (fun v _ ↦ abs_nonneg _) fun v _ ↦ by
            rw [hα_abs v]; exact mul_le_mul_of_nonneg_left (hbd v) (Nat.cast_nonneg N)
      _ = ((N : ℝ) * B) ^ (Finset.univ.erase τ).card := Finset.prod_const _
      _ = ((N : ℝ) * B) ^ (Fintype.card (InfinitePlace K) - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ]
  have hτ_pos : 0 < |realEmb τ x| := abs_pos.mpr ((map_ne_zero (realEmb τ)).mpr hx0)
  rw [inv_le_iff_one_le_mul₀ hτ_pos]
  calc (1 : ℝ) ≤ |realEmb τ (α : K)| * ∏ v ∈ Finset.univ.erase τ, |realEmb v (α : K)| := h1
    _ ≤ |realEmb τ (α : K)| * ((N : ℝ) * B) ^ (Fintype.card (InfinitePlace K) - 1) :=
        mul_le_mul_of_nonneg_left her (abs_nonneg _)
    _ = (N : ℝ) * ((N : ℝ) * B) ^ (Fintype.card (InfinitePlace K) - 1) * |realEmb τ x| := by
        rw [hα_abs τ]; ring

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

/-- The unique fixed point of `σ(γ) γ` satisfies `γ • z₀ = σ(z₀)`. -/
private theorem ellFixedPoint_sigma_mul_smul_QES
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hN : IsTotallyImaginaryElliptic (quadSigmaGL2 F d γ * γ)) :
    γ • ellFixedPoint (quadSigmaGL2 F d γ * γ) hN =
      quadSigmaHalfSpace F d (ellFixedPoint (quadSigmaGL2 F d γ * γ) hN) := by
  set z₀ := ellFixedPoint (quadSigmaGL2 F d γ * γ) hN
  set w₀ := quadSigmaHalfSpace F d (γ • z₀)
  have hγw₀ : γ • w₀ = quadSigmaHalfSpace F d z₀ := by
    have h1 := quadSigmaHalfSpace_smul F (quadSigmaGL2 F d γ) (γ • z₀)
    rw [quadSigmaGL2_involutive F hσ, ← mul_smul, ellFixedPoint_smul hN] at h1
    exact h1.symm
  have hfix : (quadSigmaGL2 F d γ * γ) • w₀ = w₀ := by
    rw [mul_smul, hγw₀, ← quadSigmaHalfSpace_smul F γ z₀]
  have hw₀ : w₀ = z₀ := ellFixedPoint_unique hN hfix
  have h2 := congrArg (quadSigmaHalfSpace F d) hw₀
  rwa [quadSigmaHalfSpace_involutive F hσ] at h2

/-- Twisted conjugation preserves the product of real embeddings of the determinant. -/
private theorem prod_realEmb_det_twistedConj_QES
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g γ : GL (Fin 2) (quadExtField F d)) :
    ∏ v : InfinitePlace (quadExtField F d),
        realEmb v ((quadSigmaGL2 F d g * γ * g⁻¹).det : quadExtField F d) =
      ∏ v : InfinitePlace (quadExtField F d), realEmb v (γ.det : quadExtField F d) := by
  have hσdet : ((quadSigmaGL2 F d g).det : quadExtField F d) =
      quadExtGalAut F d (g.det : quadExtField F d) := by
    change ((quadExtGalAut F d).toRingHom.mapMatrix
      (g : Matrix (Fin 2) (Fin 2) (quadExtField F d))).det = _
    rw [← RingHom.map_det]; rfl
  have hterm (v : InfinitePlace (quadExtField F d)) :
      realEmb v ((quadSigmaGL2 F d g * γ * g⁻¹).det : quadExtField F d) =
        realEmb (quadSigmaInfPlace F d v) (g.det : quadExtField F d) *
          realEmb v (γ.det : quadExtField F d) *
          (realEmb v (g.det : quadExtField F d))⁻¹ := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, map_mul, map_inv₀, hσdet, realEmb_quadSigmaInfPlace F v]; rfl
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hbij : ∏ v : InfinitePlace (quadExtField F d),
      realEmb (quadSigmaInfPlace F d v) (g.det : quadExtField F d) =
      ∏ v : InfinitePlace (quadExtField F d), realEmb v (g.det : quadExtField F d) :=
    Fintype.prod_bijective (quadSigmaInfPlace F d) (quadSigmaInfPlace_bijective F hσ) _ _
      fun _ ↦ rfl
  have hne : ∏ v : InfinitePlace (quadExtField F d), realEmb v (g.det : quadExtField F d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ (map_ne_zero (realEmb v)).mpr g.det.ne_zero
  rw [hbij, mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- If `σ(η) η` is totally imaginary elliptic, then `η₁₀ ≠ 0`. -/
private theorem one_zero_ne_zero_of_sigma_mul_ell_QES {η : GL (Fin 2) (quadExtField F d)}
    (hN : IsTotallyImaginaryElliptic (quadSigmaGL2 F d η * η)) : η.1 1 0 ≠ 0 := by
  intro h0
  have hσ0 : (quadSigmaGL2 F d η).1 1 0 = 0 := by
    change quadExtGalAut F d (η.1 1 0) = 0; rw [h0, map_zero]
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace (quadExtField F d)))
  exact ell_one_zero_ne_zero hN τ
    (by simp [toGLReal, Matrix.mul_apply, Fin.sum_univ_two, h0, hσ0])

omit [NumberField F] in
/-- If `σ(γ₀) γ₀` is totally imaginary elliptic, then so is `σ(η) η` for
`η = σ(g) γ₀ g⁻¹ · scalar a`. -/
private theorem sigma_mul_ell_of_twistedConj_scalar_QES
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {g γ₀ : GL (Fin 2) (quadExtField F d)}
    (hN : IsTotallyImaginaryElliptic (quadSigmaGL2 F d γ₀ * γ₀))
    (a : (quadExtField F d)ˣ) :
    IsTotallyImaginaryElliptic
      (quadSigmaGL2 F d (quadSigmaGL2 F d g * γ₀ * g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) *
        (quadSigmaGL2 F d g * γ₀ * g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a)) := by
  set σa : (quadExtField F d)ˣ := Units.map (quadExtGalAut F d).toRingHom.toMonoidHom a
  have hprod :
      quadSigmaGL2 F d (quadSigmaGL2 F d g * γ₀ * g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) *
          (quadSigmaGL2 F d g * γ₀ * g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (σa * a) *
          ((g⁻¹)⁻¹ * (quadSigmaGL2 F d γ₀ * γ₀) * g⁻¹) := by
    rw [map_mul, map_mul, map_mul, map_inv, quadSigmaGL2_involutive F hσ, quadSigmaGL2_scalar]
    have h1 : g * quadSigmaGL2 F d γ₀ * (quadSigmaGL2 F d g)⁻¹ *
          Matrix.GeneralLinearGroup.scalar (Fin 2) σa *
          (quadSigmaGL2 F d g * γ₀ * g⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) σa *
          (g * quadSigmaGL2 F d γ₀ * (quadSigmaGL2 F d g)⁻¹ *
            (quadSigmaGL2 F d g * γ₀ * g⁻¹)) *
          Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
      rw [← mul_assoc (g * quadSigmaGL2 F d γ₀ * (quadSigmaGL2 F d g)⁻¹),
        ← scalar_comm_TES σa]; group
    rw [h1, ← scalar_comm_TES a, ← mul_assoc, ← map_mul, mul_comm a σa, inv_inv]
    congr 1; group
  rw [hprod]
  exact isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj hN g⁻¹) (σa * a)

variable [NumberField.IsTotallyReal F]

/-- **Finiteness of twisted elliptic orbit support**: only finitely many twisted
`PΓ_c(𝔫₀)`-orbits of twisted elliptic classes meet the support of `γ ↦ φ(σ(g_c)⁻¹ γ g_c)`. -/
theorem finite_quadTwisted_elliptic_orbits_support
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ) (c : NarrowClassGroup (quadExtField F d)) :
    Set.Finite {o : MulAction.orbitRel.Quotient (projGamma P₀ (quadExtLevel F d 𝔫) c)
        (QuadTwistedQuot F d 𝔫) |
      IsQuadTwistedElliptic F d (QuadTwistedQuot.out F o.out).1 ∧
        φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ *
          diagEmb (QuadTwistedQuot.out F o.out).1 * componentRep P₀ c) ≠ 0} := by
  classical
  set F₀ := quadExtField F d
  set 𝔫₀ := quadExtLevel F d 𝔫
  set g_c := componentRep P₀ c
  let S_K : Finset (GL (Fin 2) (New.𝔸f F₀) ⧸ K1 𝔫₀) := hφ.2.2.toFinset
  obtain ⟨y₀, R, S, hy₀, hR, hS_pos, hcov⟩ := exists_siegel_fund_cover P₀ 𝔫₀ c
  obtain ⟨c_bal, hc_bal_pos, hbal⟩ := exists_balanced_unit_TES (K := F₀) 𝔫₀
  obtain ⟨C, hC⟩ := exists_prod_det_bound_TES (K := F₀) 𝔫₀ hφ (quadSigmaGL2Adele F d g_c)⁻¹ g_c
  let matEntries (M : Matrix (Fin 2) (Fin 2) (New.𝔸f F₀)) : Finset (New.𝔸f F₀) :=
    Finset.univ.image fun p : Fin 2 × Fin 2 ↦ M p.1 p.2
  let E_fin : Finset (New.𝔸f F₀) :=
    (S_K.biUnion fun q ↦ matEntries (q.out : Matrix (Fin 2) (Fin 2) (New.𝔸f F₀))) ∪
    (S.biUnion fun s ↦ matEntries
      ((diagEmb (quadSigmaGL2 F d s) * quadSigmaGL2Adele F d g_c : GL (Fin 2) (New.𝔸f F₀)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f F₀))) ∪
    (S.biUnion fun s ↦ matEntries
      ((g_c⁻¹ * diagEmb s⁻¹ : GL (Fin 2) (New.𝔸f F₀)) : Matrix (Fin 2) (Fin 2) (New.𝔸f F₀)))
  obtain ⟨N₀, hN₀, hN₀_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F₀
    E_fin.finite_toSet.isCompact (New.isOpen_Ô.mem_nhds (zero_mem _))
  let N₃ : ℕ := N₀ ^ 3
  have hN₃ : N₃ ≠ 0 := pow_ne_zero 3 hN₀
  let N₆ : ℕ := N₀ ^ 6
  have hN₆ : N₆ ≠ 0 := pow_ne_zero 6 hN₀
  let C₀ : ℝ := max C 0
  let B_D : ℝ := c_bal * C₀ ^ (1 / (Fintype.card (InfinitePlace F₀) : ℝ))
  let B_c : ℝ := Real.sqrt B_D / y₀
  let Mc : ℝ := (N₃ : ℝ) * ((N₃ : ℝ) * B_c) ^ (Fintype.card (InfinitePlace F₀) - 1)
  let B_a : ℝ := Real.sqrt (B_D * (B_D * Mc ^ 2 / y₀) / y₀) + R * (Real.sqrt B_D / y₀)
  let S_a := (finite_norm_le_real (F := F₀) B_a N₃ hN₃).toFinset
  let S_c := (finite_norm_le_real (F := F₀) B_c N₃ hN₃).toFinset
  let S_D := (finite_norm_le_real (F := F₀) B_D N₆ hN₆).toFinset
  let toOrbit (x : GL (Fin 2) F₀ × F₀ × F₀ × F₀ × F₀) :
      MulAction.orbitRel.Quotient (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫) :=
    let m := (quadSigmaGL2 F d x.1)⁻¹ * ellSupportToGL x.2 * x.1
    if hm : m ∈ GL2Plus F₀ then Quotient.mk'' (QuadTwistedQuot.mk F 𝔫 ⟨m, hm⟩)
    else Quotient.mk'' (QuadTwistedQuot.mk F 𝔫 1)
  refine ((S ×ˢ S_a ×ˢ S_c ×ˢ S_a ×ˢ S_D).image toOrbit).finite_toSet.subset fun o ho ↦ ?_
  set γ₀ : GL (Fin 2) F₀ := (QuadTwistedQuot.out F o.out).1
  have hγ₀_pos : γ₀ ∈ GL2Plus F₀ := (QuadTwistedQuot.out F o.out).2
  have hγ₀_ell : IsQuadTwistedElliptic F d γ₀ := ho.1
  have hφ₀ : φ ((quadSigmaGL2Adele F d g_c)⁻¹ * diagEmb γ₀ * g_c) ≠ 0 := ho.2
  have hN' : IsTotallyImaginaryElliptic (quadSigmaGL2 F d γ₀ * γ₀) :=
    IsQuadTwistedElliptic.sigma_mul_elliptic F hσ hγ₀_ell
  set z₀ : HilbertHalfSpace F₀ := ellFixedPoint (quadSigmaGL2 F d γ₀ * γ₀) hN'
  have hz₀ : γ₀ • z₀ = quadSigmaHalfSpace F d z₀ := ellFixedPoint_sigma_mul_smul_QES F hσ hN'
  obtain ⟨q, s, hsS, hw_im, hw_re⟩ := hcov z₀
  let δ : Gamma P₀ 𝔫₀ c := q.out
  have hδ_pos : δ.1 ∈ GL2Plus F₀ := δ.2.1
  have hs_pos : s ∈ GL2Plus F₀ := hS_pos s hsS
  let g : GL (Fin 2) F₀ := s * δ.1
  have hg_pos : g ∈ GL2Plus F₀ := mul_mem hs_pos hδ_pos
  set w : HilbertHalfSpace F₀ := s • (q • z₀)
  have hw_eq : w = g • z₀ := by
    have hq_smul : q • z₀ = δ.1 • z₀ := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [show w = s • (q • z₀) from rfl, hq_smul, ← mul_smul]
  have hw'_im : ∀ τ : InfinitePlace F₀, y₀ ≤ ((quadSigmaHalfSpace F d w) τ).im :=
    fun τ ↦ hw_im (quadSigmaInfPlace F d τ)
  have hw'_re : ∀ τ : InfinitePlace F₀, |((quadSigmaHalfSpace F d w) τ).re| ≤ R :=
    fun τ ↦ hw_re (quadSigmaInfPlace F d τ)
  let η₀ : GL (Fin 2) F₀ := quadSigmaGL2 F d g * γ₀ * g⁻¹
  have hη₀_pos : η₀ ∈ GL2Plus F₀ :=
    mul_mem (mul_mem (quadSigmaGL2_mem_GL2Plus F hg_pos) hγ₀_pos) (inv_mem hg_pos)
  obtain ⟨a, ha_mem, ha_bal⟩ := hbal η₀ hη₀_pos
  let aF : F₀ˣ := Units.map (algebraMap (𝓞 F₀) F₀).toMonoidHom a
  have hsc_pos : Matrix.GeneralLinearGroup.scalar (Fin 2) aF ∈ GL2Plus F₀ := by
    rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]
    exact isTotallyPositive_sq aF.ne_zero
  let η : GL (Fin 2) F₀ := η₀ * Matrix.GeneralLinearGroup.scalar (Fin 2) aF
  have hη_pos : η ∈ GL2Plus F₀ := mul_mem hη₀_pos hsc_pos
  have hη_smul : η • w = quadSigmaHalfSpace F d w := by
    have hcent : Matrix.GeneralLinearGroup.scalar (Fin 2) aF ∈ Subgroup.center (GL (Fin 2) F₀) :=
      Subgroup.mem_center_iff.mpr fun M ↦ (scalar_comm_TES aF M).symm
    rw [show η • w = η₀ • (Matrix.GeneralLinearGroup.scalar (Fin 2) aF • w) from mul_smul _ _ _,
      smul_eq_self_of_mem_center hcent, hw_eq, ← mul_smul,
      show η₀ * g = quadSigmaGL2 F d g * γ₀ by simp only [η₀]; group,
      mul_smul, hz₀, ← quadSigmaHalfSpace_smul F g z₀]
  have hD_le : ∀ τ : InfinitePlace F₀, realEmb τ (η.det : F₀) ≤ B_D := fun τ ↦ by
    have hprod_pos : 0 < ∏ v : InfinitePlace F₀, realEmb v (η₀.det : F₀) :=
      Finset.prod_pos fun v _ ↦ realEmb_det_pos_TES hη₀_pos v
    have hprod_le : ∏ v : InfinitePlace F₀, realEmb v (η₀.det : F₀) ≤ C₀ := by
      rw [prod_realEmb_det_twistedConj_QES F hσ g γ₀]
      exact (hC γ₀ hγ₀_pos hφ₀).trans (le_max_left C 0)
    exact (ha_bal τ).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hprod_pos.le hprod_le (by positivity)) hc_bal_pos.le)
  have hD_bd : ∀ τ : InfinitePlace F₀, |realEmb τ (η.det : F₀)| ≤ B_D := fun τ ↦ by
    rw [abs_of_pos (realEmb_det_pos_TES hη_pos τ)]; exact hD_le τ
  have hη_int : ∀ i j : Fin 2, IsIntegral ℤ ((N₃ : F₀) * η.1 i j) := by
    obtain ⟨q₀, hq₀, k₀, hk₀, hx₀⟩ := exists_out_mul_of_ne_zero_TES hφ hφ₀
    obtain ⟨u, hu, hu_eq⟩ := δ.2.2
    have hγ₀_diag : diagEmb γ₀ = quadSigmaGL2Adele F d g_c * (q₀.out * k₀) * g_c⁻¹ := by
      rw [← hx₀]; group
    have hδ_diag : diagEmb δ.1 = g_c * u * g_c⁻¹ := hu_eq.symm
    have hδ_inv : diagEmb δ.1⁻¹ = g_c * u⁻¹ * g_c⁻¹ := by rw [map_inv, hδ_diag]; group
    have hσδ_diag : diagEmb (quadSigmaGL2 F d δ.1) =
        quadSigmaGL2Adele F d g_c * quadSigmaGL2Adele F d u * (quadSigmaGL2Adele F d g_c)⁻¹ := by
      rw [← quadSigmaGL2Adele_diagEmb, hδ_diag, map_mul, map_mul, map_inv]
    let z_a : (New.𝔸f F₀)ˣ := Units.map (algebraMap F₀ (New.𝔸f F₀)).toMonoidHom aF
    have hη_diag : diagEmb η =
        (diagEmb (quadSigmaGL2 F d s) * quadSigmaGL2Adele F d g_c) *
          (quadSigmaGL2Adele F d u * q₀.out * k₀ * u⁻¹ * scalarGL z_a) *
          (g_c⁻¹ * diagEmb s⁻¹) := by
      have hmid : diagEmb η₀ =
          (diagEmb (quadSigmaGL2 F d s) * quadSigmaGL2Adele F d g_c) *
            (quadSigmaGL2Adele F d u * q₀.out * k₀ * u⁻¹) *
            (g_c⁻¹ * diagEmb s⁻¹) := by
        simp only [η₀, g, map_mul, mul_inv_rev, hσδ_diag, hγ₀_diag, hδ_inv]
        group
      rw [show η = η₀ * Matrix.GeneralLinearGroup.scalar (Fin 2) aF from rfl, map_mul, hmid,
        diagEmb_scalar_TES, mul_assoc, scalarGL_comm_TES]
      dsimp only [z_a]
      group
    have hL : ∀ i j : Fin 2, ((N₀ : New.𝔸f F₀) •
        ((diagEmb (quadSigmaGL2 F d s) * quadSigmaGL2Adele F d g_c : GL (Fin 2) (New.𝔸f F₀)) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f F₀))) i j ∈ New.Ô F₀ :=
      fun i j ↦ hN₀_mem _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)))
    have hR_mem : ∀ i j : Fin 2, ((N₀ : New.𝔸f F₀) •
        ((g_c⁻¹ * diagEmb s⁻¹ : GL (Fin 2) (New.𝔸f F₀)) :
          Matrix (Fin 2) (Fin 2) (New.𝔸f F₀))) i j ∈ New.Ô F₀ :=
      fun i j ↦ hN₀_mem _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))
    have hQ : ∀ i j : Fin 2, ((N₀ : New.𝔸f F₀) •
        (q₀.out : Matrix (Fin 2) (Fin 2) (New.𝔸f F₀))) i j ∈ New.Ô F₀ :=
      fun i j ↦ hN₀_mem _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨q₀, hq₀, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)))
    have hM := smul_mid_mem_Ô_TES (K := F₀) (quadSigmaGL2Adele_mem_K1 F 𝔫 hu) hk₀
      ((K1 𝔫₀).inv_mem hu) a N₀ hQ
    exact fun i j ↦ isIntegral_of_diagEmb_factor_TES (K := F₀) N₀ hη_diag hL hM hR_mem i j
  have hD_int : IsIntegral ℤ ((N₆ : F₀) * (η.det : F₀)) := by
    have heq : (N₆ : F₀) * (η.det : F₀) =
        ((N₃ : F₀) * η.1 0 0) * ((N₃ : F₀) * η.1 1 1) -
        ((N₃ : F₀) * η.1 0 1) * ((N₃ : F₀) * η.1 1 0) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      push_cast [N₆, N₃]; ring
    rw [heq]
    exact ((hη_int 0 0).mul (hη_int 1 1)).sub ((hη_int 0 1).mul (hη_int 1 0))
  have hrb (τ : InfinitePlace F₀) :=
    let hb := hilbert_smul_bounds_TES hη_pos hη_smul τ
    real_bounds_TES (Mc := Mc) hy₀ (hw_im τ) (hw'_im τ) (hw_re τ) (hw'_re τ)
      (realEmb_det_pos_TES hη_pos τ) (hD_le τ) hb.1 hb.2.1 hb.2.2
  have hc_bd : ∀ τ : InfinitePlace F₀, |realEmb τ (η.1 1 0)| ≤ B_c := fun τ ↦ (hrb τ).1
  have h10_ne : η.1 1 0 ≠ 0 :=
    one_zero_ne_zero_of_sigma_mul_ell_QES F (sigma_mul_ell_of_twistedConj_scalar_QES F hσ hN' aF)
  have hMc : ∀ τ : InfinitePlace F₀, |realEmb τ (η.1 1 0)|⁻¹ ≤ Mc :=
    inv_abs_realEmb_le_QES h10_ne hN₃ (hη_int 1 0) hc_bd
  have had_bd (τ : InfinitePlace F₀) :
      |realEmb τ (η.1 0 0)| ≤ B_a ∧ |realEmb τ (η.1 1 1)| ≤ B_a :=
    (hrb τ).2 ((map_ne_zero (realEmb τ)).mpr h10_ne) (hMc τ)
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(s, η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F₀)),
      Finset.mem_product.mpr ⟨hsS, Finset.mem_product.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ⟨hη_int 0 0, fun τ ↦ (had_bd τ).1⟩,
         Finset.mem_product.mpr
           ⟨(Set.Finite.mem_toFinset _).mpr ⟨hη_int 1 0, hc_bd⟩,
            Finset.mem_product.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr ⟨hη_int 1 1, fun τ ↦ (had_bd τ).2⟩,
               (Set.Finite.mem_toFinset _).mpr ⟨hD_int, hD_bd⟩⟩⟩⟩⟩, ?_⟩)
  have htoGL : ellSupportToGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F₀)) = η :=
    ellSupportToGL_eq η h10_ne
  have hm_eq : (quadSigmaGL2 F d s)⁻¹ * ellSupportToGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F₀)) *
      s = quadSigmaGL2 F d δ.1 * γ₀ * δ.1⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) aF := by
    rw [htoGL]
    simp only [η, η₀, g, map_mul, mul_inv_rev, mul_assoc]
    rw [scalar_comm_TES aF s]
    group
  have hm_pos : (quadSigmaGL2 F d s)⁻¹ *
      ellSupportToGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F₀)) * s ∈ GL2Plus F₀ := by
    rw [hm_eq]
    exact mul_mem (mul_mem (mul_mem (quadSigmaGL2_mem_GL2Plus F hδ_pos) hγ₀_pos) (inv_mem hδ_pos))
      hsc_pos
  dsimp only [toOrbit]
  simp only [hm_pos, ↓reduceDIte]
  have hquot_eq : QuadTwistedQuot.mk F 𝔫
      ⟨(quadSigmaGL2 F d s)⁻¹ * ellSupportToGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F₀)) * s,
        hm_pos⟩ = q • o.out := by
    have hq_act : q • o.out = QuadTwistedQuot.mk F 𝔫
        (quadTwistedConjPlus F ⟨δ.1, hδ_pos⟩ (QuadTwistedQuot.out F o.out)) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuadTwistedQuot.mk_out F o.out]
      rfl
    rw [hq_act]
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_subgroupOf.mpr
    change ((quadSigmaGL2 F d s)⁻¹ * ellSupportToGL (η.1 0 0, η.1 1 0, η.1 1 1, (η.det : F₀)) * s)⁻¹ *
        (quadSigmaGL2 F d δ.1 * γ₀ * δ.1⁻¹) ∈ gl2CenterUnitsIn 𝔫₀
    rw [hm_eq]
    have hinv : (quadSigmaGL2 F d δ.1 * γ₀ * δ.1⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) aF)⁻¹ *
        (quadSigmaGL2 F d δ.1 * γ₀ * δ.1⁻¹) = (Matrix.GeneralLinearGroup.scalar (Fin 2) aF)⁻¹ := by
      group
    rw [hinv]
    exact (gl2CenterUnitsIn 𝔫₀).inv_mem ha_mem
  rw [hquot_eq]
  exact (Quotient.sound (s := MulAction.orbitRel (projGamma P₀ 𝔫₀ c) (QuadTwistedQuot F d 𝔫))
    ⟨q, rfl⟩).trans (Quotient.out_eq o)

end Lib.HilbertGalois
