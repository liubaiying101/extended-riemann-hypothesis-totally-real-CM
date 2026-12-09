module

public import Lib.HilbertGalois.Quaternion.EllipticMatching
public import Lib.HilbertGalois.Quaternion.GL2PeterssonTrace
public import Lib.HilbertGalois.Quaternion.IndefCharProj
public import Lib.HilbertGalois.Quaternion.IndefTraceFormula
import Lib.HilbertGalois.Quaternion.ArchimedeanMatching
import Lib.HilbertGalois.Quaternion.IndefOrbitalMatch
import Lib.HilbertGalois.Quaternion.IndefTraceMatchBase
import Lib.HilbertGalois.Quaternion.IndefTraceMatchConj
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem gl2_ellipticSum_eq_indef_orbitalSum
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (v₀ : HeightOneSpectrum (𝓞 F)) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (hodd : SupportedOnOddDet v₀ φ) :
    ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' =
      ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)),
        indefOrbitalTerm D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫)
          (pullbackQuatTestFn D e k φ) c := by
  let _ := hodd
  let K := D.K1Quat e 𝔫
  have hrhs_eq (c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) (hc : IsIndefElliptic D τ₀ c.out.out) :
      indefOrbitalTerm D τ₀ (QuatWeight.parallel k) K (pullbackQuatTestFn D e k φ) c =
        indefConjTerm D τ₀ e k 𝔫 φ c.out.out := by
    have hnrd_pos : 0 ≤ realEmb τ₀ (D.nrd c.out.out.val) := by
      dsimp only [IsIndefElliptic] at hc
      nlinarith [hc, sq_nonneg (realEmb τ₀ (D.trd c.out.out.val))]
    have hq_pull (q : Quotient (quatEllDoubleCosetSetoid D K c.out.out)) :
        ((quatEllStabCard D K c.out.out q.out : ℂ)⁻¹) *
          pullbackQuatTestFn D e k φ (q.out⁻¹ * D.diagEmb c.out.out * q.out) =
        (((finIdeleNorm (D.adelicNrd (D.diagEmb c.out.out))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
          (((quatEllStabCard D K c.out.out q.out : ℂ)⁻¹) *
            φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb c.out.out * q.out))) := by
      simp only [pullbackQuatTestFn, finIdeleNorm_adelicNrd_conj]; ring
    have hq_pull' : (∑' q : Quotient (quatEllDoubleCosetSetoid D K c.out.out),
          ((quatEllStabCard D K c.out.out q.out : ℂ)⁻¹) *
            pullbackQuatTestFn D e k φ (q.out⁻¹ * D.diagEmb c.out.out * q.out)) =
        (((finIdeleNorm (D.adelicNrd (D.diagEmb c.out.out))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
          ∑' q : Quotient (quatEllDoubleCosetSetoid D K c.out.out),
            ((quatEllStabCard D K c.out.out q.out : ℂ)⁻¹) *
              φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb c.out.out * q.out)) := by
      simp_rw [hq_pull, tsum_mul_left]
    have hpow_eq : (((QuatWeight.parallel k).k τ₀ : ℝ) - 2) / 2 + ((QuatWeight.parallel k).detPow τ₀ : ℝ) =
        ((k : ℝ) - 2) / 2 := by
      simp [QuatWeight.parallel]
    have hcoeff : (((realEmb τ₀ (D.nrd c.out.out.val)) ^ ((((QuatWeight.parallel k).k τ₀ : ℝ) - 2) / 2 +
          ((QuatWeight.parallel k).detPow τ₀ : ℝ)) : ℝ) : ℂ) *
        (((finIdeleNorm (D.adelicNrd (D.diagEmb c.out.out))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) =
        (((finIdeleNorm (D.adelicNrd (D.diagEmb c.out.out)) * realEmb τ₀ (D.nrd c.out.out.val)) ^
          (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
      rw [hpow_eq, ← Complex.ofReal_mul, ← Real.mul_rpow hnrd_pos (finIdeleNorm_pos _).le, mul_comm]
    dsimp only [indefOrbitalTerm, indefConjTerm]; simp only [hc, ↓reduceIte]; rw [hq_pull']
    change (((realEmb τ₀ (D.nrd c.out.out.val)) ^ ((((QuatWeight.parallel k).k τ₀ : ℝ) - 2) / 2 +
          ((QuatWeight.parallel k).detPow τ₀ : ℝ)) : ℝ) : ℂ) *
        (ellOrbital1D k (indefEllAngle D τ₀ c.out.out) + ellOrbital1D k (-indefEllAngle D τ₀ c.out.out)) *
        LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) c.out.out) *
        ((((finIdeleNorm (D.adelicNrd (D.diagEmb c.out.out))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
          ∑' q : Quotient (quatEllDoubleCosetSetoid D K c.out.out),
            ((quatEllStabCard D K c.out.out q.out : ℂ)⁻¹) *
              φ (e.toMulEquiv (q.out⁻¹ * D.diagEmb c.out.out * q.out))) = _
    rw [show ∀ a b c d e : ℂ, a * b * c * (d * e) = (a * d) * b * c * e from fun _ _ _ _ _ ↦ by ring, hcoeff]
  obtain ⟨f, hf⟩ := indef_elliptic_conjClasses_bijection D τ₀ hcurve hg e 𝔫
  have hmatch (c' : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out}) :
      gl2EllOrbitalTerm k 𝔫 φ c'.1 =
        indefOrbitalTerm D τ₀ (QuatWeight.parallel k) K (pullbackQuatTestFn D e k φ) (f c').1 := by
    obtain ⟨δ, hδ_mk, hδ_tr, hδ_nrd⟩ := hf c'
    have hδ_ell : IsIndefElliptic D τ₀ δ := by
      dsimp [IsIndefElliptic]; rw [hδ_tr, hδ_nrd]; exact c'.2 τ₀
    have hconj : ConjClasses.mk (QuotientGroup.mk ((f c').1.out.out) : D.Carrierˣ ⧸ D.centerUnitsIn K) =
        ConjClasses.mk (QuotientGroup.mk δ) := by
      rw [QuotientGroup.out_eq', (ConjClasses.quotient_mk_eq_mk (f c').1.out).symm.trans (Quotient.out_eq (f c').1), hδ_mk]
    rw [hrhs_eq (f c').1 (f c').2, indefConjTerm_conj_eq D τ₀ hcurve e hk 𝔫 hZ hφ hδ_ell hconj]
    simp only [gl2EllOrbitalTerm, c'.2, ↓reduceIte, indefConjTerm]
    rw [← finite_adelic_orbital_eq_of_matching_indef D τ₀ hcurve hg e 𝔫 hφ c'.1 c'.2 hδ_tr hδ_nrd]
    have hang : indefEllAngle D τ₀ δ = ellAngle c'.1.out.out τ₀ := by simp [indefEllAngle, ellAngle, hδ_tr, hδ_nrd]
    rw [hang, indef_archimedean_matching D τ₀ hcurve e hk δ c'.1.out.out c'.2 hδ_tr hδ_nrd]
  let S := (finite_support_gl2EllOrbitalTerm k 𝔫 hφ).toFinset
  let p : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) → Prop := fun c' ↦ IsTotallyImaginaryElliptic c'.out.out
  let S_sub : Finset {c' // p c'} := S.subtype p
  have hp_mem : ∀ c' ∈ S, p c' := fun c' hc' ↦ by
    by_contra hnot; exact (show gl2EllOrbitalTerm k 𝔫 φ c' ≠ 0 by simpa [S] using hc')
      (by simp [gl2EllOrbitalTerm]; exact fun h ↦ absurd h hnot)
  have hlhs : ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' =
      ∑ c' ∈ S_sub, gl2EllOrbitalTerm k 𝔫 φ c'.1 := by
    rw [tsum_eq_sum (s := S) fun c' hc' ↦ by by_contra hne; exact hc' (by simpa [S] using hne)]
    refine (Finset.sum_nbij (s := S_sub) (t := S) Subtype.val (fun _ h ↦ (Finset.mem_subtype (p := p)).mp h)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun c' hc' ↦ ⟨⟨c', hp_mem c' hc'⟩, (Finset.mem_subtype (p := p)).mpr hc', rfl⟩)
      (fun _ _ ↦ rfl)).symm
  let T_sub : Finset (ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K)) := S_sub.image (fun c' ↦ (f c').1)
  have hrhs : ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K),
        indefOrbitalTerm D τ₀ (QuatWeight.parallel k) K (pullbackQuatTestFn D e k φ) c =
      ∑ c ∈ T_sub, indefOrbitalTerm D τ₀ (QuatWeight.parallel k) K (pullbackQuatTestFn D e k φ) c := by
    refine tsum_eq_sum fun c hc ↦ ?_
    by_cases hell : IsIndefElliptic D τ₀ c.out.out
    · let c' := f.symm ⟨c, hell⟩
      have hfc' : (f c').1 = c := congrArg Subtype.val (f.apply_symm_apply ⟨c, hell⟩)
      have h0 : gl2EllOrbitalTerm k 𝔫 φ c'.1 = 0 := by
        by_contra hne; exact hc (Finset.mem_image.mpr ⟨c', (Finset.mem_subtype (p := p)).mpr (by simpa [S] using hne), hfc'⟩)
      rw [← hfc', ← hmatch c', h0]
    · simp [indefOrbitalTerm, hell]
  rw [hlhs, hrhs, Finset.sum_image (fun a _ b _ hab ↦ f.injective (Subtype.ext hab))]
  exact Finset.sum_congr rfl fun c' _ ↦ hmatch c'

private lemma cuspFormsChar_subsingleton_of_not_hZ {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {ε : (𝓞 F)ˣ}
    (hεK : scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫)
    (hneg : Algebra.norm ℚ ((ε : 𝓞 F) : F) ≤ 0) (hk_odd : Odd k) :
    Subsingleton (CuspFormsChar (k : ℤ) 𝔫 ψ) := by
  have hnorm : Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 :=
    (norm_unit_eq_one_or_neg_one ε).resolve_left (fun h1 ↦ by linarith)
  let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) εF
  have hγ_det : (γ : Matrix (Fin 2) (Fin 2) F).det = ((ε : 𝓞 F) : F) ^ 2 := by
    simp [γ, εF, Matrix.GeneralLinearGroup.coe_scalar, sq]
  have hγ_plus : γ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]; intro τ _
    change 0 < realEmb τ (γ : Matrix (Fin 2) (Fin 2) F).det
    rw [hγ_det, map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero _).mpr (by exact_mod_cast ε.ne_zero))
  have hγ_K1 : diagEmb γ ∈ K1 𝔫 := by
    change diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε)) ∈ K1 𝔫
    rwa [diagEmb_scalar_eq_scalarGL]
  have hsmul (z : HilbertHalfSpace F) : γ • z = z := by
    ext τ; have ha : realEmb τ ((ε : 𝓞 F) : F) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast ε.ne_zero)
    have hdet : 0 < ((toGLReal τ γ).det : ℝ) := by
      change 0 < ((realEmb τ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det
      rw [← RingHom.map_det, hγ_det, map_pow]; exact sq_pos_of_ne_zero ha
    change ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) = (z τ : ℂ); rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    have hnum : UpperHalfPlane.num (toGLReal τ γ) (z τ) = (realEmb τ ((ε : 𝓞 F) : F) : ℂ) * (z τ : ℂ) := by
      simp [UpperHalfPlane.num, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar]
    have hden : UpperHalfPlane.denom (toGLReal τ γ) (z τ) = (realEmb τ ((ε : 𝓞 F) : F) : ℂ) := by
      simp [UpperHalfPlane.denom, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar]
    rw [hnum, hden, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha)]
  refine ⟨fun f₁ f₂ ↦ Subtype.ext <| funext fun z ↦ funext fun g ↦ ?_⟩
  have hzero (f : CuspFormsChar (k : ℤ) 𝔫 ψ) : f.1 z g = 0 := by
    have hf := CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 ψ f.2
    have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ_plus g) z
    have hcomm : diagEmb γ * g = g * diagEmb γ := by
      apply Units.ext; ext i j
      simp [γ, diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hinv (w : HilbertHalfSpace F) : f.1 w (diagEmb γ * g) = f.1 w g := by
      rw [hcomm]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hγ_K1 w g
    simp only [slash, hsmul, hinv] at haut
    have hdetN : detNormFactor (k : ℤ) γ = 1 := by
      have hdet' : (γ.det : F) = ((ε : 𝓞 F) : F) ^ 2 := hγ_det
      simp only [detNormFactor, hdet', map_pow, hnorm]; norm_num
    have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) = -1 := by
      have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w γ) (z w) =
          (realEmb w ((ε : 𝓞 F) : F) : ℂ) := by
        simp [UpperHalfPlane.denom, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar]
      simp_rw [hden]; rw [Finset.prod_zpow, ← Complex.ofReal_prod, prod_realEmb_eq_norm, hnorm]
      have hneg1 : (((-1 : ℚ) : ℝ) : ℂ) ^ (k : ℤ) = -1 := by
        rw [Rat.cast_neg, Rat.cast_one, Complex.ofReal_neg, Complex.ofReal_one, zpow_natCast]
        exact hk_odd.neg_one_pow
      rw [zpow_neg, hneg1, inv_neg, inv_one]
    rw [automorphyFactor, hdetN, hprod, one_mul, neg_one_mul] at haut
    exact (mul_eq_zero.mp (show (2 : ℂ) * f.1 z g = 0 by linear_combination -haut)).resolve_left two_ne_zero
  rw [hzero f₁, hzero f₂]

/-- **Shimizu–Bergman Holomorphic Trace Equality** (odd `[F : ℚ] ≥ 3`, `k ≥ 3`): for an
indefinite Shimura-curve `D/F` split at `τ₀` and at all finite places and any `K₁(𝔫)`-bi-invariant
test function `φ` supported on `HasOddDetOrd v₀`, the traces of `φ` on `S_k(K₁(𝔫), ψ)` and
`IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ` coincide. -/
theorem trace_cuspFormsChar_eq_trace_indefQuatFormsChar
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    (e : AdelicSplitIso D) {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (v₀ : HeightOneSpectrum (𝓞 F))
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (hodd : SupportedOnOddDet v₀ φ) :
    haveI : FiniteDimensional ℂ
        (IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)) :=
      finiteDimensional_indefQuatForms D τ₀ hsplit hcurve hg (QuatWeight.parallel k)
        (D.K1Quat e 𝔫) (isOpen_K1Quat' D e 𝔫) (isCompact_K1Quat' D e 𝔫)
    haveI : FiniteDimensional ℂ (IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ) :=
      FiniteDimensional.of_injective
        (Submodule.inclusion (inf_le_left :
          IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ ≤
            IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫)))
        (Submodule.inclusion_injective _)
    LinearMap.trace ℂ (CuspFormsChar (k : ℤ) 𝔫 ψ)
      ((gl2ConvLin (K1 𝔫) hφ).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ hf)) =
    LinearMap.trace ℂ (IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ)
      ((indefConvLin D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫)
          (isQuatTestFn_pullback D e k 𝔫 hφ)).restrict
        (fun _ hf ↦ indefConvOp_pullback_mem_indefQuatFormsChar D τ₀ hsplit e hφ hf)) := by
  by_cases hZ : ∀ ε : (𝓞 F)ˣ,
      scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k
  · choose rep hrep using fun c : NarrowRayClassGroup 𝔫 ↦ rayClassMk_surjective (narrowRayModulus 𝔫) c
    let φ' := gl2Conv (K1 𝔫) (charProjTestFn 𝔫 ψ rep) φ
    have hconv := isGL2TestFn_gl2Conv (isGL2TestFn_charProjTestFn 𝔫 ψ rep) hφ
    have hodd' : SupportedOnOddDet v₀ φ' := fun g hg' ↦ by
      have hex : ∃ x y, charProjTestFn 𝔫 ψ rep x ≠ 0 ∧ φ y ≠ 0 ∧ x * y = g := by
        by_contra hnone; push Not at hnone; apply hg'
        have hz (q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫) : charProjTestFn 𝔫 ψ rep q.out * φ (q.out⁻¹ * g) = 0 := by
          by_contra hq; simp only [mul_eq_zero, not_or] at hq
          exact hnone q.out (q.out⁻¹ * g) hq.1 hq.2 (by simp)
        simp [φ', gl2Conv, hz]
      obtain ⟨x, y, hx, hy, rfl⟩ := hex
      rw [HasOddDetOrd, detOrdAt_mul]
      exact (supportedOnEvenDet_charProjTestFn v₀ 𝔫 ψ rep x hx).add_odd (hodd y hy)
    have hnc : ∀ γ ∈ D.centerUnits, ∀ g : D.QuatAdelic,
        pullbackQuatTestFn D e k φ' (g⁻¹ * D.diagEmb γ * g) = 0 := by
      rintro _ ⟨a, rfl⟩ g
      simp only [pullbackQuatTestFn, mul_eq_zero]
      right; by_contra hne; have hodd'' := hodd' _ hne
      have hdet : (e.toMulEquiv (g⁻¹ * D.diagEmb (D.centerUnitsHom a) * g)).det =
          (Units.map (algebraMap F (New.𝔸f F)).toMonoidHom a) ^ 2 := by
        rw [e.map_nrd, map_mul, map_mul, map_inv, mul_comm (D.adelicNrd g)⁻¹ _, mul_assoc,
          inv_mul_cancel, mul_one]
        apply Units.ext; change quatNrd (quatMap (algebraMap F (New.𝔸f F)) (D.centerUnitsHom a).val) = _
        have hq : quatNrd (quatMap (algebraMap F (New.𝔸f F)) (D.centerUnitsHom a).val) =
            algebraMap F (New.𝔸f F) (D.nrd (D.centerUnitsHom a).val) := by simp [quatNrd, quatMap]
        rw [hq]; simp [QuatAlg.centerUnitsHom, quatNrd, QuaternionAlgebra.coe_algebraMap, sq]
      rw [HasOddDetOrd, detOrdAt, hdet, adicOrd_pow] at hodd''
      exact (Int.not_odd_iff_even.mpr (even_two_mul _)) (by simpa using hodd'')
    calc LinearMap.trace ℂ (CuspFormsChar (k : ℤ) 𝔫 ψ) _
        = LinearMap.trace ℂ (CuspForms (k : ℤ) (K1 𝔫))
            ((gl2ConvLin (K1 𝔫) hconv).restrict (fun _ hf ↦ gl2ConvOp_mem_cuspForms hconv hf)) :=
          trace_cuspFormsChar_eq_trace_cuspForms_charProj ψ rep hrep hφ hconv
      _ = ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ' c' :=
          (gl2_bergman_trace_eq_ellipticSum hg hk 𝔫 hZ v₀ hconv hodd').2
      _ = ∑' c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)),
            indefOrbitalTerm D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫) (pullbackQuatTestFn D e k φ') c :=
          gl2_ellipticSum_eq_indef_orbitalSum D τ₀ hcurve hg e hk 𝔫 hZ v₀ hconv hodd'
      _ = LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) (D.K1Quat e 𝔫))
            ((indefConvLin D τ₀ (QuatWeight.parallel k) (D.K1Quat e 𝔫)
                (isQuatTestFn_pullback D e k 𝔫 hconv)).restrict
              (fun _ hf ↦ indefConvOp_mem_indefQuatForms D τ₀ hsplit (QuatWeight.parallel k)
                (D.K1Quat e 𝔫) (isQuatTestFn_pullback D e k 𝔫 hconv) hf)) :=
          (trace_indefConvOp_eq_ellipticSum D τ₀ hsplit hcurve hg (QuatWeight.parallel k)
            (fun _ ↦ by dsimp [QuatWeight.parallel]; omega) hk (k : ℤ) (fun _ ↦ by simp [QuatWeight.parallel]) (D.K1Quat e 𝔫)
            (isOpen_K1Quat' D e 𝔫) (isCompact_K1Quat' D e 𝔫)
            (indefCentralCompat_parallel D τ₀ e hk 𝔫 hZ) (isQuatTestFn_pullback D e k 𝔫 hconv) hnc).2.symm
      _ = LinearMap.trace ℂ (IndefQuatFormsChar D τ₀ hsplit e k 𝔫 ψ) _ :=
          (trace_indefQuatFormsChar_eq_trace_indefQuatForms_charProj D τ₀ hsplit hcurve hg e
            (by omega : 2 ≤ k) ψ rep hrep hφ hconv).symm
  · push Not at hZ; obtain ⟨ε, hεK, hneg, hk_odd⟩ := hZ
    have := cuspFormsChar_subsingleton_of_not_hZ 𝔫 ψ hεK hneg hk_odd
    have := indefQuatFormsChar_subsingleton_of_not_hZ D τ₀ hsplit e hk 𝔫 ψ hεK hneg hk_odd
    trans 0
    · exact (congrArg (LinearMap.trace ℂ _) (Subsingleton.elim _ 0)).trans (map_zero _)
    · exact ((congrArg (LinearMap.trace ℂ _) (Subsingleton.elim _ 0)).trans (map_zero _)).symm


end Lib.HilbertGalois
