module

public import Lib.HilbertGalois.Quaternion.GL2Trichotomy
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.BergmanPoincareConv
import Lib.HilbertGalois.Quaternion.GL2EllipticOrientations
import Lib.HilbertGalois.Quaternion.GL2EllipticSupport
import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
import Lib.Speed
import TauCeti.Data.Matrix.Countable
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

/-!
# Elliptic orbital unfolding of the truncated Bergman trace (`k ≥ 3`)

Round-6 thin assembly skeleton wired to `GL2EllipticOrientations` and `GL2OrbitUnfold`:
* Uses `finite_elliptic_orbits_support`, `finite_projGamma_elliptic_stabilizer`,
  `integral_bergmanDiagArch_elliptic`, and `integral_quotMeasureSubgroup_of_finite` to establish
  global `L¹` integrability of the elliptic sum and pass `T → ∞` via DCT.
* Unfolds via `integral_projGamma_orbit_eq_stabilizer`, groups by `ConjClasses (GL₂(F)/Z_{K₁(𝔫)})`,
  and evaluates each class via `sum_elliptic_orbits_eq_gl2EllOrbitalTerm`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] in
private lemma isTotallyImaginaryElliptic_conj_iff {g γ : GL (Fin 2) F} :
    IsTotallyImaginaryElliptic (g * γ * g⁻¹) ↔ IsTotallyImaginaryElliptic γ := by
  have htr : Matrix.trace ((g * γ * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) := by
    change Matrix.trace (g.1 * γ.1 * g.inv) = Matrix.trace γ.1
    rw [Matrix.trace_mul_comm (g.1 * γ.1) g.inv, ← mul_assoc, g.inv_val, one_mul]
  have hdet : ((g * γ * g⁻¹).det : F) = (γ.det : F) := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  simp only [IsTotallyImaginaryElliptic, htr, hdet]

private lemma isTotallyImaginaryElliptic_quotConj_iff (𝔫 : (Ideal (𝓞 F))⁰)
    {γ₁ γ₂ : GL (Fin 2) F}
    (h : ConjClasses.mk (QuotientGroup.mk γ₁ : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) =
      ConjClasses.mk (QuotientGroup.mk γ₂)) :
    IsTotallyImaginaryElliptic γ₁ ↔ IsTotallyImaginaryElliptic γ₂ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
  obtain ⟨gq, hgq⟩ := h; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
  have hgq' : (QuotientGroup.mk (g * γ₁ * g⁻¹) : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) =
      QuotientGroup.mk γ₂ := by simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hgq
  obtain ⟨⟨a, ha⟩, _⟩ := QuotientGroup.eq.mp hgq'
  have hmul : γ₂ = Matrix.GeneralLinearGroup.scalar (Fin 2) a * (g * γ₁ * g⁻¹) := by
    have h1 : (g * γ₁ * g⁻¹)⁻¹ * γ₂ = Matrix.GeneralLinearGroup.scalar (Fin 2) a := ha.symm
    rw [show γ₂ = (g * γ₁ * g⁻¹) * Matrix.GeneralLinearGroup.scalar (Fin 2) a by rw [← h1, mul_inv_cancel_left]]
    apply Units.ext; ext i j
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  rw [hmul]
  refine ⟨fun h1 ↦ isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj_iff.mpr h1) a,
    fun h2 ↦ ?_⟩
  have h3 := isTotallyImaginaryElliptic_scalar_mul h2 a⁻¹
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h3
  exact isTotallyImaginaryElliptic_conj_iff.mp h3

private lemma continuous_bergmanDiagArch (k : ℕ) (γ : GL (Fin 2) F) :
    Continuous (bergmanDiagArch k γ) := by
  have hcoe : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦ (z τ : ℂ) :=
    fun τ ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply τ)
  have hsmul : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦ ((γ • z) τ : ℂ) := fun τ ↦ by
    have : (fun z : HilbertHalfSpace F ↦ ((γ • z) τ : ℂ)) =
        fun z ↦ ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) :=
      funext fun z ↦ by rw [HilbertModularForms.smul_apply]
    rw [this]; exact UpperHalfPlane.continuous_coe.comp ((continuous_const_smul _).comp (continuous_apply τ))
  have hbf : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦ bergmanFactor1D k (z τ) ((γ • z) τ) :=
    fun τ ↦ Continuous.zpow₀ (((hcoe τ).sub (Complex.continuous_conj.comp (hsmul τ))).div_const _) _
      fun z ↦ Or.inl <| div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hden : ∀ τ, Continuous fun z : HilbertHalfSpace F ↦ (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) ^ (-(k : ℤ)) :=
    fun τ ↦ Continuous.zpow₀ ((continuous_const.mul (hcoe τ)).add continuous_const) _
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have him : Continuous (prodIm (F := F)) := by unfold prodIm; fun_prop
  have hbk : Continuous fun z : HilbertHalfSpace F ↦ bergmanKernel F k z (γ • z) := by unfold bergmanKernel; fun_prop
  have haut : Continuous fun z : HilbertHalfSpace F ↦ automorphyFactor (k : ℤ) γ z := by unfold automorphyFactor; fun_prop
  exact (hbk.mul (Complex.continuous_conj.comp haut)).mul ((Complex.continuous_ofReal.comp him).pow k)

private def ellIntegrand (P : PolarizationData F) (k : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F)
    (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) : ℂ :=
  if IsTotallyImaginaryElliptic y.out.1 then bergmanDiag P k φ c y.out.1 z else 0

private lemma ellIntegrand_smul (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫)
    (z : HilbertHalfSpace F) :
    ellIntegrand P k φ c (δ • y) (δ • z) = ellIntegrand P k φ c y z := by
  have hδ_smul_z : δ • z = δ.out.1 • z := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  have hδ_pos : δ.out.1 ∈ GL2Plus F := ((mem_Gamma_iff P 𝔫 c).mp δ.out.2).1
  have hγ'_pos : δ.out.1 * y.out.1 * δ.out.1⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]
    exact mem_GL2Plus_iff.mp y.out.2
  let γ' : GL2Plus F := ⟨δ.out.1 * y.out.1 * δ.out.1⁻¹, hγ'_pos⟩
  have hδy_mk : δ • y = QuotientGroup.mk γ' := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' y]
    rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) γ'
  have ha_mem : a.1.1 ∈ gl2CenterUnitsIn 𝔫 := Subgroup.mem_subgroupOf.mp a.2
  have hdy_out : (δ • y).out.1 = γ'.1 * a.1.1 := by
    rw [hδy_mk]; exact congrArg Subtype.val ha
  have hconj_eq : ConjClasses.mk (QuotientGroup.mk (δ • y).out.1 : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) =
      ConjClasses.mk (QuotientGroup.mk y.out.1) := by
    rw [hdy_out, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ha_mem, mul_one]
    exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨QuotientGroup.mk δ.out.1, by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]⟩)).symm
  have hell_iff : IsTotallyImaginaryElliptic (δ • y).out.1 ↔ IsTotallyImaginaryElliptic y.out.1 :=
    isTotallyImaginaryElliptic_quotConj_iff 𝔫 hconj_eq
  dsimp only [ellIntegrand]
  by_cases hy : IsTotallyImaginaryElliptic y.out.1
  · have hy' : IsTotallyImaginaryElliptic (γ'.1 * a.1.1) := hdy_out ▸ hell_iff.mpr hy
    rw [hδ_smul_z, hdy_out]; simp only [hy, hy', ↓reduceIte]
    obtain ⟨⟨α, hα⟩, haK⟩ := id ha_mem
    have hcomm : diagEmb a.1.1 * componentRep P c = componentRep P c * diagEmb a.1.1 := by
      rw [← hα]; apply Units.ext; ext i j
      simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal,
        Matrix.diagonal_mul, mul_comm]
    have hφ_a : φ ((componentRep P c)⁻¹ * diagEmb (γ'.1 * a.1.1) * componentRep P c) =
        φ ((componentRep P c)⁻¹ * diagEmb γ'.1 * componentRep P c) := by
      rw [map_mul, show (componentRep P c)⁻¹ * (diagEmb γ'.1 * diagEmb a.1.1) * componentRep P c =
          ((componentRep P c)⁻¹ * diagEmb γ'.1 * componentRep P c) * diagEmb a.1.1 by
        calc _ = (componentRep P c)⁻¹ * diagEmb γ'.1 * (diagEmb a.1.1 * componentRep P c) := by group
          _ = (componentRep P c)⁻¹ * diagEmb γ'.1 * (componentRep P c * diagEmb a.1.1) := by rw [hcomm]
          _ = _ := by group]
      exact hφ.2.1 _ haK _
    rw [bergmanDiag, bergmanDiag, hφ_a, bergmanDiagArch_mul_center 𝔫 hZ hγ'_pos ha_mem]
    exact bergmanDiag_conj_smul P k 𝔫 hφ c δ.out.2 y.out.2 z
  · simp only [hy, hell_iff, ↓reduceIte]

omit [IsTotallyReal F] in
private lemma countable_gl2PlusQuot (𝔫 : (Ideal (𝓞 F))⁰) :
    Countable (GL2PlusQuot 𝔫) := by
  have hF : Countable F := by
    let b := Module.Basis.ofVectorSpace ℚ F
    have : Finite (Module.Basis.ofVectorSpaceIndex ℚ F) := Module.Finite.finite_basis b
    exact Function.Injective.countable b.equivFun.injective
  have hM : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstance
  have hGL : Countable (GL (Fin 2) F) :=
    Function.Injective.countable (f := fun g : GL (Fin 2) F ↦ (g.1, g⁻¹.1))
      fun g₁ g₂ h ↦ Units.ext (Prod.ext_iff.mp h).1
  exact Quotient.countable

private noncomputable def orbitSigmaEquiv (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    (Σ o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫),
      MulAction.orbit (projGamma P 𝔫 c) o.out) ≃ GL2PlusQuot 𝔫 where
  toFun p := p.2.1
  invFun y := ⟨Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) y,
    ⟨y, (MulAction.orbitRel_apply).mp
      ((MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)).symm
        (Quotient.exact (Quotient.out_eq _)))⟩⟩
  left_inv := fun ⟨o, ⟨y, hy⟩⟩ ↦ by
    have hq : Quotient.mk (MulAction.orbitRel (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) y = o :=
      (Quotient.sound ((MulAction.orbitRel_apply).mpr hy)).trans (Quotient.out_eq o)
    cases hq; rfl
  right_inv _ := rfl

private lemma integral_elliptic_global (P : PolarizationData F)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F) :
    Integrable (fun z ↦ bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z *
        ((prodIm z) ^ k : ℂ)) (hilbertQuotMeasure P 𝔫 c) ∧
      ∫ z, bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z *
          ((prodIm z) ^ k : ℂ) ∂(hilbertQuotMeasure P 𝔫 c) =
        ∑ o ∈ (finite_elliptic_orbits_support P 𝔫 hφ c).toFinset,
          (Nat.card (MulAction.stabilizer (projGamma P 𝔫 c) o.out) : ℂ)⁻¹ *
            φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) *
            ∏ τ : InfinitePlace F,
              ellOrbital1D k (ellOrientSign o.out.out.1 τ * ellAngle o.out.out.1 τ) := by
  have : Countable (GL2PlusQuot 𝔫) := countable_gl2PlusQuot 𝔫
  let O_fin := (finite_elliptic_orbits_support P 𝔫 hφ c).toFinset
  let g_c : HilbertHalfSpace F → ℂ := fun z ↦
    bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ)
  let orbSum (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫))
      (z : HilbertHalfSpace F) : ℂ :=
    ∑' w : MulAction.orbit (projGamma P 𝔫 c) o.out, ellIntegrand P k φ c w.1 z
  have h_eq (z : HilbertHalfSpace F) : g_c z = ∑ o ∈ O_fin, orbSum o z := by
    have hnorm := summable_bergmanPoincareKernel_norm P hk 𝔫 hφ c c z z
    have hsumm_raw : Summable fun γ : GL2PlusQuot 𝔫 ↦
        if IsTotallyImaginaryElliptic γ.out.1 then
          φ ((componentRep P c)⁻¹ * diagEmb γ.out.1 * componentRep P c) *
            bergmanKernel F k z (γ.out.1 • z) * conj (automorphyFactor (k : ℤ) γ.out.1 z)
        else 0 := by
      refine Summable.of_norm_bounded hnorm fun γ ↦ ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    have hsumm_ell : Summable fun γ : GL2PlusQuot 𝔫 ↦ ellIntegrand P k φ c γ z := by
      refine (hsumm_raw.mul_right ((prodIm z) ^ k : ℂ)).congr fun γ ↦ ?_
      dsimp only [ellIntegrand, bergmanDiag, bergmanDiagArch]; split_ifs <;> ring
    have hg_tsum : g_c z = ∑' γ : GL2PlusQuot 𝔫, ellIntegrand P k φ c γ z := by
      dsimp only [g_c, bergmanPoincareKernelOn]
      rw [← hsumm_raw.tsum_mul_right]
      refine tsum_congr fun γ ↦ ?_
      dsimp only [ellIntegrand, bergmanDiag, bergmanDiagArch]; split_ifs <;> ring
    let e := orbitSigmaEquiv P 𝔫 c
    have he_app : ∀ p, e p = p.2.1 := fun _ ↦ rfl
    rw [hg_tsum, ← e.tsum_eq]
    simp_rw [he_app]
    have hsumm_sigma : Summable fun p : Σ o :
        MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫),
        MulAction.orbit (projGamma P 𝔫 c) o.out ↦ ellIntegrand P k φ c p.2.1 z :=
      hsumm_ell.comp_injective e.injective
    rw [hsumm_sigma.tsum_sigma' fun o ↦
      hsumm_sigma.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2]
    refine tsum_eq_sum fun o ho ↦ ?_
    have ho_zero : ∀ w : MulAction.orbit (projGamma P 𝔫 c) o.out,
        ellIntegrand P k φ c w.1 z = 0 := fun w ↦ by
      obtain ⟨δ, hδ⟩ := w.2
      have hsm : ellIntegrand P k φ c (δ • o.out) z = ellIntegrand P k φ c o.out (δ⁻¹ • z) := by
        simpa only [smul_inv_smul] using ellIntegrand_smul P 𝔫 hZ hφ c δ o.out (δ⁻¹ • z)
      rw [← hδ, hsm]
      have hnot : ¬ (IsTotallyImaginaryElliptic o.out.out.1 ∧
          φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) ≠ 0) :=
        fun h ↦ ho ((Set.Finite.mem_toFinset _).mpr h)
      dsimp only [ellIntegrand, bergmanDiag]
      by_cases h1 : IsTotallyImaginaryElliptic o.out.out.1
      · have h2 : φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) = 0 :=
          not_not.mp fun hne ↦ hnot ⟨h1, hne⟩
        simp only [h1, ↓reduceIte, h2, zero_mul]
      · simp only [h1, ↓reduceIte]
    simp only [ho_zero, tsum_zero]
  have hmeas_y : ∀ y : GL2PlusQuot 𝔫, Measurable (ellIntegrand P k φ c y) := fun y ↦ by
    by_cases hy : IsTotallyImaginaryElliptic y.out.1
    · have hfn : ellIntegrand P k φ c y = fun z ↦
          φ ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) * bergmanDiagArch k y.out.1 z :=
        funext fun z ↦ by dsimp only [ellIntegrand, bergmanDiag]; simp only [hy, ↓reduceIte]
      rw [hfn]; exact (continuous_const.mul (continuous_bergmanDiagArch k y.out.1)).measurable
    · have hfn : ellIntegrand P k φ c y = fun _ ↦ 0 :=
        funext fun z ↦ by dsimp only [ellIntegrand]; simp only [hy, ↓reduceIte]
      rw [hfn]; exact measurable_const
  have h_orb (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) (ho : o ∈ O_fin) :
      Integrable (orbSum o) (hilbertQuotMeasure P 𝔫 c) ∧
        ∫ z, orbSum o z ∂(hilbertQuotMeasure P 𝔫 c) =
          (Nat.card (MulAction.stabilizer (projGamma P 𝔫 c) o.out) : ℂ)⁻¹ *
            φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) *
            ∏ τ : InfinitePlace F,
              ellOrbital1D k (ellOrientSign o.out.out.1 τ * ellAngle o.out.out.1 τ) := by
    have ho_mem := (Set.Finite.mem_toFinset _).mp ho
    have harch := integral_bergmanDiagArch_elliptic hk ho_mem.1
    have h_eq_fn : ellIntegrand P k φ c o.out = fun z ↦
        φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) *
          bergmanDiagArch k o.out.out.1 z :=
      funext fun z ↦ by dsimp only [ellIntegrand, bergmanDiag]; simp only [ho_mem.1, ↓reduceIte]
    have hvol_int : Integrable (ellIntegrand P k φ c o.out) volume := by
      rw [h_eq_fn]; exact harch.1.const_mul _
    have : Finite (MulAction.stabilizer (projGamma P 𝔫 c) o.out) :=
      finite_projGamma_elliptic_stabilizer P 𝔫 c o.out ho_mem.1
    have hstab_inv : ∀ s : MulAction.stabilizer (projGamma P 𝔫 c) o.out, ∀ z,
        ellIntegrand P k φ c o.out (s • z) = ellIntegrand P k φ c o.out z := fun s z ↦ by
      rw [← ellIntegrand_smul P 𝔫 hZ hφ c s.1 o.out z, s.2]; rfl
    have hquot := integral_quotMeasureSubgroup_of_finite P 𝔫 c
      (MulAction.stabilizer (projGamma P 𝔫 c) o.out) (hmeas_y o.out) hstab_inv
    have hunf := integral_projGamma_orbit_eq_stabilizer P 𝔫 c hmeas_y
      (ellIntegrand_smul P 𝔫 hZ hφ c) o.out (Or.inr (hquot.1.mpr hvol_int))
    refine ⟨hunf.2.1, ?_⟩
    rw [hunf.2.2.2, hquot.2, h_eq_fn, integral_const_mul, harch.2, ← mul_assoc]
  refine ⟨(integrable_finsetSum _ fun o ho ↦ (h_orb o ho).1).congr (ae_of_all _ fun z ↦ (h_eq z).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ h_eq), integral_finsetSum _ fun o ho ↦ (h_orb o ho).1]
  exact Finset.sum_congr rfl fun o ho ↦ (h_orb o ho).2

/-- For `k ≥ 3`, the totally imaginary elliptic contribution to the truncated diagonal Bergman
integral over `siegelTruncSet P c T` converges as `T → ∞` to `∑' c', gl2EllOrbitalTerm k 𝔫 φ c'`. -/
theorem tendsto_truncated_bergman_elliptic (P : PolarizationData F)
    {k : ℕ} (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) :
    Tendsto
      (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
      atTop
      (nhds (∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫),
        gl2EllOrbitalTerm k 𝔫 φ c')) := by
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  let orbTerm (c : NarrowClassGroup F)
      (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) : ℂ :=
    (Nat.card (MulAction.stabilizer (projGamma P 𝔫 c) o.out) : ℂ)⁻¹ *
      φ ((componentRep P c)⁻¹ * diagEmb o.out.out.1 * componentRep P c) *
      ∏ τ : InfinitePlace F,
        ellOrbital1D k (ellOrientSign o.out.out.1 τ * ellAngle o.out.out.1 τ)
  let O_fin (c : NarrowClassGroup F) :
      Finset (MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) :=
    (finite_elliptic_orbits_support P 𝔫 hφ c).toFinset
  let classOf {c : NarrowClassGroup F}
      (o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)) :
      ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) :=
    ConjClasses.mk (QuotientGroup.mk o.out.out.1)
  have h_global (c : NarrowClassGroup F) := integral_elliptic_global P hk 𝔫 hZ hφ c
  have h_tendsto_c (c : NarrowClassGroup F) :
      Tendsto (fun T : ℝ ↦
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
        atTop (nhds (∑ o ∈ O_fin c, orbTerm c o)) := by
    let g_c : HilbertHalfSpace F → ℂ := fun z ↦
      bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ)
    have hg_int : Integrable g_c (hilbertQuotMeasure P 𝔫 c) := (h_global c).1
    rw [← (h_global c).2]
    rw [show (fun T : ℝ ↦ ∫ z in siegelTruncSet P c T, g_c z ∂(hilbertQuotMeasure P 𝔫 c)) =
        fun T : ℝ ↦ ∫ z, (siegelTruncSet P c T).indicator g_c z ∂(hilbertQuotMeasure P 𝔫 c) from
      funext fun T ↦ (integral_indicator (measurableSet_siegelTruncSet P c T)).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g_c z‖)
      (Eventually.of_forall fun T ↦ hg_int.aestronglyMeasurable.indicator (measurableSet_siegelTruncSet P c T))
      (Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _)
      hg_int.norm (ae_of_all _ fun z ↦ ?_)
    obtain ⟨T₀, hT₀⟩ := exists_mem_siegelTruncSet P c z
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop T₀).mono fun T hT ↦
      (Set.indicator_of_mem (hT₀ T hT) g_c).symm)
  have h_tendsto_sum :
      Tendsto (fun T : ℝ ↦ ∑' c : NarrowClassGroup F,
        ∫ z in siegelTruncSet P c T,
          bergmanPoincareKernelOn P k 𝔫 φ IsTotallyImaginaryElliptic c z * ((prodIm z) ^ k : ℂ)
            ∂(hilbertQuotMeasure P 𝔫 c))
        atTop (nhds (∑ c : NarrowClassGroup F, ∑ o ∈ O_fin c, orbTerm c o)) := by
    simp_rw [tsum_fintype]; exact tendsto_finsetSum Finset.univ fun c _ ↦ h_tendsto_c c
  let C_all := (Finset.univ.biUnion fun c ↦ (O_fin c).image classOf) ∪
    (finite_support_gl2EllOrbitalTerm k 𝔫 hφ).toFinset
  have h_ell_eq {c : NarrowClassGroup F} {o : MulAction.orbitRel.Quotient (projGamma P 𝔫 c) (GL2PlusQuot 𝔫)}
      {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)} (ho : classOf o = c') :
      IsTotallyImaginaryElliptic o.out.out.1 ↔ IsTotallyImaginaryElliptic c'.out.out :=
    isTotallyImaginaryElliptic_quotConj_iff 𝔫
      (by rw [QuotientGroup.out_eq', show ConjClasses.mk c'.out = c' from c'.out_eq']; exact ho)
  have h_term (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫)) :
      gl2EllOrbitalTerm k 𝔫 φ c' =
        ∑ c : NarrowClassGroup F, ∑ o ∈ (O_fin c).filter (fun o ↦ classOf o = c'), orbTerm c o := by
    by_cases hc' : IsTotallyImaginaryElliptic c'.out.out
    · rw [← sum_elliptic_orbits_eq_gl2EllOrbitalTerm P hk 𝔫 hZ hφ c' hc', tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      let S_c := ((O_fin c).filter (fun o ↦ classOf o = c')).subtype (fun o ↦ classOf o = c')
      rw [tsum_eq_sum (s := S_c) fun o ho ↦ ?_]
      · exact Finset.sum_nbij (s := S_c) (t := (O_fin c).filter (fun o ↦ classOf o = c'))
          (fun o ↦ o.1) (fun _ h ↦ Finset.mem_subtype.mp h) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun o ho ↦ ⟨⟨o, (Finset.mem_filter.mp ho).2⟩, Finset.mem_subtype.mpr ho, rfl⟩) (fun _ _ ↦ rfl)
      · have ho_not : o.1 ∉ O_fin c := fun hm ↦ ho (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hm, o.2⟩))
        have hφ0 : φ ((componentRep P c)⁻¹ * diagEmb o.1.out.out.1 * componentRep P c) = 0 := by
          by_contra hne
          exact ho_not ((Set.Finite.mem_toFinset _).mpr ⟨(h_ell_eq o.2).mpr hc', hne⟩)
        simp [hφ0]
    · rw [show gl2EllOrbitalTerm k 𝔫 φ c' = 0 by simp [gl2EllOrbitalTerm, hc']]; symm
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun o ho ↦ ?_
      exact absurd ((h_ell_eq (Finset.mem_filter.mp ho).2).mp
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp ho).1).1) hc'
  have h_eq_rhs : ∑ c : NarrowClassGroup F, ∑ o ∈ O_fin c, orbTerm c o =
      ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' := by
    calc ∑ c : NarrowClassGroup F, ∑ o ∈ O_fin c, orbTerm c o
        = ∑ c : NarrowClassGroup F, ∑ c' ∈ C_all,
            ∑ o ∈ (O_fin c).filter (fun o ↦ classOf o = c'), orbTerm c o :=
          Finset.sum_congr rfl fun c _ ↦ (Finset.sum_fiberwise_of_maps_to (fun o ho ↦
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ ho⟩)) _).symm
      _ = ∑ c' ∈ C_all, ∑ c : NarrowClassGroup F,
            ∑ o ∈ (O_fin c).filter (fun o ↦ classOf o = c'), orbTerm c o := Finset.sum_comm
      _ = ∑ c' ∈ C_all, gl2EllOrbitalTerm k 𝔫 φ c' :=
          Finset.sum_congr rfl fun c' _ ↦ (h_term c').symm
      _ = ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), gl2EllOrbitalTerm k 𝔫 φ c' :=
          (tsum_eq_sum fun c' hc' ↦ by_contra fun hne ↦
            hc' (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hne))).symm
  rwa [h_eq_rhs] at h_tendsto_sum

end Lib.HilbertGalois
