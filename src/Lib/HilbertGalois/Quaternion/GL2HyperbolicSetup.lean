module

public import Lib.HilbertGalois.Quaternion.GL2HyperbolicDiag
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Vanishing of `F`-split hyperbolic orbits in the truncated Bergman trace (`g ≥ 2, k ≥ 3`)

Round-6 thin assembly skeleton wired to `GL2HyperbolicOrbit` and `GL2MixedIntegrability`:
* For `T > N(periodIdeal P c)`, splits `1_{siegelTruncSet P c T} = 1_{hypTruncDomain P c γ T} -
  ∑_{κ : γ • κ ≠ κ} 1_{cuspHoroball P c κ T}` (disjoint via `siegelHeightCusp_mul_le`).
* The `hypTruncDomain` sum unfolds via `integral_projGamma_orbit_eq_stabilizer` and vanishes
  identically (`integral_hypTruncDomain_eq_zero`).
* The horoball difference unfolds over the finitely many cusp orbits (`finite_cuspOrbits`) and
  tends to `0` as `T → ∞` via `tendsto_lintegral_cuspHoroball_offDiag_zero`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma countable_gl2PlusQuot (𝔫 : (Ideal (𝓞 F))⁰) : Countable (GL2PlusQuot 𝔫) := by
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
  have : Countable (Matrix (Fin 2) (Fin 2) F) := Countable.of_equiv (Fin 2 → Fin 2 → F) (Equiv.refl _)
  have : Countable (GL (Fin 2) F) := Function.Injective.countable Units.val_injective
  exact Function.Surjective.countable QuotientGroup.mk_surjective

omit [IsTotallyReal F] in
lemma countable_p1Cusp : Countable (P1Cusp F) := by
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
  exact Function.Surjective.countable Quot.mk_surjective

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
private lemma continuous_fintype_prod {X ι M : Type*} [TopologicalSpace X] [Fintype ι]
    [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : ι → X → M) (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∏ i : ι, f i x := by
  have h (s : Finset ι) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s his ih => simp_rw [Finset.prod_insert his]; exact (hf i).mul ih
  exact h Finset.univ

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
lemma tendsto_sum_univ {α ι M : Type*} [Fintype ι] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {l : Filter α} {f : ι → α → M} {a : ι → M}
    (hf : ∀ i, Tendsto (f i) l (𝓝 (a i))) : Tendsto (fun x ↦ ∑ i : ι, f i x) l (𝓝 (∑ i : ι, a i)) := by
  have h (s : Finset ι) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert i s his ih => simp_rw [Finset.sum_insert his]; exact (hf i).add ih
  exact h Finset.univ

noncomputable def orbitSigmaEquiv (G Y : Type*) [Group G] [MulAction G Y] :
    (Σ o : MulAction.orbitRel.Quotient G Y, MulAction.orbit G o.out) ≃ Y :=
  (Equiv.sigmaCongrRight fun o ↦ Equiv.subtypeEquivRight fun y ↦ by
    have : (y ∈ MulAction.orbit G o.out) ↔ (MulAction.orbitRel G Y) y o.out := Iff.rfl
    rw [this]; conv_rhs => rw [← Quotient.out_eq o]
    exact (Quotient.eq (r := MulAction.orbitRel G Y)).symm).trans
    (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel G Y)))

lemma continuous_bergmanDiagArch (k : ℕ) (γ : GL (Fin 2) F) : Continuous (bergmanDiagArch k γ) := by
  have hcoe (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦ (z τ : ℂ) :=
    UpperHalfPlane.continuous_coe.comp (continuous_apply τ)
  have hsmul (τ : InfinitePlace F) : Continuous fun z : HilbertHalfSpace F ↦ ((γ • z) τ : ℂ) := by
    have : (fun z : HilbertHalfSpace F ↦ ((γ • z) τ : ℂ)) =
        fun z ↦ ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) := funext fun z ↦ by rw [HilbertModularForms.smul_apply]
    rw [this]; exact UpperHalfPlane.continuous_coe.comp ((continuous_const_smul (toGLReal τ γ)).comp (continuous_apply τ))
  have hbf (τ) : Continuous fun z : HilbertHalfSpace F ↦ bergmanFactor1D k (z τ) ((γ • z) τ) :=
    Continuous.zpow₀ (((hcoe τ).sub (Complex.continuous_conj.comp (hsmul τ))).div_const _) (-(k : ℤ))
      fun z ↦ Or.inl <| div_ne_zero (sub_conj_ne_zero (z τ) ((γ • z) τ)) (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hden (τ) : Continuous fun z : HilbertHalfSpace F ↦ (UpperHalfPlane.denom (toGLReal τ γ) (z τ)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ ((continuous_const.mul (hcoe τ)).add continuous_const) (-(k : ℤ))
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  exact ((continuous_const.mul (continuous_fintype_prod _ hbf)).mul
    (Complex.continuous_conj.comp (continuous_const.mul (continuous_fintype_prod _ hden)))).mul
    ((Complex.continuous_ofReal.comp (continuous_fintype_prod _ fun τ ↦
      UpperHalfPlane.continuous_im.comp (continuous_apply τ))).pow k)

lemma continuous_siegelHeightAt (P : PolarizationData F) (c : NarrowClassGroup F)
    {x y : F} (hxy : x ≠ 0 ∨ y ≠ 0) : Continuous fun z : HilbertHalfSpace F ↦ siegelHeightAt P c z x y := by
  have hprod : Continuous (prodIm (F := F)) := by unfold prodIm; fun_prop
  have hden : Continuous fun z : HilbertHalfSpace F ↦
      ∏ τ : InfinitePlace F, Complex.normSq ((realEmb τ x : ℂ) * (z τ : ℂ) + (realEmb τ y : ℂ)) := by fun_prop
  refine (hprod.mul continuous_const).div hden fun z ↦ Finset.prod_ne_zero_iff.mpr fun τ _ ↦
    (Complex.normSq_pos.mpr fun h0 ↦ ?_).ne'
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, UpperHalfPlane.coe_im, Complex.zero_im] at him
  rcases hxy with hx | hy
  · exact mul_ne_zero ((map_ne_zero (realEmb τ)).mpr hx) (z τ).im_pos.ne' him
  · have hre := congrArg Complex.re h0
    have hx0 : realEmb τ x = 0 := (mul_eq_zero.mp him).resolve_right (z τ).im_pos.ne'
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hx0, zero_mul, sub_self, zero_add, Complex.zero_re] at hre
    exact (map_ne_zero (realEmb τ)).mpr hy hre

omit [NumberField F] [IsTotallyReal F] in
private lemma charpoly_fin_two_eq_iff (A : Matrix (Fin 2) (Fin 2) F) (μ₁ μ₂ : F) :
    A.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) ↔
      A.trace = μ₁ + μ₂ ∧ A.det = μ₁ * μ₂ := by
  rw [Matrix.charpoly_fin_two]
  refine ⟨fun h ↦ ?_, fun ⟨htr, hdet⟩ ↦ by rw [htr, hdet, map_add, map_mul]; ring⟩
  have h0 := congrArg (Polynomial.eval 0) h; have h1 := congrArg (fun p : Polynomial F ↦ p.coeff 1) h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    one_ne_zero, sub_mul, mul_sub, Polynomial.coeff_X_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul] at h1
  norm_num at h0 h1; exact ⟨by linear_combination -h1, h0⟩

omit [IsTotallyReal F] in
private lemma isHyperbolicGL2_conj_iff {g γ : GL (Fin 2) F} : IsHyperbolicGL2 (g * γ * g⁻¹) ↔ IsHyperbolicGL2 γ := by
  have hplus : g * γ * g⁻¹ ∈ GL2Plus F ↔ γ ∈ GL2Plus F := by
    simp only [mem_GL2Plus_iff, map_mul, map_inv, mul_inv_cancel_comm]
  have htr : ((g * γ * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).trace = γ.1.trace := by
    change Matrix.trace (g.1 * γ.1 * g.inv) = Matrix.trace γ.1
    rw [Matrix.trace_mul_comm (g.1 * γ.1) g.inv, ← mul_assoc, g.inv_val, one_mul]
  have hdet : ((g * γ * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = γ.1.det := by
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using
      congrArg Units.val (by simp [mul_inv_cancel_comm] : (g * γ * g⁻¹).det = γ.det)
  have hcp : (g * γ * g⁻¹ : GL (Fin 2) F).1.charpoly = γ.1.charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]
  simp only [IsHyperbolicGL2, hplus, hcp]

private lemma isHyperbolicGL2_scalar_mul_imp {γ : GL (Fin 2) F} (hγ : IsHyperbolicGL2 γ) (a : Fˣ) :
    IsHyperbolicGL2 (γ * Matrix.GeneralLinearGroup.scalar (Fin 2) a) := by
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) a
  have hsmul : (γ * s).1 = (a : F) • γ.1 := by ext i j; simp [s, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [mem_GL2Plus_iff, map_mul, Matrix.GeneralLinearGroup.det_scalar, NumberField.isTotallyPositive_iff]
    intro τ hτ; change 0 < realEmb τ ((γ.det : F) * (a : F) ^ Fintype.card (Fin 2))
    rw [map_mul, map_pow, Fintype.card_fin]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ.1) τ hτ)
      (sq_pos_of_ne_zero ((map_ne_zero (realEmb τ)).mpr a.ne_zero))
  · obtain ⟨μ₁, μ₂, hne, hcp⟩ := hγ.2
    obtain ⟨htr, hdet⟩ := (charpoly_fin_two_eq_iff γ.1 μ₁ μ₂).mp hcp
    exact ⟨(a : F) * μ₁, (a : F) * μ₂, fun h0 ↦ hne (mul_left_cancel₀ a.ne_zero h0),
      (charpoly_fin_two_eq_iff (γ * s).1 _ _).mpr ⟨by rw [hsmul, Matrix.trace_smul, htr, smul_eq_mul]; ring,
        by rw [hsmul, Matrix.det_smul, Fintype.card_fin, hdet]; ring⟩⟩

omit [IsTotallyReal F] in
lemma gl2PlusQuot_smul_eq (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) :
    ∃ a ∈ gl2CenterUnitsIn 𝔫, (δ • y).out.1 = (δ.out.1 * y.out.1 * δ.out.1⁻¹) * a := by
  let γ' : GL2Plus F := ⟨δ.out.1 * y.out.1 * δ.out.1⁻¹, by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp y.out.2⟩
  have hδy_mk : δ • y = QuotientGroup.mk γ' := by
    (conv_lhs => rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' y]); rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫).subgroupOf (GL2Plus F)) γ'
  exact ⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2, by rw [hδy_mk]; exact congrArg Subtype.val ha⟩

lemma isHyperbolicGL2_smul_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) :
    IsHyperbolicGL2 (δ • y).out.1 ↔ IsHyperbolicGL2 y.out.1 := by
  obtain ⟨a, ⟨⟨α, hα⟩, _⟩, hdy⟩ := gl2PlusQuot_smul_eq P 𝔫 c δ y; rw [hdy, ← hα]
  refine ⟨fun h ↦ ?_, fun h ↦ isHyperbolicGL2_scalar_mul_imp (isHyperbolicGL2_conj_iff.mpr h) α⟩
  have h1 := isHyperbolicGL2_scalar_mul_imp h α⁻¹
  rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h1; exact isHyperbolicGL2_conj_iff.mp h1

lemma bergmanDiag_gl2PlusQuot_smul (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) :
    bergmanDiag P k φ c (δ • y).out.1 (δ • z) = bergmanDiag P k φ c y.out.1 z := by
  have hδ_z : δ • z = δ.out.1 • z := by (conv_lhs => rw [← QuotientGroup.out_eq' δ]); rfl
  have hγ'_pos : δ.out.1 * y.out.1 * δ.out.1⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp only [map_mul, map_inv, mul_inv_cancel_comm]; exact mem_GL2Plus_iff.mp y.out.2
  obtain ⟨a, ⟨⟨α, hα⟩, haK⟩, hdy⟩ := gl2PlusQuot_smul_eq P 𝔫 c δ y
  have hcomm : diagEmb a * componentRep P c = componentRep P c * diagEmb a := by
    rw [← hα]; apply Units.ext; ext i j; simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have hφ_a : φ ((componentRep P c)⁻¹ * diagEmb ((δ.out.1 * y.out.1 * δ.out.1⁻¹) * a) * componentRep P c) =
      φ ((componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) * componentRep P c) := by
    rw [map_mul, show (componentRep P c)⁻¹ * (diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) * diagEmb a) *
        componentRep P c = ((componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) *
        componentRep P c) * diagEmb a by
      calc _ = (componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) * (diagEmb a * componentRep P c) := by group
        _ = (componentRep P c)⁻¹ * diagEmb (δ.out.1 * y.out.1 * δ.out.1⁻¹) * (componentRep P c * diagEmb a) := by rw [hcomm]
        _ = _ := by group]
    exact hφ.2.1 _ haK _
  rw [hδ_z, hdy]; simp only [bergmanDiag, hφ_a, bergmanDiagArch_mul_center 𝔫 hZ hγ'_pos ⟨⟨α, hα⟩, haK⟩]
  exact bergmanDiag_conj_smul P k 𝔫 hφ c δ.out.2 y.out.2 z

omit [IsTotallyReal F] in
private lemma scalar_smul_p1Cusp (α : Fˣ) (κ : P1Cusp F) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) α • κ = κ := by
  induction κ using Quotient.inductionOn' with
  | h v =>
    apply Quotient.sound; change _ * _ = _ * _
    simp only [cuspRowAct, show (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹ from
        inv_eq_of_mul_eq_one_left (by ext i j; simp), Matrix.GeneralLinearGroup.coe_scalar]; simp; ring

lemma hypTruncDomain_smul_iff (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) (T : ℝ) (z : HilbertHalfSpace F) :
    δ • z ∈ hypTruncDomain P c (δ • y).out.1 T ↔ z ∈ hypTruncDomain P c y.out.1 T := by
  have hδ_z : δ • z = δ.out.1 • z := by (conv_lhs => rw [← QuotientGroup.out_eq' δ]); rfl
  obtain ⟨a, ⟨⟨α, hα⟩, _⟩, hdy⟩ := gl2PlusQuot_smul_eq P 𝔫 c δ y
  have hfix (κ : P1Cusp F) : (δ • y).out.1 • κ = κ ↔ y.out.1 • (δ.out.1⁻¹ • κ) = δ.out.1⁻¹ • κ := by
    rw [hdy, mul_smul, ← hα, scalar_smul_p1Cusp, mul_smul, mul_smul]
    exact ⟨fun h ↦ by simpa [inv_smul_smul] using congrArg (δ.out.1⁻¹ • ·) h, fun h ↦ by rw [h, smul_inv_smul]⟩
  have hht (κ : P1Cusp F) : siegelHeightCusp P c (δ.out.1 • z) κ = siegelHeightCusp P c z (δ.out.1⁻¹ • κ) := by
    simpa [smul_inv_smul] using siegelHeightCusp_smul P 𝔫 c δ.out.2 z (δ.out.1⁻¹ • κ)
  rw [hδ_z]; refine ⟨fun hz κ hk ↦ ?_, fun hz κ hk ↦ by rw [hht κ]; exact hz _ ((hfix κ).mp hk)⟩
  simpa [hht (δ.out.1 • κ), inv_smul_smul] using hz (δ.out.1 • κ) ((hfix (δ.out.1 • κ)).mpr (by simpa using hk))

omit [IsTotallyReal F] in
lemma exists_gl2Plus_cuspOfBottomRow (κ : P1Cusp F) :
    ∃ σ : GL (Fin 2) F, σ ∈ GL2Plus F ∧ cuspOfBottomRow σ = κ := by
  let x := κ.out.1.1; let y := κ.out.1.2; have hxy := κ.out.2
  have hmk : Quotient.mk (p1CuspSetoid F) κ.out = κ := Quotient.out_eq κ
  by_cases hx : x = 0
  · have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr hx)
    refine ⟨Matrix.GeneralLinearGroup.mk'' !![y⁻¹, 0; x, y] (by simp [Matrix.det_fin_two, hy]), ?_, ?_⟩
    · rw [mem_GL2Plus_iff, show (Matrix.GeneralLinearGroup.mk'' !![y⁻¹, 0; x, y]
          (by simp [Matrix.det_fin_two, hy])).det = 1 by apply Units.ext; simp [Matrix.det_fin_two, hy]]
      exact NumberField.isTotallyPositive_one
    · rw [← hmk]; apply Quotient.sound; change _ * _ = _ * _; simp [Matrix.GeneralLinearGroup.val_mk'', x, y]
  · refine ⟨Matrix.GeneralLinearGroup.mk'' !![0, -x⁻¹; x, y] (by simp [Matrix.det_fin_two, hx]), ?_, ?_⟩
    · rw [mem_GL2Plus_iff, show (Matrix.GeneralLinearGroup.mk'' !![0, -x⁻¹; x, y]
          (by simp [Matrix.det_fin_two, hx])).det = 1 by apply Units.ext; simp [Matrix.det_fin_two, hx]]
      exact NumberField.isTotallyPositive_one
    · rw [← hmk]; apply Quotient.sound; change _ * _ = _ * _; simp [Matrix.GeneralLinearGroup.val_mk'', x, y]

def hypIntegrand (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F) (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) : ℂ :=
  if IsHyperbolicGL2 y.out.1 then bergmanDiag P k φ c y.out.1 z else 0

lemma hypIntegrand_smul (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (δ : projGamma P 𝔫 c) (y : GL2PlusQuot 𝔫) (z : HilbertHalfSpace F) :
    hypIntegrand P k 𝔫 φ c (δ • y) (δ • z) = hypIntegrand P k 𝔫 φ c y z := by
  dsimp only [hypIntegrand]
  by_cases hy : IsHyperbolicGL2 y.out.1
  · simp only [hy, (isHyperbolicGL2_smul_iff P 𝔫 c δ y).mpr hy, ↓reduceIte]
    exact bergmanDiag_gl2PlusQuot_smul P 𝔫 hZ hφ c δ y z
  · simp only [hy, mt (isHyperbolicGL2_smul_iff P 𝔫 c δ y).mp hy, ↓reduceIte]

lemma measurableSet_hypTruncDomain (P : PolarizationData F) (c : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (T : ℝ) : MeasurableSet (hypTruncDomain P c γ T) := by
  have heq : hypTruncDomain P c γ T =
      ⋂ κ : {κ : P1Cusp F // γ • κ = κ}, {z | siegelHeightAt P c z κ.1.out.1.1 κ.1.out.1.2 ≤ T} := by
    ext z; simp [hypTruncDomain, siegelHeightCusp]
  rw [heq]; exact (isClosed_iInter fun κ ↦ isClosed_le (continuous_siegelHeightAt P c κ.1.out.2) continuous_const).measurableSet

def cuspOffDiag (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ) (c : NarrowClassGroup F) (T : ℝ) (κ : P1Cusp F) (z : HilbertHalfSpace F) : ℝ≥0∞ :=
  (cuspHoroball P c κ T).indicator
    (fun z ↦ ∑' y : {y : GL2PlusQuot 𝔫 // y.out.1 • κ ≠ κ}, ‖bergmanDiag P k φ c y.1.out.1 z‖ₑ) z

lemma cuspOffDiag_smul (P : PolarizationData F) {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) (T : ℝ) (δ : projGamma P 𝔫 c) (κ : P1Cusp F) (z : HilbertHalfSpace F) :
    cuspOffDiag P k 𝔫 φ c T (δ • κ) (δ • z) = cuspOffDiag P k 𝔫 φ c T κ z := by
  have hδ_z : δ • z = δ.out.1 • z := by (conv_lhs => rw [← QuotientGroup.out_eq' δ]); rfl
  have hδ_κ : δ • κ = δ.out.1 • κ := by (conv_lhs => rw [← QuotientGroup.out_eq' δ]); rfl
  have hhoro : δ • z ∈ cuspHoroball P c (δ • κ) T ↔ z ∈ cuspHoroball P c κ T := by
    rw [hδ_z, hδ_κ]; simp only [cuspHoroball, Set.mem_ofPred_eq, siegelHeightCusp_smul P 𝔫 c δ.out.2 z κ]
  have hact (y : GL2PlusQuot 𝔫) : (δ • y).out.1 • (δ • κ) ≠ δ • κ ↔ y.out.1 • κ ≠ κ := by
    obtain ⟨a, ⟨⟨α, hα⟩, _⟩, hdy⟩ := gl2PlusQuot_smul_eq P 𝔫 c δ y
    rw [hdy, hδ_κ, mul_smul, ← hα, scalar_smul_p1Cusp, mul_smul, mul_smul]
    exact not_congr ⟨fun h ↦ by simpa [inv_smul_smul] using congrArg (δ.out.1⁻¹ • ·) h, fun h ↦ by rw [inv_smul_smul, h]⟩
  let e_sub : {y : GL2PlusQuot 𝔫 // y.out.1 • κ ≠ κ} ≃ {y : GL2PlusQuot 𝔫 // y.out.1 • (δ • κ) ≠ δ • κ} :=
    ⟨fun y ↦ ⟨δ • y.1, (hact y.1).mpr y.2⟩, fun y ↦ ⟨δ⁻¹ • y.1, (hact (δ⁻¹ • y.1)).mp (by simpa using y.2)⟩,
     fun y ↦ Subtype.ext (inv_smul_smul δ y.1), fun y ↦ Subtype.ext (smul_inv_smul δ y.1)⟩
  dsimp only [cuspOffDiag]
  by_cases hz : z ∈ cuspHoroball P c κ T
  · rw [Set.indicator_of_mem (hhoro.mpr hz), Set.indicator_of_mem hz, ← e_sub.tsum_eq]
    exact tsum_congr fun y ↦ congrArg (‖·‖ₑ) (bergmanDiag_gl2PlusQuot_smul P 𝔫 hZ hφ c δ y.1 z)
  · rw [Set.indicator_of_notMem (mt hhoro.mp hz), Set.indicator_of_notMem hz]


end Lib.HilbertGalois
