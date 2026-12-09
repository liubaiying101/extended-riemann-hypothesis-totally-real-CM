module

public import Lib.HilbertGalois.Quaternion.GL2Cusps
public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
public import Lib.HilbertGalois.Quaternion.QuadTwistedArchIntegral
public import Lib.HilbertGalois.Quaternion.QuadTwistedCuspUnits
public import Lib.HilbertGalois.Quaternion.QuadTwistedGammaAction
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.QuadSigmaArch
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspDiag
import Lib.HilbertGalois.Quaternion.QuadTwistedHypDiagAux
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-! # Twisted cusp stabilizer subgroups, off-diagonal invariance, and `U_σ¹` box reduction -/

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology
namespace Lib.HilbertGalois
variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma unit_coe_inv_eq_QTCU {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K)⁻¹ := by
  have h : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u : 𝓞 K) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact eq_inv_of_mul_eq_one_left (by simpa only [map_mul, map_one] using congrArg (algebraMap (𝓞 K) K) h)

lemma upperTri_inv_eq_QTCU {K : Type*} [Field K] {g : GL (Fin 2) K} {a b : K} (ha : a ≠ 0)
    (hg : g.1 = !![a, b; 0, a⁻¹]) : (g⁻¹ : GL (Fin 2) K).1 = !![a⁻¹, -b; 0, a] := by
  have hprod : g.1 * !![a⁻¹, -b; 0, a] = 1 := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hg, Matrix.mul_apply, Fin.sum_univ_two, ha]; ring
  calc (g⁻¹ : GL (Fin 2) K).1 = (g⁻¹ : GL (Fin 2) K).1 * (g.1 * !![a⁻¹, -b; 0, a]) := by rw [hprod, mul_one]
    _ = ((g⁻¹ : GL (Fin 2) K).1 * g.1) * !![a⁻¹, -b; 0, a] := (Matrix.mul_assoc _ _ _).symm
    _ = !![a⁻¹, -b; 0, a] := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; simp
lemma measurableSet_gl2_inv_image_QTCU {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (σ_κ : GL (Fin 2) K) {B : Set (HilbertHalfSpace K)} (hB : MeasurableSet B) :
    MeasurableSet ((fun w : HilbertHalfSpace K ↦ σ_κ⁻¹ • w) '' B) := by
  rw [show (fun w : HilbertHalfSpace K ↦ σ_κ⁻¹ • w) '' B = (fun z : HilbertHalfSpace K ↦ σ_κ • z) ⁻¹' B from by
    ext z; exact ⟨fun ⟨w, hw, hwz⟩ ↦ by simp only [Set.mem_preimage]; rw [← hwz, smul_inv_smul]; exact hw, fun hz ↦ ⟨σ_κ • z, hz, inv_smul_smul _ _⟩⟩]
  exact hB.preimage (continuous_pi fun w ↦ (continuous_const_smul (toGLReal w σ_κ)).comp (continuous_apply w)).measurable

lemma gl2_scalar_comm_QTCU {K : Type*} [CommRing K] (g : GL (Fin 2) K) (α : Kˣ) :
    g * Matrix.GeneralLinearGroup.scalar (Fin 2) α = Matrix.GeneralLinearGroup.scalar (Fin 2) α * g :=
  Units.ext (Matrix.ext fun i j ↦ by
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
    fin_cases i <;> fin_cases j <;> simp [mul_comm])

/-- Explicit congruence stabilizer matrices `σ_κ⁻¹ * !![u, u N₁ x; 0, u⁻¹] * σ_κ` inside `Gamma P₀ 𝔫₀ c`. -/
theorem exists_quadTwisted_cusp_stab_subgroup {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    {σ_κ : GL (Fin 2) (quadExtField F d)} (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) :
    ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧ ∀ (u : (𝓞 (quadExtField F d))ˣ) (x : 𝓞 (quadExtField F d)),
      (u : 𝓞 (quadExtField F d)) - 1 ∈ Ideal.span {(N₂ : 𝓞 (quadExtField F d))} →
      let M : Matrix (Fin 2) (Fin 2) (quadExtField F d) := !![((u : 𝓞 (quadExtField F d)) : quadExtField F d),
        ((u : 𝓞 (quadExtField F d)) : quadExtField F d) * (N₁ : quadExtField F d) * (x : quadExtField F d); 0, (((u : 𝓞 (quadExtField F d)) : quadExtField F d))⁻¹]
      ∃ (g : GL (Fin 2) (quadExtField F d)), (g : Matrix (Fin 2) (Fin 2) (quadExtField F d)) = M ∧
        σ_κ⁻¹ * g * σ_κ ∈ Gamma P₀ (quadExtLevel F d 𝔫) c ∧ (σ_κ⁻¹ * g * σ_κ) • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ := by
  let _ := hσ_κ; let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F₀ (diagEmb σ_κ * componentRep P₀ c)
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫₀.2)
  let N := Ideal.absNorm M; have hN0 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hM0)
  refine ⟨N, N, hN0, hN0, fun u x hu_cong ↦ ?_⟩
  have huM : (u : 𝓞 F₀) - 1 ∈ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa [N] using Ideal.absNorm_mem M)) hu_cong
  have huinv_mul : ((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) * (u : 𝓞 F₀) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu_mul : (u : 𝓞 F₀) * ((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) = 1 := by rw [mul_comm, huinv_mul]
  let g₀ : GL (Fin 2) (𝓞 F₀) := ⟨!![(u : 𝓞 F₀), (u : 𝓞 F₀) * (N : 𝓞 F₀) * x; 0, ((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀)],
    !![((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀), -((u : 𝓞 F₀) * (N : 𝓞 F₀) * x); 0, (u : 𝓞 F₀)],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hu_mul, huinv_mul]; ring,
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hu_mul, huinv_mul]; ring⟩
  let g : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) g₀
  have hg_coe : (g : Matrix (Fin 2) (Fin 2) F₀) = !![((u : 𝓞 F₀) : F₀), ((u : 𝓞 F₀) : F₀) * (N : F₀) * (x : F₀); 0, ((u : 𝓞 F₀) : F₀)⁻¹] :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [g, g₀, RingOfIntegers.coe_eq_algebraMap] <;> rfl
  have hg₀_mem : diagEmb g ∈ principalLevel F₀ (Fin 2) M := by
    rw [show diagEmb g = Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) 𝔸ᶠ[𝓞 F₀, F₀]) g₀ from
      Units.ext (Matrix.ext fun i j ↦ by simp [diagEmb, g, IsScalarTower.algebraMap_apply (𝓞 F₀) F₀ 𝔸ᶠ[𝓞 F₀, F₀]])]
    refine map_algebraMap_mem_principalLevel fun i j ↦ ?_; fin_cases i <;> fin_cases j
    · simpa [g₀] using huM
    · simpa [g₀, mul_assoc] using M.mul_mem_left (u : 𝓞 F₀) (M.mul_mem_right x (Ideal.absNorm_mem M))
    · simp [g₀]
    · simpa [g₀] using (show ((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) - 1 = -((u⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) * ((u : 𝓞 F₀) - 1) by linear_combination huinv_mul) ▸ Ideal.mul_mem_left _ _ huM
  have hdet_pos : σ_κ⁻¹ * g * σ_κ ∈ GL2Plus F₀ := by
    rw [mem_GL2Plus_iff, map_mul, map_mul, map_inv, inv_mul_cancel_comm, Matrix.GeneralLinearGroup.val_det_apply, hg_coe, Matrix.det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀ (by exact_mod_cast u.ne_zero)]
    exact NumberField.isTotallyPositive_one
  exact ⟨g, hg_coe, ⟨hdet_pos, ⟨(componentRep P₀ c)⁻¹ * diagEmb (σ_κ⁻¹ * g * σ_κ) * componentRep P₀ c,
      by simpa [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, map_mul, map_inv, mul_assoc] using principalLevel_le_level1 F₀ 𝔫₀.1 (hconj ⟨diagEmb g, hg₀_mem, rfl⟩),
      by rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]; group⟩⟩, by rw [cuspOfBottomRow_fixed_iff, show σ_κ * (σ_κ⁻¹ * g * σ_κ) * σ_κ⁻¹ = g by group, hg_coe]; rfl⟩

omit [NumberField F] in
lemma algebraMap_sub_one_mem_QTCU {d : ℕ} (u : (𝓞 F)ˣ) (N₂ : ℕ) (hu : (u : 𝓞 F) - 1 ∈ Ideal.span {(N₂ : 𝓞 F)}) :
    ((Units.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))).toMonoidHom u : (𝓞 (quadExtField F d))ˣ) : 𝓞 (quadExtField F d)) - 1 ∈
      Ideal.span {(N₂ : 𝓞 (quadExtField F d))} := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hu; refine Ideal.mem_span_singleton.mpr ⟨algebraMap (𝓞 F) (𝓞 (quadExtField F d)) q, ?_⟩
  change algebraMap (𝓞 F) (𝓞 (quadExtField F d)) (u : 𝓞 F) - 1 = _
  simpa only [map_sub, map_one, map_mul, map_natCast] using congrArg (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) hq

/-- Subgroup `S₂ = N₁ 𝓞_{F₀} ⋊ U_F(N₂) ≤ S` inside `projGamma P₀ (quadExtLevel F d 𝔫) c`. -/
def quadCuspStabF {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    (σ_κ : GL (Fin 2) (quadExtField F d)) (N₁ N₂ : ℕ) : Subgroup (projGamma P₀ (quadExtLevel F d 𝔫) c) where
  carrier := {q | ∃ (u : (𝓞 F)ˣ) (x : 𝓞 (quadExtField F d)) (g : GL (Fin 2) (quadExtField F d)),
    (∀ τ : InfinitePlace F, 0 < realEmb τ ((u : 𝓞 F) : F)) ∧ ((u : 𝓞 F) - 1 ∈ Ideal.span {(N₂ : 𝓞 F)}) ∧
    (g : Matrix (Fin 2) (Fin 2) (quadExtField F d)) = !![algebraMap F (quadExtField F d) ((u : 𝓞 F) : F),
      algebraMap F (quadExtField F d) ((u : 𝓞 F) : F) * (N₁ : quadExtField F d) * (x : quadExtField F d);
      0, (algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹] ∧
    ∃ hg : σ_κ⁻¹ * g * σ_κ ∈ Gamma P₀ (quadExtLevel F d 𝔫) c, q = QuotientGroup.mk ⟨σ_κ⁻¹ * g * σ_κ, hg⟩}
  one_mem' := ⟨1, 0, 1, fun _ ↦ by simp, by simp, Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, by simp,
    by rw [← QuotientGroup.mk_one]; congr 1; apply Subtype.ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, x₁, g₁, htp₁, hc₁, hg₁, hγ₁, rfl⟩ ⟨u₂, x₂, g₂, htp₂, hc₂, hg₂, hγ₂, rfl⟩
    let u₀_inv2 : 𝓞 (quadExtField F d) := algebraMap (𝓞 F) (𝓞 (quadExtField F d)) ((u₂⁻¹ ^ 2 : (𝓞 F)ˣ) : 𝓞 F)
    refine ⟨u₁ * u₂, x₂ + u₀_inv2 * x₁, g₁ * g₂, fun τ ↦ by simpa using mul_pos (htp₁ τ) (htp₂ τ),
      (show ((u₁ * u₂ : (𝓞 F)ˣ) : 𝓞 F) - 1 = ((u₁ : 𝓞 F) - 1) * (u₂ : 𝓞 F) + ((u₂ : 𝓞 F) - 1) by simp only [Units.val_mul]; ring) ▸ Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc₁) hc₂, ?_,
      (show σ_κ⁻¹ * (g₁ * g₂) * σ_κ = (σ_κ⁻¹ * g₁ * σ_κ) * (σ_κ⁻¹ * g₂ * σ_κ) by group) ▸ (Gamma P₀ _ c).mul_mem hγ₁ hγ₂,
      by rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext; simp only [Subgroup.coe_mul]; group⟩
    have ha₂0 : algebraMap F (quadExtField F d) ((u₂ : 𝓞 F) : F) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast u₂.ne_zero)
    have ha_mul : algebraMap F (quadExtField F d) (((u₁ * u₂ : (𝓞 F)ˣ) : 𝓞 F) : F) = algebraMap F (quadExtField F d) ((u₁ : 𝓞 F) : F) * algebraMap F (quadExtField F d) ((u₂ : 𝓞 F) : F) := by
      change algebraMap F (quadExtField F d) (algebraMap (𝓞 F) F ((u₁ * u₂ : (𝓞 F)ˣ) : 𝓞 F)) = _; rw [Units.val_mul, map_mul, map_mul]
    have hinv2 : algebraMap (𝓞 (quadExtField F d)) (quadExtField F d) u₀_inv2 = (algebraMap F (quadExtField F d) ((u₂ : 𝓞 F) : F))⁻¹ ^ 2 := by
      simp only [u₀_inv2, Units.val_pow_eq_pow_val, map_pow]; rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 (quadExtField F d)) (quadExtField F d),
        IsScalarTower.algebraMap_apply (𝓞 F) F (quadExtField F d), ← RingOfIntegers.coe_eq_algebraMap, unit_coe_inv_eq_QTCU u₂, map_inv₀]
    refine Matrix.ext fun i j ↦ ?_; rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg₁, hg₂]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    exacts [ha_mul.symm, by simp only [map_add, map_mul]; rw [ha_mul, hinv2]; field_simp [ha₂0], by rw [ha_mul, mul_inv]]
  inv_mem' := by
    rintro _ ⟨u, x, g, htp, hc, hg, hγ, rfl⟩
    let u_sq : 𝓞 (quadExtField F d) := algebraMap (𝓞 F) (𝓞 (quadExtField F d)) ((u ^ 2 : (𝓞 F)ˣ) : 𝓞 F)
    have h1 : ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (u : 𝓞 F) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hcoe := unit_coe_inv_eq_QTCU u; have ha0 : algebraMap F (quadExtField F d) ((u : 𝓞 F) : F) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast u.ne_zero)
    have hinv : algebraMap F (quadExtField F d) (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = (algebraMap F (quadExtField F d) ((u : 𝓞 F) : F))⁻¹ := by rw [hcoe, map_inv₀]
    refine ⟨u⁻¹, -(u_sq * x), g⁻¹, fun τ ↦ by rw [hcoe, map_inv₀]; exact inv_pos.mpr (htp τ),
      (show ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((u : 𝓞 F) - 1) by linear_combination h1) ▸ Ideal.mul_mem_left _ _ hc, ?_,
      (show σ_κ⁻¹ * g⁻¹ * σ_κ = (σ_κ⁻¹ * g * σ_κ)⁻¹ by group) ▸ (Gamma P₀ _ c).inv_mem hγ, by rw [← QuotientGroup.mk_inv]; congr 1; apply Subtype.ext; simp only [InvMemClass.coe_inv]; group⟩
    have hsq : algebraMap (𝓞 (quadExtField F d)) (quadExtField F d) u_sq = (algebraMap F (quadExtField F d) ((u : 𝓞 F) : F)) ^ 2 := by
      simp only [u_sq, Units.val_pow_eq_pow_val, map_pow]; rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 (quadExtField F d)) (quadExtField F d), IsScalarTower.algebraMap_apply (𝓞 F) F (quadExtField F d)]
    rw [upperTri_inv_eq_QTCU ha0 hg]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    exacts [by simp, by simp only [map_neg, map_mul, RingOfIntegers.coe_eq_algebraMap]; rw [hinv, hsq]; field_simp [ha0], by simp]

/-- Subgroup `U₁ ≤ S` generated by relative norm-1 units `v ∈ RelNormOneUnits F d N₂`. -/
def quadCuspStabRelNormOne (d : ℕ) [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d)) (σ_κ : GL (Fin 2) (quadExtField F d)) (N₂ : ℕ) :
    Subgroup (projGamma P₀ (quadExtLevel F d 𝔫) c) where
  carrier := {q | ∃ (v : (𝓞 (quadExtField F d))ˣ) (g : GL (Fin 2) (quadExtField F d)), v ∈ RelNormOneUnits F d N₂ ∧
    (g : Matrix (Fin 2) (Fin 2) (quadExtField F d)) = !![((v : 𝓞 (quadExtField F d)) : quadExtField F d), 0; 0, (((v : 𝓞 (quadExtField F d)) : quadExtField F d))⁻¹] ∧
    ∃ hg : σ_κ⁻¹ * g * σ_κ ∈ Gamma P₀ (quadExtLevel F d 𝔫) c, q = QuotientGroup.mk ⟨σ_κ⁻¹ * g * σ_κ, hg⟩}
  one_mem' := ⟨1, 1, (RelNormOneUnits F d N₂).one_mem, Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, by simp, by rw [← QuotientGroup.mk_one]; congr 1; apply Subtype.ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨v₁, g₁, hv₁, hg₁, hγ₁, rfl⟩ ⟨v₂, g₂, hv₂, hg₂, hγ₂, rfl⟩
    refine ⟨v₁ * v₂, g₁ * g₂, (RelNormOneUnits F d N₂).mul_mem hv₁ hv₂,
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg₁, hg₂, Matrix.mul_apply, Fin.sum_univ_two, Units.val_mul, RingOfIntegers.coe_eq_algebraMap, mul_comm],
      (show σ_κ⁻¹ * (g₁ * g₂) * σ_κ = (σ_κ⁻¹ * g₁ * σ_κ) * (σ_κ⁻¹ * g₂ * σ_κ) by group) ▸ (Gamma P₀ _ c).mul_mem hγ₁ hγ₂, by rw [← QuotientGroup.mk_mul]; congr 1; apply Subtype.ext; simp only [Subgroup.coe_mul]; group⟩
  inv_mem' := by
    rintro _ ⟨v, g, hv, hg, hγ, rfl⟩
    refine ⟨v⁻¹, g⁻¹, (RelNormOneUnits F d N₂).inv_mem hv,
      by rw [upperTri_inv_eq_QTCU (by exact_mod_cast v.ne_zero) hg, neg_zero]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [unit_coe_inv_eq_QTCU v],
      (show σ_κ⁻¹ * g⁻¹ * σ_κ = (σ_κ⁻¹ * g * σ_κ)⁻¹ by group) ▸ (Gamma P₀ _ c).inv_mem hγ, by rw [← QuotientGroup.mk_inv]; congr 1; apply Subtype.ext; simp only [InvMemClass.coe_inv]; group⟩

theorem quadCuspStabF_le_stabilizer {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d)) (σ_κ : GL (Fin 2) (quadExtField F d)) (N₁ N₂ : ℕ) :
    quadCuspStabF F P₀ 𝔫 c σ_κ N₁ N₂ ≤ MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) (cuspOfBottomRow σ_κ) := by
  rintro q ⟨_, _, g, _, _, hg, _, rfl⟩; change (σ_κ⁻¹ * g * σ_κ) • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ; rw [cuspOfBottomRow_fixed_iff, show σ_κ * (σ_κ⁻¹ * g * σ_κ) * σ_κ⁻¹ = g by group, hg]; rfl

theorem quadCuspStabRelNormOne_le_stabilizer {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d)) (σ_κ : GL (Fin 2) (quadExtField F d)) (N₂ : ℕ) :
    quadCuspStabRelNormOne F d P₀ 𝔫 c σ_κ N₂ ≤ MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) (cuspOfBottomRow σ_κ) := by
  rintro q ⟨_, g, _, hg, _, rfl⟩; change (σ_κ⁻¹ * g * σ_κ) • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ; rw [cuspOfBottomRow_fixed_iff, show σ_κ * (σ_κ⁻¹ * g * σ_κ) * σ_κ⁻¹ = g by group, hg]; rfl

theorem quadCuspStabF_inter_relNormOne {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d)) (σ_κ : GL (Fin 2) (quadExtField F d)) (N₁ N₂ : ℕ) :
    quadCuspStabF F P₀ 𝔫 c σ_κ N₁ N₂ ⊓ quadCuspStabRelNormOne F d P₀ 𝔫 c σ_κ N₂ = ⊥ := by
  rw [eq_bot_iff]; rintro q ⟨⟨u, x, g₁, htp, _, hg₁, hγ₁, rfl⟩, ⟨v, g₂, hv, hg₂, hγ₂, hq⟩⟩
  let F₀ := quadExtField F d; obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hq)
  have hsc : g₁⁻¹ * g₂ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    have h1 : σ_κ⁻¹ * (g₁⁻¹ * g₂) * σ_κ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
      rw [show σ_κ⁻¹ * (g₁⁻¹ * g₂) * σ_κ = (σ_κ⁻¹ * g₁ * σ_κ)⁻¹ * (σ_κ⁻¹ * g₂ * σ_κ) by group]; exact hα.symm
    have h2 := congrArg (fun M ↦ σ_κ * M * σ_κ⁻¹) h1
    rwa [show σ_κ * (σ_κ⁻¹ * (g₁⁻¹ * g₂) * σ_κ) * σ_κ⁻¹ = g₁⁻¹ * g₂ by group, gl2_scalar_comm_QTCU σ_κ α, mul_inv_cancel_right] at h2
  have hg₂_eq : g₂.1 = g₁.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α).1 := by simpa using congrArg (fun M : GL (Fin 2) F₀ ↦ (g₁ * M).1) hsc
  let u₀ : F₀ := algebraMap F F₀ ((u : 𝓞 F) : F)
  have h00 : ((v : 𝓞 F₀) : F₀) = u₀ * α := by simpa [hg₁, hg₂] using congrFun (congrFun hg₂_eq 0) 0
  have h11 : ((v : 𝓞 F₀) : F₀)⁻¹ = u₀⁻¹ * α := by simpa [hg₁, hg₂] using congrFun (congrFun hg₂_eq 1) 1
  have hu₀_ne : u₀ ≠ 0 := (map_ne_zero (algebraMap F F₀)).mpr (by exact_mod_cast u.ne_zero)
  have hα_one : (α : F₀) = 1 := (sq_eq_one_iff.mp (by calc (α : F₀) ^ 2 = (u₀ * α) * (u₀⁻¹ * α) := by field_simp [hu₀_ne]
      _ = ((v : 𝓞 F₀) : F₀) * ((v : 𝓞 F₀) : F₀)⁻¹ := by rw [← h00, ← h11]
      _ = 1 := mul_inv_cancel₀ (by exact_mod_cast v.ne_zero))).elim id fun h ↦ by
    exfalso; let w := Classical.arbitrary (InfinitePlace F₀); have hneg := congrArg (realEmb w) h00; rw [h, mul_neg_one, map_neg] at hneg
    have hp : 0 < realEmb w u₀ := by rw [realEmb_algebraMap_comap_qths]; exact htp _
    linarith [hv.1 w]
  have hv_u₀ : ((v : 𝓞 F₀) : F₀) = u₀ := by rw [h00, hα_one, mul_one]
  have hu₀_one : u₀ = 1 := (sq_eq_one_iff.mp (by calc u₀ ^ 2 = quadExtGalAut F d u₀ * u₀ := by rw [AlgEquiv.commutes, sq]
      _ = quadExtGalAut F d ((v : 𝓞 F₀) : F₀) * ((v : 𝓞 F₀) : F₀) := by rw [hv_u₀]
      _ = 1 := hv.2.2)).elim id fun h ↦ by
    exfalso; let w := Classical.arbitrary (InfinitePlace F₀); have hp : 0 < realEmb w u₀ := by rw [realEmb_algebraMap_comap_qths]; exact htp _
    rw [h, map_neg, map_one] at hp; linarith
  have hg₂_one : g₂ = 1 := Units.ext (by rw [hg₂, hv_u₀, hu₀_one, inv_one]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  rw [hq]; change (QuotientGroup.mk ⟨σ_κ⁻¹ * g₂ * σ_κ, hγ₂⟩ : projGamma P₀ (quadExtLevel F d 𝔫) c) = 1; rw [← QuotientGroup.mk_one]; congr 1; apply Subtype.ext; simp [hg₂_one]

/-- Off-diagonal quotient elements `(σ(σ_κ) γ σ_κ⁻¹)_{1,0} ≠ 0` in `QuadTwistedQuot F d 𝔫`. -/
abbrev QuadTwistedOffDiag (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (σ_κ : GL (Fin 2) (quadExtField F d)) :=
  {y : QuadTwistedQuot F d 𝔫 // (quadSigmaGL2 F d σ_κ * (QuadTwistedQuot.out F y).1 * σ_κ⁻¹).1 1 0 ≠ 0}

lemma pGamma_quadTwisted_smul_out {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup (quadExtField F d)) (δ : Gamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫) :
    ∃ a ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫),
      (QuadTwistedQuot.out F ((QuotientGroup.mk δ : projGamma P₀ (quadExtLevel F d 𝔫) c) • y)).1 = quadSigmaGL2 F d δ.1 * (QuadTwistedQuot.out F y).1 * δ.1⁻¹ * a := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫; set γ' : GL2Plus F₀ := quadTwistedConjPlus F ⟨δ.1, δ.2.1⟩ (QuadTwistedQuot.out F y)
  have h1 : (QuotientGroup.mk δ : projGamma P₀ 𝔫₀ c) • y = QuadTwistedQuot.mk F 𝔫 γ' := by
    conv_lhs => rw [← QuadTwistedQuot.mk_out F y]
    rfl
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn 𝔫₀).subgroupOf (GL2Plus F₀)) γ'
  exact ⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2, by rw [h1]; exact congrArg Subtype.val ha⟩

lemma quadTwistedQuot_mk_out_offDiag_QTCU {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (𝔫 : (Ideal (𝓞 F))⁰)
    (σ_κ : GL (Fin 2) (quadExtField F d)) (γ : GL2Plus (quadExtField F d)) (h10 : (quadSigmaGL2 F d σ_κ * γ.1 * σ_κ⁻¹).1 1 0 ≠ 0) :
    (quadSigmaGL2 F d σ_κ * (QuadTwistedQuot.out F (QuadTwistedQuot.mk F 𝔫 γ)).1 * σ_κ⁻¹).1 1 0 ≠ 0 := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf (GL2Plus (quadExtField F d))) γ
  obtain ⟨⟨α, hα⟩, _⟩ := a.2
  have hsc : σ_κ * a.1.1 * σ_κ⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) α := by
    rw [show (a.1 : GL (Fin 2) (quadExtField F d)) = Matrix.GeneralLinearGroup.scalar (Fin 2) α from hα.symm, gl2_scalar_comm_QTCU σ_κ α, mul_inv_cancel_right]
  have ha' : (QuadTwistedQuot.out F (QuadTwistedQuot.mk F 𝔫 γ)).1 = γ.1 * a.1.1 := congrArg Subtype.val ha
  rw [show (quadSigmaGL2 F d σ_κ * (QuadTwistedQuot.out F (QuadTwistedQuot.mk F 𝔫 γ)).1 * σ_κ⁻¹).1 1 0 = (quadSigmaGL2 F d σ_κ * γ.1 * σ_κ⁻¹).1 1 0 * α by
    rw [ha', show quadSigmaGL2 F d σ_κ * (γ.1 * a.1.1) * σ_κ⁻¹ = (quadSigmaGL2 F d σ_κ * γ.1 * σ_κ⁻¹) * (σ_κ * a.1.1 * σ_κ⁻¹) by group,
      Matrix.GeneralLinearGroup.coe_mul, hsc, Matrix.mul_apply, Fin.sum_univ_two]; simp [Matrix.GeneralLinearGroup.coe_scalar]]
  exact mul_ne_zero h10 α.ne_zero

theorem pGamma_quadTwisted_smul_offDiag {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (P₀ : PolarizationData (quadExtField F d))
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d)) {σ_κ : GL (Fin 2) (quadExtField F d)} {q : projGamma P₀ (quadExtLevel F d 𝔫) c}
    (hq : q ∈ MulAction.stabilizer (projGamma P₀ (quadExtLevel F d 𝔫) c) (cuspOfBottomRow σ_κ)) {y : QuadTwistedQuot F d 𝔫}
    (hy : (quadSigmaGL2 F d σ_κ * (QuadTwistedQuot.out F y).1 * σ_κ⁻¹).1 1 0 ≠ 0) :
    (quadSigmaGL2 F d σ_κ * (QuadTwistedQuot.out F (q • y)).1 * σ_κ⁻¹).1 1 0 ≠ 0 := by
  intro h0; apply hy; obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨a, ha, hqy⟩ := pGamma_quadTwisted_smul_out F P₀ 𝔫 c δ y; obtain ⟨⟨α, hα⟩, _⟩ := ha
  have hfix1 : (QuadTwistedQuot.out F ((QuotientGroup.mk δ : projGamma P₀ (quadExtLevel F d 𝔫) c) • y)).1 • cuspOfBottomRow σ_κ = quadSigmaCusp F d (cuspOfBottomRow σ_κ) := (quadTwisted_cuspOfBottomRow_fixed_iff F σ_κ _).mpr h0
  have hδ_inv : δ.1⁻¹ • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ := inv_smul_eq_iff.mpr (show δ.1 • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ from hq).symm
  rw [hqy, ← hα, mul_smul, quadTwisted_scalar_smul_cusp, mul_smul, mul_smul, hδ_inv] at hfix1
  have h2 := congrArg ((quadSigmaGL2 F d δ.1)⁻¹ • ·) hfix1; rw [inv_smul_smul, ← map_inv, ← quadSigmaCusp_smul, hδ_inv] at h2; exact (quadTwisted_cuspOfBottomRow_fixed_iff F σ_κ _).mp h2

theorem pGamma_quadTwisted_smul_eNorm {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ} (hφ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ)
    (c : NarrowClassGroup (quadExtField F d)) (q : projGamma P₀ (quadExtLevel F d 𝔫) c) (y : QuadTwistedQuot F d 𝔫) (z : HilbertHalfSpace (quadExtField F d)) :
    ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F (q • y)).1 (q • z)‖ₑ = ‖quadTwistedTerm F P₀ k φ c (QuadTwistedQuot.out F y).1 z‖ₑ := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨a, ha, hqy⟩ := pGamma_quadTwisted_smul_out F P₀ 𝔫 c δ y; let γc := quadTwistedConjPlus F ⟨δ.1, δ.2.1⟩ (QuadTwistedQuot.out F y)
  rw [show (QuotientGroup.mk δ : projGamma P₀ (quadExtLevel F d 𝔫) c) • z = δ.1 • z from rfl, hqy,
    show quadSigmaGL2 F d δ.1 * (QuadTwistedQuot.out F y).1 * δ.1⁻¹ = γc.1 from rfl, quadTwistedTerm_mul_center_eNorm F P₀ 𝔫 hφ c γc.2 ha (δ.1 • z)]
  dsimp only [γc, quadTwistedConjPlus]; rw [quadTwistedTerm_conj_smul F hσ P₀ k 𝔫 hφ c δ.2 (QuadTwistedQuot.out F y).2 z]

theorem quadTwistedArch_conj_smul {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (k : ℕ) {δ γ : GL (Fin 2) (quadExtField F d)}
    (hδ : δ ∈ GL2Plus (quadExtField F d)) (hγ : γ ∈ GL2Plus (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) :
    quadTwistedArch F k (quadSigmaGL2 F d δ * γ * δ⁻¹) (δ • z) = quadTwistedArch F k γ z := by
  have hσδ := quadSigmaGL2_mem_GL2Plus F hδ; have hB := bergmanKernel_smul k hσδ (quadSigmaHalfSpace F d z) (γ • z); rw [automorphyFactor_quadSigma F hσ] at hB
  have hinv : conj (automorphyFactor (k : ℤ) δ⁻¹ (δ • z)) * conj (automorphyFactor (k : ℤ) δ z) = 1 := by rw [← map_mul, automorphyFactor_inv_smul_mul (k : ℤ) hδ, map_one]
  simp only [quadTwistedArch]; rw [show (quadSigmaGL2 F d δ * γ * δ⁻¹) • (δ • z) = quadSigmaGL2 F d δ • (γ • z) by
      rw [← mul_smul, show quadSigmaGL2 F d δ * γ * δ⁻¹ * δ = quadSigmaGL2 F d δ * γ by group, mul_smul],
    quadSigmaHalfSpace_smul F, automorphyFactor_mul_of_mem (k : ℤ) (mul_mem hσδ hγ) (inv_mem hδ) (δ • z), inv_smul_smul, automorphyFactor_mul_of_mem (k : ℤ) hσδ hγ z, map_mul, map_mul, prodIm_smul_eq k hδ z]
  calc _ = (bergmanKernel (quadExtField F d) k (quadSigmaGL2 F d δ • quadSigmaHalfSpace F d z) (quadSigmaGL2 F d δ • (γ • z)) * automorphyFactor (k : ℤ) δ z * conj (automorphyFactor (k : ℤ) (quadSigmaGL2 F d δ) (γ • z))) *
          (conj (automorphyFactor (k : ℤ) δ⁻¹ (δ • z)) * conj (automorphyFactor (k : ℤ) δ z)) * conj (automorphyFactor (k : ℤ) γ z) * ((prodIm z) ^ k : ℂ) := by ring
    _ = _ := by rw [hB, hinv, mul_one]

theorem continuous_quadTwistedArch_cusp {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (k : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Continuous fun z ↦ quadTwistedArch F k γ z := by
  simp only [quadTwistedArch, bergmanKernel, automorphyFactor, bergmanFactor1D, prodIm, quadSigmaHalfSpace]
  have _ (w) : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ (((z (quadSigmaInfPlace F d w) : ℂ) - conj ((toGLReal w γ • z w : UpperHalfPlane) : ℂ)) / (2 * Complex.I)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ (((UpperHalfPlane.continuous_coe.comp (continuous_apply (quadSigmaInfPlace F d w))).sub (Complex.continuous_conj.comp (UpperHalfPlane.continuous_coe.comp ((continuous_const_smul (toGLReal w γ)).comp (continuous_apply w))))).div_const _) _ fun z ↦ Or.inl (div_ne_zero (sub_conj_ne_zero _ _) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have _ (w) : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) :=
    Continuous.zpow₀ ((continuous_const.mul (UpperHalfPlane.continuous_coe.comp (continuous_apply w))).add continuous_const) _ fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  have _ : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ ((∏ w : InfinitePlace (quadExtField F d), (z w).im : ℝ) : ℂ) ^ k := by
    simp_rw [Complex.ofReal_prod]; have _ (w) : Continuous fun z : HilbertHalfSpace (quadExtField F d) ↦ ((z w).im : ℂ) := Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp (continuous_apply w)); fun_prop
  fun_prop

lemma quadTwistedTerm_measurable_QTCU {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (P₀ : PolarizationData (quadExtField F d)) (k : ℕ)
    (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ) (c : NarrowClassGroup (quadExtField F d)) (γ : GL (Fin 2) (quadExtField F d)) : Measurable fun z ↦ ‖quadTwistedTerm F P₀ k φ c γ z‖ₑ := by
  have hfun (z) : quadTwistedTerm F P₀ k φ c γ z = φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ * componentRep P₀ c) * quadTwistedArch F k γ z := by simp only [quadTwistedTerm, bergmanTranslateTerm, quadTwistedArch, mul_assoc]
  simp_rw [hfun]; exact (continuous_const.mul (continuous_quadTwistedArch_cusp F k γ)).measurable.eNorm

/-- `U_σ¹`-reduced horoball box `H_box` at `(Cσ, T, Mρ)`. -/
def quadHoroballBox (d : ℕ) (Cσ T Mρ : ℝ) : Set (HilbertHalfSpace (quadExtField F d)) :=
  {w : HilbertHalfSpace (quadExtField F d) | T * Cσ < prodIm w ∧
    ∀ τ : InfinitePlace F, |(Real.log (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im - Real.log (w (quadPlaceSection F d τ)).im) / 2| ≤ Mρ}

theorem measurableSet_quadHoroballBox {d : ℕ} (Cσ T Mρ : ℝ) : MeasurableSet (quadHoroballBox F d Cσ T Mρ) := by
  have h1 : MeasurableSet {w : HilbertHalfSpace (quadExtField F d) | T * Cσ < prodIm w} := measurableSet_lt measurable_const (by unfold prodIm; fun_prop)
  have hm (x) : Measurable fun w : HilbertHalfSpace (quadExtField F d) ↦ Real.log (w x).im := Real.measurable_log.comp (UpperHalfPlane.continuous_im.comp (continuous_apply x)).measurable
  have h2 : MeasurableSet (⋂ τ : InfinitePlace F, {w : HilbertHalfSpace (quadExtField F d) | |(Real.log (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im - Real.log (w (quadPlaceSection F d τ)).im) / 2| ≤ Mρ}) :=
    MeasurableSet.iInter fun τ ↦ measurableSet_le (((hm _).sub (hm _)).div_const _).norm measurable_const
  rw [show (⋂ τ : InfinitePlace F, {w : HilbertHalfSpace (quadExtField F d) | |(Real.log (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im - Real.log (w (quadPlaceSection F d τ)).im) / 2| ≤ Mρ}) = {w | ∀ τ : InfinitePlace F, |(Real.log (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im - Real.log (w (quadPlaceSection F d τ)).im) / 2| ≤ Mρ} by ext w; simp] at h2
  exact h1.inter h2

lemma upperDiag_smul_im_QTCU {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (w : HilbertHalfSpace (quadExtField F d))
    {g : GL (Fin 2) (quadExtField F d)} {u x : quadExtField F d} (hu : u ≠ 0) (hg : g.1 = !![u, x; 0, u⁻¹]) (y : InfinitePlace (quadExtField F d)) :
    ((g • w) y).im = (realEmb y u) ^ 2 * (w y).im := by
  have hdet_eq : ((toGLReal y g).det : ℝ) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, show (toGLReal y g).1 = (realEmb y).mapMatrix g.1 from rfl, hg]
    simp [Matrix.det_fin_two, mul_inv_cancel₀ ((map_ne_zero (realEmb y)).mpr hu)]
  have hden : UpperHalfPlane.denom (toGLReal y g) (w y) = ((realEmb y u)⁻¹ : ℂ) := by simp [UpperHalfPlane.denom, toGLReal, hg]
  rw [HilbertModularForms.smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, hdet_eq, abs_one, one_mul, hden, Complex.normSq_inv, Complex.normSq_ofReal, div_eq_mul_inv, inv_inv, ← sq, mul_comm]

lemma upperDiag_prodIm_QTCU {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (w : HilbertHalfSpace (quadExtField F d))
    {g : GL (Fin 2) (quadExtField F d)} {u : (𝓞 (quadExtField F d))ˣ} {x : quadExtField F d}
    (hg : g.1 = !![((u : 𝓞 (quadExtField F d)) : quadExtField F d), x; 0, (((u : 𝓞 (quadExtField F d)) : quadExtField F d))⁻¹]) : prodIm (g • w) = prodIm w := by
  simp only [prodIm, upperDiag_smul_im_QTCU F w (by exact_mod_cast u.ne_zero) hg, Finset.prod_mul_distrib, Finset.prod_pow, prod_realEmb_eq_norm]
  have h1 : |Algebra.norm ℤ (u : 𝓞 (quadExtField F d))| = 1 := by rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  rw [show (Algebra.norm ℚ ((u : 𝓞 (quadExtField F d)) : quadExtField F d) : ℝ) ^ 2 = 1 by rw [← Algebra.coe_norm_int (u : 𝓞 (quadExtField F d)), Rat.cast_intCast, ← sq_abs, ← Int.cast_abs, h1]; norm_num, one_mul]

lemma quadCuspStabF_smul_box {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d)) (σ_κ : GL (Fin 2) (quadExtField F d))
    {N₁ N₂ : ℕ} {Cσ T Mρ : ℝ} (s₂ : quadCuspStabF F P₀ 𝔫 c σ_κ N₁ N₂) (z : HilbertHalfSpace (quadExtField F d)) :
    s₂.1 • z ∈ (fun w : HilbertHalfSpace (quadExtField F d) ↦ σ_κ⁻¹ • w) '' quadHoroballBox F d Cσ T Mρ ↔ z ∈ (fun w : HilbertHalfSpace (quadExtField F d) ↦ σ_κ⁻¹ • w) '' quadHoroballBox F d Cσ T Mρ := by
  let F₀ := quadExtField F d
  have himg (x : HilbertHalfSpace F₀) : x ∈ (fun w : HilbertHalfSpace F₀ ↦ σ_κ⁻¹ • w) '' quadHoroballBox F d Cσ T Mρ ↔ σ_κ • x ∈ quadHoroballBox F d Cσ T Mρ :=
    ⟨fun ⟨w, hw, hwz⟩ ↦ by dsimp only at hwz; rw [← hwz, smul_inv_smul]; exact hw, fun h ↦ ⟨σ_κ • x, h, inv_smul_smul _ _⟩⟩
  rw [himg, himg]; rcases s₂.2 with ⟨u, x, g, _, _, hg, _, hq⟩
  rw [show s₂.1 • z = (σ_κ⁻¹ * g * σ_κ) • z from by rw [hq]; rfl, show σ_κ • ((σ_κ⁻¹ * g * σ_κ) • z) = g • (σ_κ • z) by rw [← mul_smul, ← mul_smul]; simp [mul_assoc]]
  let u₀ : (𝓞 F₀)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 F₀)).toMonoidHom u
  have hu₀_eq : ((u₀ : 𝓞 F₀) : F₀) = algebraMap F F₀ ((u : 𝓞 F) : F) := by
    change algebraMap (𝓞 F₀) F₀ (algebraMap (𝓞 F) (𝓞 F₀) (u : 𝓞 F)) = _; rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F₀) F₀, IsScalarTower.algebraMap_apply (𝓞 F) F F₀]
  have hg' : g.1 = !![((u₀ : 𝓞 F₀) : F₀), algebraMap F F₀ ((u : 𝓞 F) : F) * (N₁ : F₀) * (x : F₀); 0, (((u₀ : 𝓞 F₀) : F₀))⁻¹] := by rw [hu₀_eq]; exact hg
  have hu₀_ne : ((u₀ : 𝓞 F₀) : F₀) ≠ 0 := by exact_mod_cast u₀.ne_zero
  have hlog (τ : InfinitePlace F) : Real.log ((g • (σ_κ • z)) (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im - Real.log ((g • (σ_κ • z)) (quadPlaceSection F d τ)).im =
      Real.log ((σ_κ • z) (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im - Real.log ((σ_κ • z) (quadPlaceSection F d τ)).im := by
    let sτ := quadPlaceSection F d τ
    have hσ_eq : realEmb (quadSigmaInfPlace F d sτ) ((u₀ : 𝓞 F₀) : F₀) = realEmb sτ ((u₀ : 𝓞 F₀) : F₀) := by
      rw [realEmb_quadSigmaInfPlace, hu₀_eq]; change realEmb sτ (quadExtGalAut F d (algebraMap F F₀ ((u : 𝓞 F) : F))) = _; rw [AlgEquiv.commutes]
    rw [upperDiag_smul_im_QTCU F (σ_κ • z) hu₀_ne hg' (quadSigmaInfPlace F d sτ), upperDiag_smul_im_QTCU F (σ_κ • z) hu₀_ne hg' sτ, hσ_eq,
      Real.log_mul (pow_ne_zero 2 ((map_ne_zero (realEmb sτ)).mpr hu₀_ne)) ((σ_κ • z) _).im_pos.ne',
      Real.log_mul (pow_ne_zero 2 ((map_ne_zero (realEmb sτ)).mpr hu₀_ne)) ((σ_κ • z) _).im_pos.ne']; ring
  change _ ∧ _ ↔ _ ∧ _; rw [upperDiag_prodIm_QTCU F (σ_κ • z) hg']; simp_rw [hlog]

lemma exists_relNormOne_smul_mem_box {d : ℕ} [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal (quadExtField F d)]
    (P₀ : PolarizationData (quadExtField F d)) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup (quadExtField F d))
    {σ_κ : GL (Fin 2) (quadExtField F d)} (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) {T : ℝ} {N₁ N₂ : ℕ} {Mρ : ℝ}
    (hstab : ∀ (u : (𝓞 (quadExtField F d))ˣ) (x : 𝓞 (quadExtField F d)), (u : 𝓞 (quadExtField F d)) - 1 ∈ Ideal.span {(N₂ : 𝓞 (quadExtField F d))} →
      let M : Matrix (Fin 2) (Fin 2) (quadExtField F d) := !![((u : 𝓞 (quadExtField F d)) : quadExtField F d), ((u : 𝓞 (quadExtField F d)) : quadExtField F d) * (N₁ : quadExtField F d) * (x : quadExtField F d); 0, (((u : 𝓞 (quadExtField F d)) : quadExtField F d))⁻¹]
      ∃ (g : GL (Fin 2) (quadExtField F d)), (g : Matrix (Fin 2) (Fin 2) (quadExtField F d)) = M ∧ σ_κ⁻¹ * g * σ_κ ∈ Gamma P₀ (quadExtLevel F d 𝔫) c ∧ (σ_κ⁻¹ * g * σ_κ) • cuspOfBottomRow σ_κ = cuspOfBottomRow σ_κ)
    (hfund : ∀ r : InfinitePlace F → ℝ, ∃ u ∈ RelNormOneUnits F d N₂, ∀ τ : InfinitePlace F, r τ + 2 * Real.log (realEmb (quadPlaceSection F d τ) ((u : 𝓞 (quadExtField F d)) : quadExtField F d)) ∈ Set.Icc (-Mρ) Mρ)
    {z : HilbertHalfSpace (quadExtField F d)} (hz : z ∈ cuspHoroball P₀ c (cuspOfBottomRow σ_κ) T) :
    let Cσ : ℝ := (Algebra.norm ℚ (σ_κ.det : quadExtField F d) : ℝ) / ((FractionalIdeal.absNorm (rowIdeal P₀ c (σ_κ.1 1 0) (σ_κ.1 1 1)) : ℝ) ^ 2)
    ∃ v : quadCuspStabRelNormOne F d P₀ 𝔫 c σ_κ N₂, v.1 • z ∈ (fun w : HilbertHalfSpace (quadExtField F d) ↦ σ_κ⁻¹ • w) '' quadHoroballBox F d Cσ T Mρ := by
  intro Cσ; let F₀ := quadExtField F d; let s := quadPlaceSection F d; let σ_inf := quadSigmaInfPlace F d
  have hw_im : T * Cσ < prodIm (σ_κ • z) := (cuspHoroball_conj_eq P₀ c hσ_κ T).2 (σ_κ • z) |>.mp (by simpa [inv_smul_smul] using hz)
  let r : InfinitePlace F → ℝ := fun τ ↦ (Real.log ((σ_κ • z) (σ_inf (s τ))).im - Real.log ((σ_κ • z) (s τ)).im) / 2
  obtain ⟨v', hv'_mem, hv'_box⟩ := hfund r; let v := v'⁻¹; have hv_mem : v ∈ RelNormOneUnits F d N₂ := (RelNormOneUnits F d N₂).inv_mem hv'_mem
  obtain ⟨g, hg, hγ, _⟩ := hstab v 0 hv_mem.2.1; have hg0 : g.1 = !![((v : 𝓞 F₀) : F₀), 0; 0, (((v : 𝓞 F₀) : F₀))⁻¹] := by simpa using hg
  refine ⟨⟨QuotientGroup.mk ⟨σ_κ⁻¹ * g * σ_κ, hγ⟩, ⟨v, g, hv_mem, hg0, hγ, rfl⟩⟩, g • (σ_κ • z), ⟨?_, fun τ ↦ ?_⟩, ?_⟩
  · rwa [upperDiag_prodIm_QTCU F (σ_κ • z) hg0]
  · have hv_σ : realEmb (σ_inf (s τ)) ((v : 𝓞 F₀) : F₀) = (realEmb (s τ) ((v : 𝓞 F₀) : F₀))⁻¹ := by
      rw [realEmb_quadSigmaInfPlace]; apply eq_inv_of_mul_eq_one_left
      change realEmb (s τ) (quadExtGalAut F d ((v : 𝓞 F₀) : F₀)) * realEmb (s τ) ((v : 𝓞 F₀) : F₀) = 1; rw [← map_mul, hv_mem.2.2, map_one]
    have hvv' : ((v : 𝓞 F₀) : F₀) * ((v' : 𝓞 F₀) : F₀) = 1 := by
      simpa only [map_mul, map_one] using congrArg (algebraMap (𝓞 F₀) F₀) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one] : (v : 𝓞 F₀) * (v' : 𝓞 F₀) = 1)
    have hv_inv' : realEmb (s τ) ((v : 𝓞 F₀) : F₀) = (realEmb (s τ) ((v' : 𝓞 F₀) : F₀))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_comm, hvv', map_one])
    rw [upperDiag_smul_im_QTCU F (σ_κ • z) (by exact_mod_cast v.ne_zero) hg0 (σ_inf (s τ)), upperDiag_smul_im_QTCU F (σ_κ • z) (by exact_mod_cast v.ne_zero) hg0 (s τ), hv_σ, inv_pow,
      Real.log_mul (inv_ne_zero (sq_pos_of_pos (hv_mem.1 (s τ))).ne') ((σ_κ • z) _).im_pos.ne', Real.log_mul (sq_pos_of_pos (hv_mem.1 (s τ))).ne' ((σ_κ • z) _).im_pos.ne',
      Real.log_inv, Real.log_pow, Nat.cast_ofNat, hv_inv', Real.log_inv, show (-(2 * -Real.log (realEmb (s τ) ((v' : 𝓞 F₀) : F₀))) + Real.log ((σ_κ • z) (σ_inf (s τ))).im -
        (2 * -Real.log (realEmb (s τ) ((v' : 𝓞 F₀) : F₀)) + Real.log ((σ_κ • z) (s τ)).im)) / 2 = r τ + 2 * Real.log (realEmb (s τ) ((v' : 𝓞 F₀) : F₀)) by dsimp [r]; ring, abs_le]
    exact hv'_box τ
  · change σ_κ⁻¹ • (g • (σ_κ • z)) = (σ_κ⁻¹ * g * σ_κ) • z; simp [mul_smul]

lemma quadTwisted_eNorm_box_le_QTCU {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (P₀ : PolarizationData (quadExtField F d)) (k : ℕ) (φ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ) (c : NarrowClassGroup (quadExtField F d))
    {σ_κ : GL (Fin 2) (quadExtField F d)} (hσ_κ : σ_κ ∈ GL2Plus (quadExtField F d)) {γ₂ : GL2Plus (quadExtField F d)} {Mφ : ℝ}
    (hMφ_le : ∀ g : GL (Fin 2) (New.𝔸f (quadExtField F d)), ‖φ g‖ₑ ≤ ENNReal.ofReal Mφ) {H_box : Set (HilbertHalfSpace (quadExtField F d))} (hH_box : MeasurableSet H_box) :
    let E := (fun w : HilbertHalfSpace (quadExtField F d) ↦ σ_κ⁻¹ • w) '' H_box
    ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c γ₂.1 z‖ₑ) z ∂volume ≤ ENNReal.ofReal Mφ * ∫⁻ w, H_box.indicator (fun w ↦ ‖quadTwistedArch F k (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹) w‖ₑ) w ∂volume := by
  intro E; have hE_meas := measurableSet_gl2_inv_image_QTCU σ_κ hH_box
  have hE_σ (w) : σ_κ⁻¹ • w ∈ E ↔ w ∈ H_box := ⟨fun ⟨w', hw', h⟩ ↦ by dsimp only at h; rwa [show w = w' by simpa using congrArg (σ_κ • ·) h.symm], fun hw ↦ ⟨w, hw, rfl⟩⟩
  have h_arch (w) : quadTwistedTerm F P₀ k φ c γ₂.1 (σ_κ⁻¹ • w) = φ ((quadSigmaGL2Adele F d (componentRep P₀ c))⁻¹ * diagEmb γ₂.1 * componentRep P₀ c) * quadTwistedArch F k γ₂.1 (σ_κ⁻¹ • w) := by simp only [quadTwistedTerm, bergmanTranslateTerm, quadTwistedArch, mul_assoc]
  calc ∫⁻ z, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c γ₂.1 z‖ₑ) z ∂volume
      = ∫⁻ w, E.indicator (fun z ↦ ‖quadTwistedTerm F P₀ k φ c γ₂.1 z‖ₑ) (σ_κ⁻¹ • w) ∂volume := ((measurePreserving_gl2_hilbertHalfSpace σ_κ⁻¹).lintegral_comp ((quadTwistedTerm_measurable_QTCU F P₀ k φ c γ₂.1).indicator hE_meas)).symm
    _ ≤ ∫⁻ w, H_box.indicator (fun w ↦ ENNReal.ofReal Mφ * ‖quadTwistedArch F k (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹) w‖ₑ) w ∂volume := lintegral_mono fun w ↦ by
        by_cases hw : w ∈ H_box
        · rw [Set.indicator_of_mem ((hE_σ w).mpr hw), Set.indicator_of_mem hw, h_arch, eNorm_mul, ← quadTwistedArch_conj_smul F hσ k hσ_κ γ₂.2 (σ_κ⁻¹ • w), smul_inv_smul]; exact mul_le_mul_of_nonneg_right (hMφ_le _) bot_le
        · rw [Set.indicator_of_notMem (mt (hE_σ w).mp hw), Set.indicator_of_notMem hw]
    _ = ENNReal.ofReal Mφ * ∫⁻ w, H_box.indicator (fun w ↦ ‖quadTwistedArch F k (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹) w‖ₑ) w ∂volume := by
        rw [show (fun w ↦ H_box.indicator (fun w ↦ ENNReal.ofReal Mφ * ‖quadTwistedArch F k (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹) w‖ₑ) w) = fun w ↦ ENNReal.ofReal Mφ * H_box.indicator (fun w ↦ ‖quadTwistedArch F k (quadSigmaGL2 F d σ_κ * γ₂.1 * σ_κ⁻¹) w‖ₑ) w from funext fun w ↦ by by_cases hw : w ∈ H_box <;> simp [hw], lintegral_const_mul _ ((continuous_quadTwistedArch_cusp F k _).measurable.eNorm.indicator hH_box)]

lemma lintegral_mul_le_quotMeasureSubgroup_QTCU {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (P : PolarizationData K) (𝔫 : (Ideal (𝓞 K))⁰) (c : NarrowClassGroup K) (S₁ : Subgroup (projGamma P 𝔫 c)) {β g : HilbertHalfSpace K → ℝ≥0∞}
    (hβ : Measurable β) (hg : Measurable g) (hβ_sum : ∀ w, ∑' s : S₁, β (s • w) ≤ 1) (hg_inv : ∀ (s : S₁) (z : HilbertHalfSpace K), g (s • z) = g z) :
    ∫⁻ z, β z * g z ∂volume ≤ ∫⁻ w, g w ∂(quotMeasureSubgroup P 𝔫 c S₁) := by
  have : Countable (PGammaAt (K1 𝔫) (componentRep P c)) := countable_PGammaAt (K1 𝔫) (componentRep P c)
  have : Countable S₁ := Function.Injective.countable ((projGammaEquivPGammaAt P 𝔫 c).injective.comp Subtype.coe_injective)
  let _ : MeasurableSpace S₁ := ⊤; have : HasOrbitCutoff (Measure.count : Measure S₁) (HilbertHalfSpace K) := hasOrbitCutoff_quotMeasureSubgroup P 𝔫 c S₁
  let β₁ : HilbertHalfSpace K → ℝ≥0∞ := (Measure.count : Measure S₁).orbitCutoff; have hβ₁ : IsOrbitCutoff (Measure.count : Measure S₁) β₁ := Measure.isOrbitCutoff_orbitCutoff (Measure.count : Measure S₁)
  have hβ₁_sum : ∀ x, ∑' s : S₁, β₁ (s • x) = 1 := (isOrbitCutoff_count_iff.1 hβ₁).2
  have hmp (s : S₁) : MeasurePreserving (fun z : HilbertHalfSpace K ↦ s • z) volume volume := by
    rw [show (fun z : HilbertHalfSpace K ↦ s • z) = fun z ↦ (projGammaEquivPGammaAt P 𝔫 c s.1).1 • z from funext fun z ↦ (projGammaEquivPGammaAt_smul P 𝔫 c s.1 z).symm]; exact measurePreserving_smul_PGL2 (projGammaEquivPGammaAt P 𝔫 c s.1).1
  calc ∫⁻ z, β z * g z ∂volume
      = ∫⁻ z, ∑' s : S₁, β z * β₁ (s • z) * g z ∂volume := lintegral_congr fun z ↦ by
        rw [show β z * g z = β z * ((∑' s : S₁, β₁ (s • z)) * g z) by rw [hβ₁_sum z, one_mul], ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun s ↦ (mul_assoc _ _ _).symm
    _ = ∑' s : S₁, ∫⁻ z, β z * β₁ (s • z) * g (s • z) ∂volume := (lintegral_congr fun z ↦ tsum_congr fun s ↦ by rw [hg_inv s z]).trans (lintegral_tsum fun s ↦ ((hβ.mul (hβ₁.measurable.comp (hmp s).measurable)).mul (hg.comp (hmp s).measurable)).aemeasurable)
    _ = ∑' s : S₁, ∫⁻ w, β (s⁻¹ • w) * β₁ w * g w ∂volume := tsum_congr fun s ↦ by
        conv_rhs => rw [← (hmp s).lintegral_comp (f := fun w ↦ β (s⁻¹ • w) * β₁ w * g w) (((hβ.comp (hmp s⁻¹).measurable).mul hβ₁.measurable).mul hg)]
        exact lintegral_congr fun z ↦ by simp only [inv_smul_smul]
    _ = ∫⁻ w, (∑' s : S₁, β (s⁻¹ • w)) * β₁ w * g w ∂volume := (lintegral_tsum fun s ↦ (((hβ.comp (hmp s⁻¹).measurable).mul hβ₁.measurable).mul hg).aemeasurable).symm.trans (lintegral_congr fun w ↦ by change (∑' s : S₁, β (s⁻¹ • w) * β₁ w * g w) = _; simp_rw [← ENNReal.tsum_mul_right])
    _ ≤ ∫⁻ w, β₁ w * g w ∂volume := lintegral_mono fun w ↦ by
        have hle : ∑' s : S₁, β (s⁻¹ • w) ≤ 1 := by change ∑' s : S₁, β ((Equiv.inv S₁) s • w) ≤ 1; rw [(Equiv.inv S₁).tsum_eq (fun s : S₁ ↦ β (s • w))]; exact hβ_sum w
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hle bot_le).trans_eq (one_mul _)) bot_le
    _ = ∫⁻ w, g w ∂(quotMeasureSubgroup P 𝔫 c S₁) := by rw [quotMeasureSubgroup, Measure.cutoffMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hβ₁.measurable hg]; rfl
end Lib.HilbertGalois
