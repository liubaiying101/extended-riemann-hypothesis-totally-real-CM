module

public import Lib.HilbertModularForms.Silliman.Theta.ThetaSeriesTransform
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaGaussian
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaPoisson
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesBasic
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFinite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global `SL₂(F)` Transformation of `thetaAdelic` via Bruhat Decomposition

Proves linearity of `weilFinite D`, verifies the `slash m` formulas for `thetaAdelic D` on the
Bruhat generators (`swapSL_F`, `upperRightSL_F β`, `diagSL_F a`), and deduces the general global
Weil equivariance identity
`slash m (s : GL (Fin 2) F) (thetaAdelic D Φ) = thetaAdelic D (weilFinite D (diagEmbSL s) Φ)`
for every `Φ ∈ TestFn F (m + m)` and `s ∈ SL₂(F)`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn boxIndicator boxIndicator_mem_TestFn
  exists_eq_sum_boxIndicator slSwap slUpperRight slDiag diagEmbSL upperRightSL_F diagSL_F
  diagEmbSL_upperRight diagEmbSL_diag)

section WeilLinearity

variable {F : Type} [Field F] [NumberField F]

theorem partialFourierInv_add {m : ℕ} {Ψ₁ Ψ₂ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (h₁ : Ψ₁ ∈ TestFn F (m + m)) (h₂ : Ψ₂ ∈ TestFn F (m + m)) :
    partialFourierInv m (Ψ₁ + Ψ₂) = partialFourierInv m Ψ₁ + partialFourierInv m Ψ₂ := by
  ext x
  simp [partialFourierInv, partialFourier_add h₁ h₂, mul_add]

theorem partialFourierInv_smul {m : ℕ} (c : ℂ) (Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    partialFourierInv m (c • Ψ) = c • partialFourierInv m Ψ := by
  ext x
  simp [partialFourierInv, partialFourier_smul, mul_left_comm _ c]

theorem weilFinite_add {m p : ℕ} (D : ThetaLatticeData m p F)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {Φ₁ Φ₂ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ}
    (h₁ : Φ₁ ∈ TestFn F (m + m)) (h₂ : Φ₂ ∈ TestFn F (m + m)) :
    weilFinite D g (Φ₁ + Φ₂) = weilFinite D g Φ₁ + weilFinite D g Φ₂ := by
  have h1' := sl2PolarAct_mem_TestFn g (partialFourier_mem_TestFn (toU_mem_TestFn D h₁))
  have h2' := sl2PolarAct_mem_TestFn g (partialFourier_mem_TestFn (toU_mem_TestFn D h₂))
  have htoU : toU D (Φ₁ + Φ₂) = toU D Φ₁ + toU D Φ₂ := rfl
  have hsl : ∀ Ψ₁ Ψ₂ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ,
      sl2PolarAct m g (Ψ₁ + Ψ₂) = sl2PolarAct m g Ψ₁ + sl2PolarAct m g Ψ₂ := fun _ _ ↦ rfl
  have hfromU : ∀ Ψ₁ Ψ₂ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ,
      fromU D (Ψ₁ + Ψ₂) = fromU D Ψ₁ + fromU D Ψ₂ := fun _ _ ↦ rfl
  rw [weilFinite, htoU, partialFourier_add (toU_mem_TestFn D h₁) (toU_mem_TestFn D h₂), hsl,
    partialFourierInv_add h1' h2', hfromU]
  rfl

theorem weilFinite_smul {m p : ℕ} (D : ThetaLatticeData m p F)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F]) (c : ℂ)
    (Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) :
    weilFinite D g (c • Φ) = c • weilFinite D g Φ := by
  have htoU : toU D (c • Φ) = c • toU D Φ := rfl
  have hsl : ∀ Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ,
      sl2PolarAct m g (c • Ψ) = c • sl2PolarAct m g Ψ := fun _ ↦ rfl
  have hfromU : ∀ Ψ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ, fromU D (c • Ψ) = c • fromU D Ψ :=
    fun _ ↦ rfl
  rw [weilFinite, htoU, partialFourier_smul, hsl, partialFourierInv_smul, hfromU]
  rfl

theorem weilFinite_zero {m p : ℕ} (D : ThetaLatticeData m p F)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    weilFinite D g (0 : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) = 0 := by
  simpa using weilFinite_smul D g 0 0

theorem weilFinite_sum {m p : ℕ} (D : ThetaLatticeData m p F)
    (g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    {κ : Type*} (s : Finset κ) (f : κ → (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ)
    (hf : ∀ i ∈ s, f i ∈ TestFn F (m + m)) :
    weilFinite D g (∑ i ∈ s, f i) = ∑ i ∈ s, weilFinite D g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [weilFinite_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weilFinite_add D g
        (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end WeilLinearity

section GlobalSL2Action

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma diagEmbSL_swap_eq : diagEmbSL (swapSL_F (F := F)) = slSwap := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change algebraMap F 𝔸ᶠ[𝓞 F, F] ((swapSL_F (F := F)).1 i j) = (slSwap (F := F)).1 i j
  fin_cases i <;> fin_cases j <;> simp [swapSL_F, slSwap]

omit [NumberField.IsTotallyReal F] in
private lemma sl_mem_GL2Plus (s : Matrix.SpecialLinearGroup (Fin 2) F) :
    (s : GL (Fin 2) F) ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]
  have hdet : ((s : GL (Fin 2) F).det : F) = 1 := by
    change s.1.det = 1; exact s.2
  rw [hdet]
  exact NumberField.isTotallyPositive_one

private lemma slash_add (k : ℤ) (γ : GL (Fin 2) F) (φ₁ φ₂ : HilbertHalfSpace F → ℂ) :
    slash k γ (φ₁ + φ₂) = slash k γ φ₁ + slash k γ φ₂ := by
  ext z; simp [slash, mul_add]

private lemma slash_smul (k : ℤ) (γ : GL (Fin 2) F) (c : ℂ) (φ : HilbertHalfSpace F → ℂ) :
    slash k γ (c • φ) = c • slash k γ φ := by
  ext z; simp [slash]; ring

private lemma slash_sum (k : ℤ) (γ : GL (Fin 2) F) {κ : Type*} (s : Finset κ)
    (f : κ → HilbertHalfSpace F → ℂ) :
    slash k γ (∑ i ∈ s, f i) = ∑ i ∈ s, slash k γ (f i) := by
  induction s using Finset.induction_on with
  | empty => ext z; simp [slash]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, slash_add, ih]

theorem slash_m_thetaAdelic_swap {m p : ℕ} (D : ThetaLatticeData m p F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    slash (m : ℤ) (swapSL_F (F := F) : GL (Fin 2) F) (thetaAdelic D Φ) =
      thetaAdelic D (weilFinite D (diagEmbSL (swapSL_F (F := F))) Φ) := by
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΦ
  have hfn : Φ = ∑ b ∈ s, c b • boxIndicator I b := funext fun x ↦ by
    simp [Finset.sum_apply, hc x]
  have hmem : ∀ b ∈ s, c b • boxIndicator I b ∈ TestFn F (m + m) := fun b _ ↦
    (TestFn F (m + m)).smul_mem _ (boxIndicator_mem_TestFn I b)
  rw [hfn, diagEmbSL_swap_eq, thetaAdelic_sum D s _ hmem, slash_sum,
    weilFinite_sum D _ s _ hmem,
    thetaAdelic_sum D s _ fun b hb ↦ weilFinite_mem_TestFn D _ (hmem b hb)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [thetaAdelic_smul, slash_smul, weilFinite_smul, thetaAdelic_smul,
    slash_m_thetaAdelic_swap_box]

private lemma sl_smul_apply (s : Matrix.SpecialLinearGroup (Fin 2) F) (z : HilbertHalfSpace F)
    (w : InfinitePlace F) :
    (((s : GL (Fin 2) F) • z) w : ℂ) =
      ((realEmb w (s.1 0 0) : ℂ) * (z w : ℂ) + (realEmb w (s.1 0 1) : ℂ)) /
        ((realEmb w (s.1 1 0) : ℂ) * (z w : ℂ) + (realEmb w (s.1 1 1) : ℂ)) := by
  rw [Lib.HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul]
  have hdet' : ((toGLReal w (s : GL (Fin 2) F)).1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    change ((realEmb w).mapMatrix s.1).det = 1; rw [← RingHom.map_det, s.2, map_one]
  have hσ : UpperHalfPlane.σ (toGLReal w (s : GL (Fin 2) F)) = ContinuousAlgEquiv.refl ℝ ℂ := by
    simp [UpperHalfPlane.σ, hdet']
  rw [UpperHalfPlane.num, UpperHalfPlane.denom, hσ]; rfl

private lemma sl_denom_apply (s : Matrix.SpecialLinearGroup (Fin 2) F) (z : HilbertHalfSpace F)
    (w : InfinitePlace F) :
    UpperHalfPlane.denom (toGLReal w (s : GL (Fin 2) F)) (z w) =
      (realEmb w (s.1 1 0) : ℂ) * (z w : ℂ) + (realEmb w (s.1 1 1) : ℂ) := by
  rw [UpperHalfPlane.denom]; rfl

theorem slash_m_thetaAdelic_upperRight {m p : ℕ} (D : ThetaLatticeData m p F) (β : F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    slash (m : ℤ) (upperRightSL_F β : GL (Fin 2) F) (thetaAdelic D Φ) =
      thetaAdelic D (weilFinite D (diagEmbSL (upperRightSL_F β)) Φ) := by
  ext z
  dsimp only [slash]
  have hauto : automorphyFactor (m : ℤ) (upperRightSL_F β : GL (Fin 2) F) z = 1 := by
    have hdet1 : (upperRightSL_F β : GL (Fin 2) F).det = 1 := by
      ext; change (upperRightSL_F β).1.det = 1; exact (upperRightSL_F β).2
    have hd : ∀ w, UpperHalfPlane.denom (toGLReal w (upperRightSL_F β)) (z w) = 1 := fun w ↦ by
      rw [sl_denom_apply]; simp [upperRightSL_F]
    simp [automorphyFactor, detNormFactor, hdet1, hd]
  rw [hauto, one_mul, diagEmbSL_upperRight, weilFinite_slUpperRight D _ hΦ]
  dsimp only [thetaAdelic]
  refine tsum_congr fun x ↦ ?_
  have heF : eF (Q_mat D.G x) ((upperRightSL_F β : GL (Fin 2) F) • z) =
      eF (Q_mat D.G x) z *
        (finiteAdeleAddChar F (algebraMap F 𝔸ᶠ[𝓞 F, F] β * Q_mat D.G (diagVec x)) : ℂ) := by
    have hQ : algebraMap F 𝔸ᶠ[𝓞 F, F] β * Q_mat D.G (diagVec x) =
        algebraMap F 𝔸ᶠ[𝓞 F, F] (β * Q_mat D.G x) := by
      rw [← map_Q_mat D.G (algebraMap F 𝔸ᶠ[𝓞 F, F]) x, ← map_mul]
    rw [hQ, finiteAdeleAddChar_algebraMap, TauCeti.numberFieldTraceChar_apply, Real.fourierChar_apply,
      trace_eq_sum_realEmb]
    have hsm : ∀ w, (((upperRightSL_F β : GL (Fin 2) F) • z) w : ℂ) =
        (z w : ℂ) + (realEmb w β : ℂ) := fun w ↦ by
      rw [sl_smul_apply]; simp [upperRightSL_F]
    simp only [eF, Complex.ofReal_sum, Complex.ofReal_mul, hsm, mul_add,
      Finset.sum_add_distrib, Complex.exp_add]
    congr 1; congr 1
    simp only [map_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [heF]; ring

private lemma diagSL_F_smul (a : Fˣ) (z : HilbertHalfSpace F) (w : InfinitePlace F) :
    ((((diagSL_F a : GL (Fin 2) F) • z) w : ℂ)) =
      ((realEmb w (a : F) : ℂ) ^ 2) * (z w : ℂ) := by
  rw [sl_smul_apply]
  simp [diagSL_F, div_inv_eq_mul]; ring

private lemma distribHaarChar_finite_unitEmbedding (a : Fˣ) :
    (distribHaarChar 𝔸ᶠ[𝓞 F, F]
        (Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom a) : ℝ) =
      |(Algebra.norm ℚ (a : F) : ℝ)|⁻¹ := by
  let x := IdeleGroup.unitEmbedding (𝓞 F) F a
  have h1 : distribHaarChar (AdeleRing (𝓞 F) F) x = 1 := by
    rw [distribHaarChar_adeleRing, ideleNorm_unitEmbedding]; rfl
  have hmul := @distribHaarChar_adeleRing_eq_mul F _ _ x
  rw [h1] at hmul
  have hfin : IdeleGroup.toFiniteIdele (𝓞 F) F x =
      Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom a := by
    apply Units.ext; rw [IdeleGroup.coe_toFiniteIdele]; rfl
  have hinf : (distribHaarChar (InfiniteAdeleRing F)
      (Units.map (MonoidHom.fst (InfiniteAdeleRing F) 𝔸ᶠ[𝓞 F, F]) x) : ℝ) =
      |(Algebra.norm ℚ (a : F) : ℝ)| := by
    have hprod : (distribHaarChar (InfiniteAdeleRing F)
        (Units.map (MonoidHom.fst (InfiniteAdeleRing F) 𝔸ᶠ[𝓞 F, F]) x) : ℝ) =
        ∏ w : InfinitePlace F, completionNormalizedAbsValue w (w.ideleInfiniteCoord x) := by
      rw [distribHaarChar_infiniteAdeleRing, NNReal.coe_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [NNReal.coe_pow]
      simp [completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord]
    rw [hprod]
    simp only [x, InfinitePlace.ideleInfiniteCoord_unitEmbedding, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, completionNormalizedAbsValue_algebraMap,
      InfinitePlace.prod_eq_abs_norm]
    norm_cast
  rw [hfin] at hmul
  have hmulR := congrArg NNReal.toReal hmul
  rw [NNReal.coe_one, NNReal.coe_mul, hinf] at hmulR
  exact eq_inv_of_mul_eq_one_right hmulR.symm

private lemma prod_realEmb_eq_norm_self (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

theorem slash_m_thetaAdelic_diag {m p : ℕ} (D : ThetaLatticeData m p F) (a : Fˣ)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m)) :
    slash (m : ℤ) (diagSL_F a : GL (Fin 2) F) (thetaAdelic D Φ) =
      thetaAdelic D (weilFinite D (diagEmbSL (diagSL_F a)) Φ) := by
  ext z
  dsimp only [slash]
  have hauto : automorphyFactor (m : ℤ) (diagSL_F a : GL (Fin 2) F) z =
      ((|(Algebra.norm ℚ (a : F) : ℝ)| ^ m : ℝ) : ℂ) := by
    have hdet1 : (diagSL_F a : GL (Fin 2) F).det = 1 := by
      ext; change (diagSL_F a).1.det = 1; simp [diagSL_F]
    have hd : ∀ w : InfinitePlace F,
        UpperHalfPlane.denom (toGLReal w (diagSL_F a)) (z w) = ((realEmb w (a : F) : ℂ)⁻¹) :=
      fun w ↦ by rw [sl_denom_apply]; simp [diagSL_F]
    simp only [automorphyFactor, detNormFactor, hdet1, Units.val_one, map_one, Rat.cast_one,
      abs_one, Real.one_rpow, Complex.ofReal_one, one_mul, hd, inv_zpow', neg_neg, zpow_natCast]
    norm_cast
    rw [Finset.prod_pow, prod_realEmb_eq_norm_self]
    obtain ⟨r, hr⟩ := D.hm_even
    rw [show m = 2 * r by omega, pow_mul, pow_mul, sq_abs]
    push_cast; rfl
  rw [hauto, diagEmbSL_diag, weilFinite_slDiag D _ hΦ, thetaAdelic, thetaAdelic]
  simp only [distribHaarChar_finite_unitEmbedding, inv_inv, Complex.ofReal_pow]
  simp_rw [mul_left_comm (eF _ z) _]
  rw [tsum_mul_left]
  congr 1
  let e : (Fin (m + m) → F) ≃ (Fin (m + m) → F) :=
    { toFun := fun x ↦ ((a⁻¹ : Fˣ) : F) • x
      invFun := fun x ↦ (a : F) • x
      left_inv := fun x ↦ by simp [smul_smul]
      right_inv := fun x ↦ by simp [smul_smul] }
  rw [← e.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  have heF : eF (Q_mat D.G (e y)) ((diagSL_F a : GL (Fin 2) F) • z) = eF (Q_mat D.G y) z := by
    simp only [eF, diagSL_F_smul]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hq : Q_mat D.G (((a⁻¹ : Fˣ) : F) • y) = (a : F)⁻¹ ^ 2 * Q_mat D.G y := by
      simpa using Q_mat_smul D.G ((a⁻¹ : Fˣ) : F) y
    simp only [e, Equiv.coe_fn_mk]
    rw [hq, map_mul, map_pow, map_inv₀, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hne : (realEmb w (a : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr a.ne_zero)
    field_simp [hne]
  have hdiag : diagVec (e y) =
      (((Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom a)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
        diagVec y := by
    ext i; simp [e, diagVec, map_mul]
  change eF (Q_mat D.G (e y)) _ * Φ (diagVec (e y)) = eF (Q_mat D.G y) z * Φ _
  rw [heF, hdiag]

omit [NumberField.IsTotallyReal F] in
private lemma sl2_bruhat_decomp (s : Matrix.SpecialLinearGroup (Fin 2) F) :
    (∃ (a : Fˣ) (β : F), s = diagSL_F a * upperRightSL_F β) ∨
      (∃ (α : F) (c : Fˣ) (β : F),
        s = upperRightSL_F α * swapSL_F * diagSL_F c * upperRightSL_F β) := by
  by_cases hc : s.1 1 0 = 0
  · left
    have hdet : s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact s.2
    rw [hc, mul_zero, sub_zero] at hdet
    have ha0 : s.1 0 0 ≠ 0 := fun h0 ↦ by simp [h0] at hdet
    let a : Fˣ := Units.mk0 (s.1 0 0) ha0
    have hd : s.1 1 1 = (a : F)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    refine ⟨a, (a : F)⁻¹ * s.1 0 1, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    change s.1 i j = (diagSL_F a * upperRightSL_F ((a : F)⁻¹ * s.1 0 1)).1 i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [diagSL_F, upperRightSL_F, a, hd, hc]
    exact (mul_inv_cancel_left₀ ha0 _).symm
  · right
    let c : Fˣ := Units.mk0 (s.1 1 0) hc
    let α : F := s.1 0 0 / (c : F)
    let β : F := s.1 1 1 / (c : F)
    refine ⟨α, c, β, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    have hdet : s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact s.2
    change s.1 i j = (upperRightSL_F α * swapSL_F * diagSL_F c * upperRightSL_F β).1 i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [upperRightSL_F, swapSL_F, diagSL_F, α, β, c]
    · field_simp [hc]
    · field_simp [hc]; linear_combination -hdet
    · field_simp [hc]

theorem slash_m_thetaAdelic {m p : ℕ} (D : ThetaLatticeData m p F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m))
    (s : Matrix.SpecialLinearGroup (Fin 2) F) :
    slash (m : ℤ) (s : GL (Fin 2) F) (thetaAdelic D Φ) =
      thetaAdelic D (weilFinite D (diagEmbSL s) Φ) := by
  have hmul : ∀ (s₁ s₂ : Matrix.SpecialLinearGroup (Fin 2) F),
      (∀ Ψ ∈ TestFn F (m + m), slash (m : ℤ) (s₁ : GL (Fin 2) F) (thetaAdelic D Ψ) =
        thetaAdelic D (weilFinite D (diagEmbSL s₁) Ψ)) →
      (∀ Ψ ∈ TestFn F (m + m), slash (m : ℤ) (s₂ : GL (Fin 2) F) (thetaAdelic D Ψ) =
        thetaAdelic D (weilFinite D (diagEmbSL s₂) Ψ)) →
      ∀ Ψ ∈ TestFn F (m + m),
        slash (m : ℤ) ((s₁ * s₂ : Matrix.SpecialLinearGroup (Fin 2) F) : GL (Fin 2) F)
            (thetaAdelic D Ψ) =
          thetaAdelic D (weilFinite D (diagEmbSL (s₁ * s₂)) Ψ) := by
    intro s₁ s₂ h1 h2 Ψ hΨ
    have hgl : ((s₁ * s₂ : Matrix.SpecialLinearGroup (Fin 2) F) : GL (Fin 2) F) =
        (s₁ : GL (Fin 2) F) * (s₂ : GL (Fin 2) F) := map_mul _ s₁ s₂
    rw [hgl, slash_mul (m : ℤ) (sl_mem_GL2Plus s₁) (sl_mem_GL2Plus s₂), h1 Ψ hΨ,
      h2 _ (weilFinite_mem_TestFn D _ hΨ), map_mul, weilFinite_mul D _ _ hΨ]
  rcases sl2_bruhat_decomp s with ⟨a, β, rfl⟩ | ⟨α, c, β, rfl⟩
  · exact hmul (diagSL_F a) (upperRightSL_F β) (fun _ h ↦ slash_m_thetaAdelic_diag D a h)
      (fun _ h ↦ slash_m_thetaAdelic_upperRight D β h) Φ hΦ
  · exact hmul (upperRightSL_F α * swapSL_F * diagSL_F c) (upperRightSL_F β)
      (hmul (upperRightSL_F α * swapSL_F) (diagSL_F c)
        (hmul (upperRightSL_F α) swapSL_F (fun _ h ↦ slash_m_thetaAdelic_upperRight D α h)
          (fun _ h ↦ slash_m_thetaAdelic_swap D h))
        (fun _ h ↦ slash_m_thetaAdelic_diag D c h))
      (fun _ h ↦ slash_m_thetaAdelic_upperRight D β h) Φ hΦ

end GlobalSL2Action

end Lib.HilbertModularForms.Silliman.ThetaGeneric
