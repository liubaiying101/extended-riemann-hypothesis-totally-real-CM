module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefQuotMeasure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma toGL2Real_det_pos (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {γ : D.Carrierˣ} (hγ : γ ∈ D.plusGroup τ₀) :
    0 < ((D.toGL2Real τ₀ hsplit γ).det : ℝ) := by
  have hdet : ((D.toGL2Real τ₀ hsplit γ).det : ℝ) = realEmb τ₀ (D.nrd γ.val) := by
    change (Classical.choice hsplit (quatMap (realEmb τ₀) γ.val)).det = _
    rw [algEquiv_det_eq_quatNrd']; simp [QuatAlg.nrd, quatNrd, quatMap]
  exact hdet ▸ hγ

lemma indefSlash_one (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F)
    (f : UpperHalfPlane → IndefWeightSpace F τ₀ w) :
    indefSlash D τ₀ hsplit w 1 f = f := by
  let _ := ‹NumberField F›
  ext z i
  simp [indefSlash, UpperHalfPlane.denom]

lemma indefSlash_mul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F)
    {γ₁ γ₂ : D.Carrierˣ} (hγ₁ : γ₁ ∈ D.plusGroup τ₀) (hγ₂ : γ₂ ∈ D.plusGroup τ₀)
    (f : UpperHalfPlane → IndefWeightSpace F τ₀ w) :
    indefSlash D τ₀ hsplit w (γ₂ * γ₁) f =
      indefSlash D τ₀ hsplit w γ₁ (indefSlash D τ₀ hsplit w γ₂ f) := by
  let _ := hγ₂; ext z i
  have hdet₁ : 0 < ((D.toGL2Real τ₀ hsplit γ₁).det : ℝ) := toGL2Real_det_pos D τ₀ hsplit hγ₁
  have hσ : UpperHalfPlane.σ (D.toGL2Real τ₀ hsplit γ₁) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left hdet₁]
  have hden : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ₂ * D.toGL2Real τ₀ hsplit γ₁) z =
      UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ₂) (((D.toGL2Real τ₀ hsplit γ₁) • z : UpperHalfPlane) : ℂ) *
        UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ₁) z := by
    rw [UpperHalfPlane.denom_cocycle_σ, hσ, ContinuousAlgEquiv.refl_apply]
  simp only [indefSlash, Pi.smul_apply, smul_eq_mul, map_mul, Units.val_mul, mul_smul, hden,
    Complex.ofReal_mul, mul_zpow]
  ring

def indefOfComponents (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    (F_fn : IndefDoubleCoset D τ₀ K → UpperHalfPlane → IndefWeightSpace F τ₀ w) :
    IndefQuatFn D τ₀ w := fun z g ↦
  let q := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g
  let hex := Quotient.exact (Quotient.out_eq q)
  let γ : D.plusGroup τ₀ := hex.choose
  indefSlash D τ₀ hsplit w γ.1⁻¹ (fun u ↦ D.indefWeightRep τ₀ w γ.1 (F_fn q u)) z

lemma indefOfComponents_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {F_fn : IndefDoubleCoset D τ₀ K → UpperHalfPlane → IndefWeightSpace F τ₀ w}
    (hslash : ∀ (q : IndefDoubleCoset D τ₀ K) (δ : D.plusGroup τ₀),
      δ ∈ D.indefCosetStab τ₀ K q.out → ∀ z,
        indefSlash D τ₀ hsplit w δ.1 (F_fn q) z = D.indefWeightRep τ₀ w δ.1 (F_fn q z))
    {q : IndefDoubleCoset D τ₀ K} {g : D.QuatAdelic} {γ : D.plusGroup τ₀} {u : K}
    (hg : g = D.diagEmb γ.1 * q.out * (u : D.QuatAdelic)) (z : UpperHalfPlane) :
    indefOfComponents D τ₀ hsplit w K F_fn z g =
      indefSlash D τ₀ hsplit w γ.1⁻¹ (fun v ↦ D.indefWeightRep τ₀ w γ.1 (F_fn q v)) z := by
  have hq : Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g = q :=
    (Quotient.sound (show (indefDoubleCosetSetoid D τ₀ K).r q.out g from ⟨γ, u, hg⟩)).symm.trans (Quotient.out_eq q)
  dsimp only [indefOfComponents]
  set q₀ := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g
  set hex := Quotient.exact (Quotient.out_eq q₀)
  set γ₁ : D.plusGroup τ₀ := hex.choose
  set u₁ : K := hex.choose_spec.choose
  have hg₁ : g = D.diagEmb γ₁.1 * q₀.out * (u₁ : D.QuatAdelic) := hex.choose_spec.choose_spec
  subst hq
  let δ : D.plusGroup τ₀ := γ₁⁻¹ * γ
  have hδ : δ ∈ D.indefCosetStab τ₀ K q₀.out := by
    refine ⟨u₁ * u⁻¹, K.mul_mem u₁.2 (K.inv_mem u.2), Units.ext ?_⟩
    have heq := hg₁.symm.trans hg
    have h1 := congrArg (fun x : D.QuatAdelic ↦
      (q₀.out * (D.diagEmb γ₁.1)⁻¹ * x * (u : D.QuatAdelic)⁻¹ * q₀.out⁻¹ : D.QuatAdelic)) heq
    have h2 : (q₀.out * ((u₁ : D.QuatAdelic) * (u : D.QuatAdelic)⁻¹) * q₀.out⁻¹ : D.QuatAdelic) =
        D.diagEmb (γ₁⁻¹ * γ).1 := by
      simpa [mul_assoc, map_mul, map_inv] using h1
    simpa [MulAut.conj_apply, δ] using congrArg Units.val h2
  have hγ_eq : γ = γ₁ * δ := by simp [δ]
  have hrep_eq : (fun v ↦ D.indefWeightRep τ₀ w γ.1 (F_fn q₀ v)) =
      fun v ↦ D.indefWeightRep τ₀ w γ₁.1 (D.indefWeightRep τ₀ w δ.1 (F_fn q₀ v)) := by
    ext v i; simp [hγ_eq, map_mul]
  have hδ_inv : indefSlash D τ₀ hsplit w δ.1⁻¹ (fun v ↦ D.indefWeightRep τ₀ w δ.1 (F_fn q₀ v)) =
      F_fn q₀ := by
    have h1 : (fun v ↦ D.indefWeightRep τ₀ w δ.1 (F_fn q₀ v)) = indefSlash D τ₀ hsplit w δ.1 (F_fn q₀) :=
      funext fun v ↦ (hslash q₀ δ hδ v).symm
    rw [h1, ← indefSlash_mul D τ₀ hsplit w ((D.plusGroup τ₀).inv_mem δ.2) δ.2,
      mul_inv_cancel, indefSlash_one]
  rw [hrep_eq, show (γ.1⁻¹ : D.Carrierˣ) = δ.1⁻¹ * γ₁.1⁻¹ from by simp [hγ_eq, mul_inv_rev],
    indefSlash_mul D τ₀ hsplit w ((D.plusGroup τ₀).inv_mem γ₁.2) ((D.plusGroup τ₀).inv_mem δ.2)]
  have hinner : indefSlash D τ₀ hsplit w δ.1⁻¹
      (fun x ↦ D.indefWeightRep τ₀ w γ₁.1 (D.indefWeightRep τ₀ w δ.1 (F_fn q₀ x))) =
      fun v ↦ D.indefWeightRep τ₀ w γ₁.1 (F_fn q₀ v) := by
    ext v i
    have hcomm : indefSlash D τ₀ hsplit w δ.1⁻¹
          (fun x ↦ D.indefWeightRep τ₀ w γ₁.1 (D.indefWeightRep τ₀ w δ.1 (F_fn q₀ x))) v =
        D.indefWeightRep τ₀ w γ₁.1
          (indefSlash D τ₀ hsplit w δ.1⁻¹ (fun x ↦ D.indefWeightRep τ₀ w δ.1 (F_fn q₀ x)) v) := by
      simp [indefSlash, map_smul]
    rw [hcomm, hδ_inv]
  rw [hinner]

lemma indefOfComponents_mem (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {F_fn : IndefDoubleCoset D τ₀ K → UpperHalfPlane → IndefWeightSpace F τ₀ w}
    (hslash : ∀ (q : IndefDoubleCoset D τ₀ K) (δ : D.plusGroup τ₀),
      δ ∈ D.indefCosetStab τ₀ K q.out → ∀ z,
        indefSlash D τ₀ hsplit w δ.1 (F_fn q) z = D.indefWeightRep τ₀ w δ.1 (F_fn q z))
    (hhol : ∀ (q : IndefDoubleCoset D τ₀ K)
      (i : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)),
      DifferentiableOn ℂ (fun z : ℂ ↦ F_fn q (UpperHalfPlane.ofComplex z) i) {z : ℂ | 0 < z.im}) :
    indefOfComponents D τ₀ hsplit w K F_fn ∈ IndefQuatForms D τ₀ hsplit w K := by
  refine ⟨fun γ₀ hγ₀ g z ↦ ?_, fun u hu z g ↦ ?_, fun g i ↦ ?_⟩
  · let q := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g
    obtain ⟨γ, u, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have hg' : D.diagEmb γ₀ * g = D.diagEmb (⟨γ₀, hγ₀⟩ * γ).1 * q.out * (u : D.QuatAdelic) := by
      rw [hg]; simp [map_mul, mul_assoc]
    have hfun1 : (fun v ↦ indefOfComponents D τ₀ hsplit w K F_fn v (D.diagEmb γ₀ * g)) =
        indefSlash D τ₀ hsplit w (⟨γ₀, hγ₀⟩ * γ).1⁻¹
          (fun y ↦ D.indefWeightRep τ₀ w (⟨γ₀, hγ₀⟩ * γ).1 (F_fn q y)) :=
      funext fun v ↦ indefOfComponents_eq D τ₀ hsplit w K hslash hg' v
    have hfun2 : (fun v ↦ indefOfComponents D τ₀ hsplit w K F_fn v g) =
        indefSlash D τ₀ hsplit w γ.1⁻¹ (fun y ↦ D.indefWeightRep τ₀ w γ.1 (F_fn q y)) :=
      funext fun v ↦ indefOfComponents_eq D τ₀ hsplit w K hslash hg v
    have hinv_eq : ((⟨γ₀, hγ₀⟩ * γ).1⁻¹ : D.Carrierˣ) = γ.1⁻¹ * γ₀⁻¹ := by simp [mul_inv_rev]
    have hinv_mem : γ.1⁻¹ * γ₀⁻¹ ∈ D.plusGroup τ₀ := by
      rw [← hinv_eq]; exact (D.plusGroup τ₀).inv_mem (mul_mem hγ₀ γ.2)
    change indefSlash D τ₀ hsplit w γ₀ (fun v ↦ indefOfComponents D τ₀ hsplit w K F_fn v (D.diagEmb γ₀ * g)) z =
      D.indefWeightRep τ₀ w γ₀ (indefOfComponents D τ₀ hsplit w K F_fn z g)
    rw [hfun1, indefOfComponents_eq D τ₀ hsplit w K hslash hg z, hinv_eq,
      ← indefSlash_mul D τ₀ hsplit w hγ₀ hinv_mem,
      show γ.1⁻¹ * γ₀⁻¹ * γ₀ = γ.1⁻¹ by group]
    have hcomm : indefSlash D τ₀ hsplit w γ.1⁻¹
          (fun y ↦ D.indefWeightRep τ₀ w (⟨γ₀, hγ₀⟩ * γ).1 (F_fn q y)) z =
        D.indefWeightRep τ₀ w γ₀
          (indefSlash D τ₀ hsplit w γ.1⁻¹ (fun y ↦ D.indefWeightRep τ₀ w γ.1 (F_fn q y)) z) := by
      simp [indefSlash, map_smul, map_mul]
    exact hcomm
  · let q := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g
    obtain ⟨γ, u₀, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have hg' : g * u = D.diagEmb γ.1 * q.out * ((u₀ * ⟨u, hu⟩ : K) : D.QuatAdelic) := by
      rw [hg]; simp [mul_assoc]
    rw [indefOfComponents_eq D τ₀ hsplit w K hslash hg' z,
      indefOfComponents_eq D τ₀ hsplit w K hslash hg z]
  · let q := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) g
    obtain ⟨γ, u, hg⟩ := Quotient.exact (Quotient.out_eq q)
    have heq : (fun z : ℂ ↦ indefOfComponents D τ₀ hsplit w K F_fn (UpperHalfPlane.ofComplex z) g i) =
        fun z : ℂ ↦
          (((realEmb τ₀ (D.nrd γ⁻¹.1.val) : ℂ) ^ (1 - w.detPow τ₀)) *
            (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ⁻¹.1) (UpperHalfPlane.ofComplex z)) ^ (-(w.k τ₀ : ℤ))) *
          (D.indefWeightRep τ₀ w γ.1 (F_fn q ((D.toGL2Real τ₀ hsplit γ⁻¹.1) • UpperHalfPlane.ofComplex z)) i) := by
      ext z; rw [indefOfComponents_eq D τ₀ hsplit w K hslash hg (UpperHalfPlane.ofComplex z)]; rfl
    rw [heq]
    let g_r := D.toGL2Real τ₀ hsplit γ⁻¹.1
    have hg_det : 0 < (g_r.det : ℝ) := toGL2Real_det_pos D τ₀ hsplit ((D.plusGroup τ₀).inv_mem γ.2)
    have hden_diff : DifferentiableOn ℂ (fun z : ℂ ↦ UpperHalfPlane.denom g_r (UpperHalfPlane.ofComplex z))
        {z : ℂ | 0 < z.im} := by
      refine DifferentiableOn.congr (f := fun z : ℂ ↦ (g_r.val 1 0 : ℂ) * z + g_r.val 1 1)
        (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)) fun z hz ↦ ?_
      simp [UpperHalfPlane.denom, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    have hden_pow : DifferentiableOn ℂ
        (fun z : ℂ ↦ (UpperHalfPlane.denom g_r (UpperHalfPlane.ofComplex z)) ^ (-(w.k τ₀ : ℤ)))
        {z : ℂ | 0 < z.im} :=
      hden_diff.zpow (Or.inl fun z _ ↦ UpperHalfPlane.denom_ne_zero _ _)
    let mob : ℂ → ℂ := fun z ↦ ((g_r.val 0 0 : ℂ) * z + g_r.val 0 1) / ((g_r.val 1 0 : ℂ) * z + g_r.val 1 1)
    have hmob_diff : DifferentiableOn ℂ mob {z : ℂ | 0 < z.im} :=
      (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _)).div
        (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _))
        fun z hz ↦ by simpa [UpperHalfPlane.denom, UpperHalfPlane.ofComplex_apply_of_im_pos hz] using
          UpperHalfPlane.denom_ne_zero g_r (UpperHalfPlane.ofComplex z)
    have hmob_maps : Set.MapsTo mob {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z (hz : 0 < z.im) ↦ by
      have him : ((g_r • UpperHalfPlane.ofComplex z : UpperHalfPlane) : ℂ) = mob z := by
        rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
        simp [mob, UpperHalfPlane.num, UpperHalfPlane.denom, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      rw [Set.mem_ofPred_eq, ← him]; exact (g_r • UpperHalfPlane.ofComplex z).im_pos
    have hF_comp (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
        DifferentiableOn ℂ (fun z : ℂ ↦ F_fn q (g_r • UpperHalfPlane.ofComplex z) j) {z : ℂ | 0 < z.im} := by
      refine ((hhol q j).comp hmob_diff hmob_maps).congr fun z (hz : 0 < z.im) ↦ ?_
      have him : ((g_r • UpperHalfPlane.ofComplex z : UpperHalfPlane) : ℂ) = mob z := by
        rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
        simp [mob, UpperHalfPlane.num, UpperHalfPlane.denom, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      dsimp only [Function.comp_apply]; congr 1; ext1
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hmob_maps hz), UpperHalfPlane.coe_mk, him]
    have hrep_diff : DifferentiableOn ℂ
        (fun z : ℂ ↦ D.indefWeightRep τ₀ w γ.1 (F_fn q (g_r • UpperHalfPlane.ofComplex z)) i)
        {z : ℂ | 0 < z.im} := by
      let Widx := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
      let repMat : Matrix Widx Widx ℂ := fun r c ↦
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((D.toGL2Complex τ.1 γ.1).det.val) ^ w.detPow τ.1) *
          ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ.1).val (r τ) (c τ)
      have hsum : (fun z : ℂ ↦ D.indefWeightRep τ₀ w γ.1 (F_fn q (g_r • UpperHalfPlane.ofComplex z)) i) =
          fun z : ℂ ↦ ∑ j, repMat i j * F_fn q (g_r • UpperHalfPlane.ofComplex z) j := rfl
      rw [hsum]
      exact DifferentiableOn.fun_sum fun j _ ↦ (hF_comp j).const_mul (repMat i j)
    exact ((differentiableOn_const _).mul hden_pow).mul hrep_diff

def peterssonIntegrandIndef (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (k₀ : ℤ) (f₁ f₂ : IndefQuatFn D τ₀ w) (z : UpperHalfPlane) (g : D.QuatAdelic) : ℂ :=
  ((finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) : ℝ) : ℂ) *
    indefWeightInner D τ₀ w (f₁ z g) (f₂ z g) * (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ)

lemma peterssonIntegrandIndef_smul (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {f₁ f₂ : IndefQuatFn D τ₀ w}
    (hf₁ : f₁ ∈ IndefQuatForms D τ₀ hsplit w K) (hf₂ : f₂ ∈ IndefQuatForms D τ₀ hsplit w K)
    {γ : D.plusGroup τ₀} {u : K} (z : UpperHalfPlane) (g : D.QuatAdelic) :
    peterssonIntegrandIndef D τ₀ w k₀ f₁ f₂ ((D.toGL2Real τ₀ hsplit γ.1) • z)
        (D.diagEmb γ.1 * g * (u : D.QuatAdelic)) =
      peterssonIntegrandIndef D τ₀ w k₀ f₁ f₂ z g := by
  let g_γ := D.toGL2Real τ₀ hsplit γ.1
  have hdet_pos : 0 < (g_γ.det : ℝ) := toGL2Real_det_pos D τ₀ hsplit γ.2
  have hdet_eq : (g_γ.det : ℝ) = realEmb τ₀ (D.nrd γ.1.val) := by
    change (Classical.choice hsplit (quatMap (realEmb τ₀) γ.1.val)).det = _
    rw [algEquiv_det_eq_quatNrd']; simp [QuatAlg.nrd, quatNrd, quatMap]
  have hf_val (f : IndefQuatFn D τ₀ w) (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) :
      f (g_γ • z) (D.diagEmb γ.1 * g * (u : D.QuatAdelic)) =
        (((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1)) *
          (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ)) • D.indefWeightRep τ₀ w γ.1 (f z g) := by
    rw [hf.2.1 u.1 u.2]
    have hs := congrArg (((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1) *
        (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ)) • ·) (hf.1 γ.1 γ.2 g z)
    dsimp only [indefSlash] at hs
    have hnz1 : (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt γ.2)
    have hnz2 : UpperHalfPlane.denom g_γ z ≠ 0 := UpperHalfPlane.denom_ne_zero g_γ z
    have hsc : ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1) * (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ)) *
        (((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (1 - w.detPow τ₀)) *
          (UpperHalfPlane.denom g_γ z) ^ (-(w.k τ₀ : ℤ))) = 1 := by
      calc _ = ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1) *
            (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (1 - w.detPow τ₀)) *
            ((UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ) * (UpperHalfPlane.denom g_γ z) ^ (-(w.k τ₀ : ℤ))) := by ring
        _ = 1 := by
            rw [← zpow_add₀ hnz1, ← zpow_add₀ hnz2,
              show (w.detPow τ₀ - 1) + (1 - w.detPow τ₀) = 0 by ring,
              add_neg_cancel, zpow_zero, zpow_zero, mul_one]
    rw [smul_smul, hsc, one_smul] at hs
    exact hs
  have hinner :
      indefWeightInner D τ₀ w
        (f₁ (g_γ • z) (D.diagEmb γ.1 * g * (u : D.QuatAdelic)))
        (f₂ (g_γ • z) (D.diagEmb γ.1 * g * (u : D.QuatAdelic))) =
      (((realEmb τ₀ (D.nrd γ.1.val)) ^ (2 * w.detPow τ₀ - 2) : ℝ) : ℂ) *
        ((Complex.normSq (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀) : ℝ) : ℂ) *
        (indefWeightScale D τ₀ w γ.1 : ℂ) *
        indefWeightInner D τ₀ w (f₁ z g) (f₂ z g) := by
    rw [hf_val f₁ hf₁, hf_val f₂ hf₂]
    have hsesq1 (a : ℂ) (x y : IndefWeightSpace F τ₀ w) :
        indefWeightInner D τ₀ w (a • x) y = conj a * indefWeightInner D τ₀ w x y := by
      simp only [indefWeightInner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsesq2 (a : ℂ) (x y : IndefWeightSpace F τ₀ w) :
        indefWeightInner D τ₀ w x (a • y) = a * indefWeightInner D τ₀ w x y := by
      simp only [indefWeightInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsesq1, hsesq2, indefWeightInner_rep D τ₀ hcurve w hw γ.1]
    have hc1 : conj ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1)) *
        (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1) =
        (((realEmb τ₀ (D.nrd γ.1.val)) ^ (2 * w.detPow τ₀ - 2) : ℝ) : ℂ) := by
      rw [map_zpow₀, Complex.conj_ofReal, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt γ.2)),
        show (w.detPow τ₀ - 1) + (w.detPow τ₀ - 1) = 2 * w.detPow τ₀ - 2 by ring, Complex.ofReal_zpow]
    have hc2 : conj ((UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ)) *
        (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ) =
        ((Complex.normSq (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀) : ℝ) : ℂ) := by
      rw [zpow_natCast, map_pow, mul_comm, ← mul_pow, Complex.mul_conj, Complex.ofReal_pow]
    calc conj ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1) * (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ)) *
          ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1) * (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ) *
            ((indefWeightScale D τ₀ w γ.1 : ℂ) * indefWeightInner D τ₀ w (f₁ z g) (f₂ z g)))
        = (conj ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1)) *
            (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.detPow τ₀ - 1)) *
          (conj ((UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ)) * (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀ : ℤ)) *
          (indefWeightScale D τ₀ w γ.1 : ℂ) * indefWeightInner D τ₀ w (f₁ z g) (f₂ z g) := by
            rw [map_mul]; ring
      _ = _ := by rw [hc1, hc2]
  have him : ((((g_γ • z).im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) =
      ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.k τ₀ : ℕ)) *
        ((Complex.normSq (UpperHalfPlane.denom g_γ z) : ℂ) ^ (w.k τ₀))⁻¹ *
        (((z.im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_pos, hdet_eq]
    push_cast; rw [div_pow, mul_pow, div_eq_mul_inv]; ring
  have hfin : finIdeleNorm (D.adelicNrd (D.diagEmb γ.1 * g * (u : D.QuatAdelic))) =
      (realEmb τ₀ (D.nrd γ.1.val) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.1.val))⁻¹ *
        finIdeleNorm (D.adelicNrd g) := by
    rw [map_mul, map_mul, finIdeleNorm_mul, finIdeleNorm_mul,
      finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt u.2, mul_one]
    have hprod := finIdeleNorm_diagEmb_mul_prod_realEmb D τ₀ hcurve γ
    have hsplit_p : (∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val)) =
        realEmb τ₀ (D.nrd γ.1.val) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.1.val) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)]
      congr 1; exact Finset.prod_subtype (Finset.univ.erase τ₀) (p := fun τ ↦ τ ≠ τ₀)
        (fun _ ↦ by simp) fun τ ↦ realEmb τ (D.nrd γ.1.val)
    rw [hsplit_p] at hprod
    rw [eq_inv_of_mul_eq_one_left hprod]
  have hscale : (indefWeightScale D τ₀ w γ.1 : ℝ) =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.1.val)) ^ (k₀ - 2) := by
    simp only [indefWeightScale]
    have hpos_τ (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : 0 < realEmb τ.1 (D.nrd γ.1.val) :=
      nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) γ.1.ne_zero
    have hprod_zpow : ∀ s : Finset {τ : InfinitePlace F // τ ≠ τ₀},
        (∏ τ ∈ s, |realEmb τ.1 (D.nrd γ.1.val)| ^ ((2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2))) =
        (∏ τ ∈ s, realEmb τ.1 (D.nrd γ.1.val)) ^ (k₀ - 2) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have hpow : (2 : ℤ) * w.detPow a.1 + ((w.k a.1 : ℤ) - 2) = k₀ - 2 := by
          linarith [hconst a.1]
        rw [Finset.prod_insert ha, Finset.prod_insert ha, abs_of_pos (hpos_τ a), hpow, ih,
          mul_zpow]
    exact hprod_zpow Finset.univ
  have hnsq_ne : ((Complex.normSq (UpperHalfPlane.denom g_γ z) ^ (w.k τ₀) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact pow_ne_zero _ (UpperHalfPlane.normSq_denom_pos g_γ z.im_ne_zero).ne'
  have hnrd_other_ne : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.1.val)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun τ _ ↦
      (nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) γ.1.ne_zero).ne'
  have hdet_ne : (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt γ.2)
  have hprod_ne : ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd γ.1.val) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hnrd_other_ne
  dsimp only [peterssonIntegrandIndef]
  change ((finIdeleNorm (D.adelicNrd (D.diagEmb γ.1 * g * (u : D.QuatAdelic))) ^ (k₀ - 2) : ℝ) : ℂ) *
      indefWeightInner D τ₀ w (f₁ (g_γ • z) (D.diagEmb γ.1 * g * (u : D.QuatAdelic)))
        (f₂ (g_γ • z) (D.diagEmb γ.1 * g * (u : D.QuatAdelic))) *
      ((((g_γ • z).im : ℝ) ^ (w.k τ₀ : ℕ)) : ℂ) = _
  have hlhs_f : ((finIdeleNorm (D.adelicNrd (D.diagEmb γ.1 * g * (u : D.QuatAdelic))) ^ (k₀ - 2) : ℝ) : ℂ) =
      ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (k₀ - 2))⁻¹ *
        ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd γ.1.val) : ℂ)) ^ (k₀ - 2))⁻¹ *
        (finIdeleNorm (D.adelicNrd g) : ℂ) ^ (k₀ - 2) := by
    rw [hfin, mul_zpow, inv_zpow, mul_zpow, mul_inv]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_zpow, Complex.ofReal_prod]
  rw [hlhs_f, hinner, him, hscale]
  simp only [Complex.ofReal_zpow, Complex.ofReal_pow, Complex.ofReal_prod]
  have hdet_pow : ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (k₀ - 2))⁻¹ *
      (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (2 * w.detPow τ₀ - 2) *
      (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ w.k τ₀ = 1 := by
    rw [← zpow_neg, ← zpow_natCast _ (w.k τ₀), ← zpow_add₀ hdet_ne, ← zpow_add₀ hdet_ne]
    have hexp : -(k₀ - 2) + (2 * w.detPow τ₀ - 2) + (w.k τ₀ : ℤ) = 0 := by linarith [hconst τ₀]
    rw [hexp, zpow_zero]
  have hprod_pow : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd γ.1.val) : ℂ)) ^ (k₀ - 2) *
      ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd γ.1.val) : ℂ)) ^ (k₀ - 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (zpow_ne_zero _ (by simpa [Complex.ofReal_prod] using hprod_ne))
  calc ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (k₀ - 2))⁻¹ *
          ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd γ.1.val) : ℂ)) ^ (k₀ - 2))⁻¹ *
          (finIdeleNorm (D.adelicNrd g) : ℂ) ^ (k₀ - 2) *
        ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (2 * w.detPow τ₀ - 2) *
          ((Complex.normSq (UpperHalfPlane.denom g_γ z) : ℂ) ^ (w.k τ₀)) *
          (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd γ.1.val) : ℂ)) ^ (k₀ - 2) *
          indefWeightInner D τ₀ w (f₁ z g) (f₂ z g)) *
        ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.k τ₀) *
          ((Complex.normSq (UpperHalfPlane.denom g_γ z) : ℂ) ^ (w.k τ₀))⁻¹ * (z.im : ℂ) ^ (w.k τ₀))
      = (((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (k₀ - 2))⁻¹ *
            (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (2 * w.detPow τ₀ - 2) *
            (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ (w.k τ₀)) *
          ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd γ.1.val) : ℂ)) ^ (k₀ - 2) *
            ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd γ.1.val) : ℂ)) ^ (k₀ - 2))⁻¹) *
          (((Complex.normSq (UpperHalfPlane.denom g_γ z) : ℂ) ^ (w.k τ₀)) *
            ((Complex.normSq (UpperHalfPlane.denom g_γ z) : ℂ) ^ (w.k τ₀))⁻¹) *
          ((finIdeleNorm (D.adelicNrd g) : ℂ) ^ (k₀ - 2) *
            indefWeightInner D τ₀ w (f₁ z g) (f₂ z g) * (z.im : ℂ) ^ (w.k τ₀)) := by ring
    _ = _ := by rw [hdet_pow, hprod_pow, mul_inv_cancel₀ (by rw [← Complex.ofReal_pow]; exact hnsq_ne)]; ring

lemma peterssonIntegrandIndef_self_re (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (k₀ : ℤ) (f : IndefQuatFn D τ₀ w) (z : UpperHalfPlane) (g : D.QuatAdelic) :
    (peterssonIntegrandIndef D τ₀ w k₀ f f z g).re =
      finIdeleNorm (D.adelicNrd g) ^ (k₀ - 2) *
        (∑ idx, indefWeightDiag D τ₀ w idx * Complex.normSq (f z g idx)) * z.im ^ (w.k τ₀) := by
  let _ := ‹NumberField.IsTotallyReal F›
  simp only [peterssonIntegrandIndef, indefWeightInner_self_eq]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end Lib.HilbertGalois
