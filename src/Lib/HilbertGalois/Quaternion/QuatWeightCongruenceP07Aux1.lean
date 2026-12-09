module

public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP04
public import Lib.Weil.Unramified.HeckeGL
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP02
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section UniformClosure
open scoped Classical Pointwise

lemma qwc7_comp_inv (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (τ : InfinitePlace F) (a b : Fin 2) :
    Continuous fun g : D.QuatAdelic ↦ ((quatPadicComponent D ℓ τ g)⁻¹).val a b := by
  let _ := isTopologicalRing_adelicRing D
  have _ := NumberField.IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace F))
  let _ := (quatHomeo D).isEmbedding.t2Space
  have hemb : Continuous (Units.embedProduct D.AdelicRing) :=
    Units.isClosedEmbedding_embedProduct.continuous
  obtain ⟨hre, himI, himJ, himK⟩ := continuous_iff_quat.mp
    (MulOpposite.continuous_unop.comp (continuous_snd.comp hemb))
  have h1 : ∀ g : D.QuatAdelic, ((quatPadicComponent D ℓ τ g)⁻¹).val a b =
      (quatPadicSplitAdelic D ℓ τ (g⁻¹ : D.QuatAdelic).val) a b := fun g ↦ by rw [← map_inv]; rfl
  simp_rw [h1]; fin_cases a <;> fin_cases b <;> dsimp [quatPadicSplitAdelic] <;> fun_prop

omit [IsTotallyReal F] in
lemma qwc7_cont_sym {X : Type*} [TopologicalSpace X] (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (n : ℕ) (A : X → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))
    (hA : ∀ a b : Fin 2, Continuous fun x ↦ A x a b) (i j : Fin (n + 1)) :
    Continuous fun x ↦ symMatrix n (A x) i j := by
  classical
  have hp (p : MvPolynomial (Fin 2) (PadicAlgCl ℓ)) :
      ∀ d : Fin 2 →₀ ℕ, Continuous fun x ↦ (symLinHom (A x) p).coeff d := by
    induction p using MvPolynomial.induction_on with
    | C r => intro d; dsimp [symLinHom]; simp [MvPolynomial.coeff_C]; split_ifs <;> exact continuous_const
    | add p q hp hq =>
      intro d; simp only [map_add, AddMonoidAlgebra.coeff_add]; exact (hp d).add (hq d)
    | mul_X p k' ih =>
      intro d; simp only [map_mul, symLinHom, MvPolynomial.aeval_X, mul_add, ← mul_assoc,
        AddMonoidAlgebra.coeff_add]
      have hC (a b c : Fin 2) : Continuous fun x ↦
          ((MvPolynomial.aeval (fun j ↦ MvPolynomial.C (A x 0 j) * MvPolynomial.X 0 +
            MvPolynomial.C (A x 1 j) * MvPolynomial.X 1) p * MvPolynomial.C (A x a b)) *
            MvPolynomial.X c).coeff d := by
        simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
        exact continuous_finsetSum _ fun _ _ ↦ (continuous_finsetSum _ fun _ _ ↦
          ((ih _).mul (by split_ifs <;> [exact hA a b; exact continuous_const]))).mul continuous_const
      exact (hC 0 k' 0).add (hC 1 k' 1)
  exact hp (MvPolynomial.monomial (symExp n j) 1) (symExp n i)

omit [IsTotallyReal F] in
lemma qwc7_cont_fGL2 (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic) (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (g₀ : D.QuatAdelic) :
    Continuous fun x : K' ↦ New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x.1⁻¹ * g₀)))) := by
  let _ := isTopologicalRing_adelicRing D
  refine IsLocallyConstant.continuous ?_
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x₀ ↦ ?_
  refine ⟨(fun x : K' ↦ x₀.1⁻¹ * x.1) ⁻¹' (K₀ : Set D.QuatAdelic),
    hK₀_open.preimage ((continuous_const_mul x₀.1⁻¹).comp continuous_subtypeVal),
    by simp [K₀.one_mem], fun x hx ↦ ?_⟩
  have hx_mem : (x₀.1⁻¹ * x.1)⁻¹ ∈ K₀ := K₀.inv_mem hx
  have hx_K' : (x₀.1⁻¹ * x.1)⁻¹ ∈ K' := K'.inv_mem (K'.mul_mem (K'.inv_mem x₀.2) x.2)
  have hgl2 := (hK₀_char _ hx_K').mp hx_mem
  have hmul : x.1⁻¹ * g₀ = (x₀.1⁻¹ * x.1)⁻¹ * (x₀.1⁻¹ * g₀) := by group
  rw [hmul, map_mul, map_mul, (hbiinv _ hgl2 _).1]

lemma qwc7_cont_mat (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (K' : Subgroup D.QuatAdelic) (T : Set (InfinitePlace F))
    (c : D.QuatAdelic) (w : QuatWeight F) (r s : ∀ τ : T, Fin (w.k τ.1 - 2 + 1)) :
    Continuous fun x : K' ↦
      quatPadicWeightMatrixOn ℓ Subtype.val w (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) r s := by
  classical
  let _ := isTopologicalRing_adelicRing D
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun τ _ ↦ Continuous.zpow₀ (by
      change Continuous fun x : K' ↦ (((quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹).val).det
      simp only [Matrix.det_fin_two]
      have h' (a b : Fin 2) : Continuous fun x : K' ↦ ((quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹).val a b :=
        (qwc7_comp_inv ℓ D τ.1 a b).comp ((continuous_const_mul c).comp continuous_subtypeVal)
      exact ((h' 0 0).mul (h' 1 1)).sub ((h' 0 1).mul (h' 1 0))) _
      fun x ↦ Or.inl ((quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹.det.ne_zero)
  · refine continuous_finsetProd _ fun τ _ ↦ qwc7_cont_sym ℓ (w.k τ.1 - 2)
      (fun x : K' ↦ ((quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹).val)
      (fun a b ↦ (qwc7_comp_inv ℓ D τ.1 a b).comp ((continuous_const_mul c).comp continuous_subtypeVal))
      (r τ) (s τ)

def qwc7Gen (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic) (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (T : Set (InfinitePlace F)) (c : D.QuatAdelic)
    (w : QuatWeight F) (k₀ : K') (r s : ∀ τ : T, Fin (w.k τ.1 - 2 + 1)) :
    C(K', PadicAlgCl ℓ) :=
  ⟨fun x ↦ New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x.1⁻¹ * k₀.1)))) *
      quatPadicWeightMatrixOn ℓ Subtype.val w (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) r s,
    (qwc7_cont_fGL2 ℓ D v₀ φ_v₀ m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char k₀.1).mul
      (qwc7_cont_mat ℓ D K' T c w r s)⟩

def qwc7SK (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k m : ℕ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic) (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (T : Set (InfinitePlace F)) (c : D.QuatAdelic) :
    Set C(K', PadicAlgCl ℓ) :=
  { ψ | ∃ (w : QuatWeight F),
    (∀ τ : InfinitePlace F, 2 ≤ w.k τ) ∧
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) ∧
    (∀ τ : InfinitePlace F, τ ∉ T → w.k τ = k ∧ w.detPow τ = 0) ∧
    ∃ (k₀ : K') (r s : ∀ τ : T, Fin (w.k τ.1 - 2 + 1)),
      ψ = qwc7Gen ℓ D v₀ φ_v₀ m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c w k₀ r s }

def qwc7UMult (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (K' : Subgroup D.QuatAdelic) (T : Set (InfinitePlace F))
    (c : D.QuatAdelic) (τ₀ : T) (a b a' b' : Fin 2) : C(K', PadicAlgCl ℓ) :=
  ⟨fun x ↦ let g := (quatPadicComponent D ℓ τ₀.1 (c * x.1))⁻¹
      (g.det.val)⁻¹ * g.val a b * g.val a' b', by
    let _ := isTopologicalRing_adelicRing D
    have h' (p q : Fin 2) : Continuous fun x : K' ↦ ((quatPadicComponent D ℓ τ₀.1 (c * x.1))⁻¹).val p q :=
      (qwc7_comp_inv ℓ D τ₀.1 p q).comp ((continuous_const_mul c).comp continuous_subtypeVal)
    have hdet : Continuous fun x : K' ↦ ((quatPadicComponent D ℓ τ₀.1 (c * x.1))⁻¹).det.val := by
      change Continuous fun x : K' ↦ (((quatPadicComponent D ℓ τ₀.1 (c * x.1))⁻¹).val).det
      simp only [Matrix.det_fin_two]; exact ((h' 0 0).mul (h' 1 1)).sub ((h' 0 1).mul (h' 1 0))
    exact ((hdet.inv₀ fun x ↦ (quatPadicComponent D ℓ τ₀.1 (c * x.1))⁻¹.det.ne_zero).mul (h' a b)).mul (h' a' b')⟩

lemma qwc7_hu_mult (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k m : ℕ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic) (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (T : Set (InfinitePlace F)) (c : D.QuatAdelic)
    (τ₀ : T) (a b a' b' : Fin 2) :
    qwc7UMult ℓ D K' T c τ₀ a b a' b' ∈
      (Submodule.span (PadicAlgCl ℓ)
        (qwc7SK ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c)).leftOrder := by
  classical
  let S_K := qwc7SK ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c
  let 𝒩 : Submodule (PadicAlgCl ℓ) C(K', PadicAlgCl ℓ) := Submodule.span (PadicAlgCl ℓ) S_K
  let gen := qwc7Gen ℓ D v₀ φ_v₀ m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c
  let u_mult := qwc7UMult ℓ D K' T c
  rw [Submodule.mem_leftOrder_iff]
  intro d hd
  induction hd using Submodule.span_induction with
  | zero => rw [mul_zero]; exact 𝒩.zero_mem
  | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact 𝒩.add_mem ih₁ ih₂
  | smul a₁ _ _ ih => rw [mul_smul_comm]; exact 𝒩.smul_mem a₁ ih
  | mem ψ hψ =>
    rcases hψ with ⟨w, hw2, hwk, hwT, k₀, r, s, rfl⟩
    let m_τ : ℕ := w.k τ₀.1 - 2
    have hm_τ_add : m_τ + 2 = w.k τ₀.1 := by have := hw2 τ₀.1; omega
    obtain ⟨cP2, c0, cM2, hcoeff⟩ :=
      symMatrix_mul_adj_coeff (K := PadicAlgCl ℓ) m_τ (r τ₀) (s τ₀) a b a' b'
    let wP : QuatWeight F :=
      { k := fun τ ↦ if τ = τ₀.1 then w.k τ₀.1 + 2 else w.k τ
        detPow := fun τ ↦ if τ = τ₀.1 then w.detPow τ₀.1 - 1 else w.detPow τ }
    have hwP2 : ∀ τ, 2 ≤ wP.k τ := fun τ ↦ by
      dsimp [wP]; split_ifs <;> [have := hw2 τ₀.1; exact hw2 τ]; omega
    have hwPk : ∀ τ, (2 : ℤ) * wP.detPow τ + (wP.k τ : ℤ) = (k : ℤ) := fun τ ↦ by
      dsimp [wP]; split_ifs with h
      · have := hwk τ₀.1; push_cast; omega
      · exact hwk τ
    have hwPT : ∀ τ ∉ T, wP.k τ = k ∧ wP.detPow τ = 0 := fun τ hτ ↦ by
      have hne : τ ≠ τ₀.1 := fun heq ↦ hτ (heq ▸ τ₀.2)
      simpa [wP, hne] using hwT τ hτ
    let updIdx (w' : QuatWeight F) (hw' : ∀ τ ≠ τ₀.1, w'.k τ = w.k τ)
        (u' : Fin (w'.k τ₀.1 - 2 + 1)) (idx : ∀ τ : T, Fin (w.k τ.1 - 2 + 1)) :
        ∀ τ : T, Fin (w'.k τ.1 - 2 + 1) := fun τ ↦
      if h : τ = τ₀ then Fin.cast (by rw [h]) u'
      else Fin.cast (by rw [hw' τ.1 (fun heq ↦ h (Subtype.ext heq))]) (idx τ)
    let termP : C(K', PadicAlgCl ℓ) :=
      ∑ u' : Fin (m_τ + 3), ∑ v' : Fin (m_τ + 3),
        cP2 u' v' • gen wP k₀
          (updIdx wP (fun τ h ↦ by simp [wP, h]) (Fin.cast (by simp [wP, m_τ]; omega) u') r)
          (updIdx wP (fun τ h ↦ by simp [wP, h]) (Fin.cast (by simp [wP, m_τ]; omega) v') s)
    let term0 : C(K', PadicAlgCl ℓ) :=
      ∑ u' : Fin (m_τ + 1), ∑ v' : Fin (m_τ + 1),
        c0 u' v' • gen w k₀
          (Function.update r τ₀ u') (Function.update s τ₀ v')
    let termM : C(K', PadicAlgCl ℓ) :=
      if hm2 : 2 ≤ m_τ then
        let wM : QuatWeight F :=
          { k := fun τ ↦ if τ = τ₀.1 then w.k τ₀.1 - 2 else w.k τ
            detPow := fun τ ↦ if τ = τ₀.1 then w.detPow τ₀.1 + 1 else w.detPow τ }
        ∑ u' : Fin (m_τ - 1), ∑ v' : Fin (m_τ - 1),
          cM2 u' v' • gen wM k₀
            (updIdx wM (fun τ h ↦ by simp [wM, h]) (Fin.cast (by simp [wM, m_τ]; omega) u') r)
            (updIdx wM (fun τ h ↦ by simp [wM, h]) (Fin.cast (by simp [wM, m_τ]; omega) v') s)
      else 0
    have hmemP : termP ∈ 𝒩 := Submodule.sum_mem _ fun u' _ ↦ Submodule.sum_mem _ fun v' _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨wP, hwP2, hwPk, hwPT, k₀, _, _, rfl⟩)
    have hmem0 : term0 ∈ 𝒩 := Submodule.sum_mem _ fun u' _ ↦ Submodule.sum_mem _ fun v' _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw2, hwk, hwT, k₀, _, _, rfl⟩)
    have hmemM : termM ∈ 𝒩 := by
      by_cases hm2 : 2 ≤ m_τ
      · simp only [termM, hm2, ↓reduceDIte]
        let wM : QuatWeight F :=
          { k := fun τ ↦ if τ = τ₀.1 then w.k τ₀.1 - 2 else w.k τ
            detPow := fun τ ↦ if τ = τ₀.1 then w.detPow τ₀.1 + 1 else w.detPow τ }
        have hwM2 : ∀ τ, 2 ≤ wM.k τ := fun τ ↦ by
          dsimp [wM]; split_ifs <;> [have := hw2 τ₀.1; exact hw2 τ]; dsimp [m_τ] at hm2; omega
        have hwMk : ∀ τ, (2 : ℤ) * wM.detPow τ + (wM.k τ : ℤ) = (k : ℤ) := fun τ ↦ by
          dsimp [wM]; split_ifs with h
          · have := hwk τ₀.1; have := hw2 τ₀.1; dsimp [m_τ] at hm2; omega
          · exact hwk τ
        have hwMT : ∀ τ ∉ T, wM.k τ = k ∧ wM.detPow τ = 0 := fun τ hτ ↦ by
          have hne : τ ≠ τ₀.1 := fun heq ↦ hτ (heq ▸ τ₀.2)
          simpa [wM, hne] using hwT τ hτ
        exact Submodule.sum_mem _ fun u' _ ↦ Submodule.sum_mem _ fun v' _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨wM, hwM2, hwMk, hwMT, k₀, _, _, rfl⟩)
      · simp only [termM, hm2, ↓reduceDIte]; exact 𝒩.zero_mem
    have hprod_eq : u_mult τ₀ a b a' b' * gen w k₀ r s = termP + term0 + termM := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.coe_mk, u_mult,
        qwc7UMult, gen, qwc7Gen]
      let g : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ) :=
        fun τ ↦ (quatPadicComponent D ℓ τ (c * x.1))⁻¹
      let f_val : PadicAlgCl ℓ := New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x.1⁻¹ * k₀.1))))
      let restProd : PadicAlgCl ℓ :=
        (∏ τ ∈ Finset.univ.erase τ₀, ((g τ.1).det.val) ^ w.detPow τ.1) *
        ∏ τ ∈ Finset.univ.erase τ₀, symMatrix (w.k τ.1 - 2) (g τ.1).val (r τ) (s τ)
      have hW_split (w' : QuatWeight F) (hw' : ∀ τ ≠ τ₀.1, w'.k τ = w.k τ ∧ w'.detPow τ = w.detPow τ)
          (r' s' : ∀ τ : T, Fin (w'.k τ.1 - 2 + 1))
          (hr' : ∀ τ ≠ τ₀, (r' τ).1 = (r τ).1) (hs' : ∀ τ ≠ τ₀, (s' τ).1 = (s τ).1) :
          quatPadicWeightMatrixOn ℓ Subtype.val w' (fun τ : T ↦ g τ.1) r' s' =
            (((g τ₀.1).det.val) ^ w'.detPow τ₀.1 *
              symMatrix (w'.k τ₀.1 - 2) (g τ₀.1).val (r' τ₀) (s' τ₀)) * restProd := by
        dsimp only [quatPadicWeightMatrixOn, restProd]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ₀)]
        have hdet_eq : (∏ τ ∈ Finset.univ.erase τ₀, ((g τ.1).det.val) ^ w'.detPow τ.1) =
            ∏ τ ∈ Finset.univ.erase τ₀, ((g τ.1).det.val) ^ w.detPow τ.1 :=
          Finset.prod_congr rfl fun τ hτ ↦ by
            rw [(hw' τ.1 (fun heq ↦ Finset.ne_of_mem_erase hτ (Subtype.ext heq))).2]
        have hsym_eq : (∏ τ ∈ Finset.univ.erase τ₀, symMatrix (w'.k τ.1 - 2) (g τ.1).val (r' τ) (s' τ)) =
            ∏ τ ∈ Finset.univ.erase τ₀, symMatrix (w.k τ.1 - 2) (g τ.1).val (r τ) (s τ) :=
          Finset.prod_congr rfl fun τ hτ ↦ by
            have hne : τ ≠ τ₀ := Finset.ne_of_mem_erase hτ
            have hne' : τ.1 ≠ τ₀.1 := fun heq ↦ hne (Subtype.ext heq)
            have hk' := (hw' τ.1 hne').1
            have hcast : ∀ (a' b' : Fin (w'.k τ.1 - 2 + 1)),
                (a'.1 = (r τ).1) → (b'.1 = (s τ).1) →
                symMatrix (w'.k τ.1 - 2) (g τ.1).val a' b' =
                  symMatrix (w.k τ.1 - 2) (g τ.1).val (r τ) (s τ) := by
              rw [hk']; intro a' b' ha' hb'
              congr 1 <;> exact Fin.ext ‹_›
            exact hcast _ _ (hr' τ hne) (hs' τ hne)
        rw [hdet_eq, hsym_eq]; ring
      have hLHS := hW_split w (fun _ _ ↦ ⟨rfl, rfl⟩) r s (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hcoeff_g := hcoeff (g τ₀.1)
      have hP_eval : termP x = f_val * restProd *
          (((g τ₀.1).det.val) ^ (w.detPow τ₀.1 - 1) *
            ∑ u' : Fin (m_τ + 3), ∑ v' : Fin (m_τ + 3), cP2 u' v' * symMatrix (m_τ + 2) (g τ₀.1).val u' v') := by
        simp only [termP, ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply,
          smul_eq_mul, gen, qwc7Gen]
        have hterm (u' v' : Fin (m_τ + 3)) :
            cP2 u' v' * (f_val * quatPadicWeightMatrixOn ℓ Subtype.val wP (fun τ : T ↦ g τ.1)
              (updIdx wP (fun τ h ↦ by simp [wP, h]) (Fin.cast (by simp [wP, m_τ]; omega) u') r)
              (updIdx wP (fun τ h ↦ by simp [wP, h]) (Fin.cast (by simp [wP, m_τ]; omega) v') s)) =
            f_val * restProd * (((g τ₀.1).det.val) ^ (w.detPow τ₀.1 - 1) *
              (cP2 u' v' * symMatrix (m_τ + 2) (g τ₀.1).val u' v')) := by
          rw [hW_split wP (fun τ h ↦ by simp [wP, h]) _ _
            (fun τ h ↦ by simp [updIdx, h]) (fun τ h ↦ by simp [updIdx, h])]
          have hk_eq : wP.k τ₀.1 - 2 = m_τ + 2 := by simp [wP, m_τ]; omega
          have hsym_eq : symMatrix (wP.k τ₀.1 - 2) (g τ₀.1).val
              (updIdx wP (fun τ h ↦ by simp [wP, h]) (Fin.cast (by simp [wP, m_τ]; omega) u') r τ₀)
              (updIdx wP (fun τ h ↦ by simp [wP, h]) (Fin.cast (by simp [wP, m_τ]; omega) v') s τ₀) =
              symMatrix (m_τ + 2) (g τ₀.1).val u' v' := by
            rw [symMatrix_cast hk_eq]; simp [updIdx]
          have hdet_eq : wP.detPow τ₀.1 = w.detPow τ₀.1 - 1 := by simp [wP]
          rw [hsym_eq, hdet_eq]; ring
        trans ∑ u' : Fin (m_τ + 3), ∑ v' : Fin (m_τ + 3),
            f_val * restProd * (((g τ₀.1).det.val) ^ (w.detPow τ₀.1 - 1) *
              (cP2 u' v' * symMatrix (m_τ + 2) (g τ₀.1).val u' v'))
        · exact Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ hterm u' v'
        · simp_rw [← Finset.mul_sum]
      have h0_eval : term0 x = f_val * restProd *
          (((g τ₀.1).det.val) ^ w.detPow τ₀.1 *
            ∑ u' : Fin (m_τ + 1), ∑ v' : Fin (m_τ + 1), c0 u' v' * symMatrix m_τ (g τ₀.1).val u' v') := by
        simp only [term0, ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply,
          smul_eq_mul, gen, qwc7Gen]
        have hterm (u' v' : Fin (m_τ + 1)) :
            c0 u' v' * (f_val * quatPadicWeightMatrixOn ℓ Subtype.val w (fun τ : T ↦ g τ.1)
              (Function.update r τ₀ u') (Function.update s τ₀ v')) =
            f_val * restProd * (((g τ₀.1).det.val) ^ w.detPow τ₀.1 *
              (c0 u' v' * symMatrix m_τ (g τ₀.1).val u' v')) := by
          rw [hW_split w (fun _ _ ↦ ⟨rfl, rfl⟩) _ _
            (fun τ h ↦ by simp [Function.update_of_ne h]) (fun τ h ↦ by simp [Function.update_of_ne h])]
          simp only [Function.update_self]; ring
        trans ∑ u' : Fin (m_τ + 1), ∑ v' : Fin (m_τ + 1),
            f_val * restProd * (((g τ₀.1).det.val) ^ w.detPow τ₀.1 *
              (c0 u' v' * symMatrix m_τ (g τ₀.1).val u' v'))
        · exact Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ hterm u' v'
        · simp_rw [← Finset.mul_sum]
      have hM_eval : termM x = f_val * restProd *
          (((g τ₀.1).det.val) ^ w.detPow τ₀.1 *
            if hm2 : 2 ≤ m_τ then (g τ₀.1).det.val *
              ∑ u' : Fin (m_τ - 1), ∑ v' : Fin (m_τ - 1),
                cM2 u' v' * symMatrix (m_τ - 2) (g τ₀.1).val ⟨u'.1, by omega⟩ ⟨v'.1, by omega⟩
            else 0) := by
        by_cases hm2 : 2 ≤ m_τ
        · simp only [termM, hm2, ↓reduceDIte, ContinuousMap.coe_sum, ContinuousMap.smul_apply,
            Finset.sum_apply, smul_eq_mul, gen, qwc7Gen]
          let wM : QuatWeight F :=
            { k := fun τ ↦ if τ = τ₀.1 then w.k τ₀.1 - 2 else w.k τ
              detPow := fun τ ↦ if τ = τ₀.1 then w.detPow τ₀.1 + 1 else w.detPow τ }
          have hterm (u' v' : Fin (m_τ - 1)) :
              cM2 u' v' * (f_val * quatPadicWeightMatrixOn ℓ Subtype.val wM (fun τ : T ↦ g τ.1)
                (updIdx wM (fun τ h ↦ by simp [wM, h]) (Fin.cast (by simp [wM, m_τ]; omega) u') r)
                (updIdx wM (fun τ h ↦ by simp [wM, h]) (Fin.cast (by simp [wM, m_τ]; omega) v') s)) =
              f_val * restProd * (((g τ₀.1).det.val) ^ w.detPow τ₀.1 * ((g τ₀.1).det.val *
                (cM2 u' v' * symMatrix (m_τ - 2) (g τ₀.1).val ⟨u'.1, by omega⟩ ⟨v'.1, by omega⟩))) := by
            rw [hW_split wM (fun τ h ↦ by simp [wM, h]) _ _
              (fun τ h ↦ by simp [updIdx, h]) (fun τ h ↦ by simp [updIdx, h])]
            have hk_eq : wM.k τ₀.1 - 2 = m_τ - 2 := by simp [wM, m_τ]
            have hsym_eq : symMatrix (wM.k τ₀.1 - 2) (g τ₀.1).val
                (updIdx wM (fun τ h ↦ by simp [wM, h]) (Fin.cast (by simp [wM, m_τ]; omega) u') r τ₀)
                (updIdx wM (fun τ h ↦ by simp [wM, h]) (Fin.cast (by simp [wM, m_τ]; omega) v') s τ₀) =
                symMatrix (m_τ - 2) (g τ₀.1).val ⟨u'.1, by omega⟩ ⟨v'.1, by omega⟩ := by
              rw [symMatrix_cast hk_eq]
              congr 1 <;> exact Fin.ext (by simp [updIdx])
            have hdet_eq : ((g τ₀.1).det.val) ^ wM.detPow τ₀.1 =
                ((g τ₀.1).det.val) ^ w.detPow τ₀.1 * (g τ₀.1).det.val := by
              simp only [wM, ↓reduceIte]
              exact zpow_add_one₀ (g τ₀.1).det.ne_zero _
            rw [hsym_eq, hdet_eq]; ring
          trans ∑ u' : Fin (m_τ - 1), ∑ v' : Fin (m_τ - 1),
              f_val * restProd * (((g τ₀.1).det.val) ^ w.detPow τ₀.1 * ((g τ₀.1).det.val *
                (cM2 u' v' * symMatrix (m_τ - 2) (g τ₀.1).val ⟨u'.1, by omega⟩ ⟨v'.1, by omega⟩)))
          · exact Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ hterm u' v'
          · simp_rw [← Finset.mul_sum]
        · simp only [termM, hm2, ↓reduceDIte, ContinuousMap.zero_apply, mul_zero]
      rw [hLHS, hP_eval, h0_eval, hM_eval]
      have hdet_sub : ((g τ₀.1).det.val) ^ (w.detPow τ₀.1 - 1) =
          ((g τ₀.1).det.val) ^ w.detPow τ₀.1 * ((g τ₀.1).det.val)⁻¹ :=
        zpow_sub_one₀ (g τ₀.1).det.ne_zero _
      rw [hdet_sub]
      calc ((g τ₀.1).det.val⁻¹ * (g τ₀.1).val a b * (g τ₀.1).val a' b') *
            (f_val * (((g τ₀.1).det.val) ^ w.detPow τ₀.1 * symMatrix m_τ (g τ₀.1).val (r τ₀) (s τ₀) * restProd))
          = f_val * restProd * (((g τ₀.1).det.val) ^ w.detPow τ₀.1 *
              (symMatrix m_τ (g τ₀.1).val (r τ₀) (s τ₀) *
                ((g τ₀.1).det.val⁻¹ * (g τ₀.1).val a b * (g τ₀.1).val a' b'))) := by ring
        _ = f_val * restProd * (((g τ₀.1).det.val) ^ w.detPow τ₀.1 *
              (((g τ₀.1).det.val)⁻¹ * (∑ u', ∑ v', cP2 u' v' * symMatrix (m_τ + 2) (g τ₀.1).val u' v') +
                (∑ u', ∑ v', c0 u' v' * symMatrix m_τ (g τ₀.1).val u' v') +
                if hm2 : 2 ≤ m_τ then
                  (g τ₀.1).det.val * (∑ u', ∑ v', cM2 u' v' * symMatrix (m_τ - 2) (g τ₀.1).val ⟨u'.1, by omega⟩ ⟨v'.1, by omega⟩)
                else 0)) := by rw [hcoeff_g]
        _ = _ := by ring
    rw [hprod_eq]
    exact 𝒩.add_mem (𝒩.add_mem hmemP hmem0) hmemM

end UniformClosure

end Lib.HilbertGalois.QWC
