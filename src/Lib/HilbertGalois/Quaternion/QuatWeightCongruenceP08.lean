module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatPadicDefs
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section EigenformSpan
open DoubleCoset ComplexConjugate Pointwise

omit [IsTotallyReal F] in
lemma quatAdelic_ext'' {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

omit [IsTotallyReal F] in
lemma quatPadicComponent_singleQuatUnit_ne' (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ]
    [New.PadicIso ℓ] {v : New.FinPlace F} (τ : InfinitePlace F)
    (hτ : New.inducedPrime (p := ℓ) τ.embedding ≠ v) (u : (D.atFinPlace v)ˣ) :
    quatPadicComponent D ℓ τ (D.singleQuatUnit v u) = 1 := by
  have hne : New.placeOfEmb (quatPadicEmb ℓ τ) ≠ v := hτ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatPadicComponent, quatPadicSplitAdelic, QuatAlg.singleQuatUnit, New.adeleExtension, hne]

omit [IsTotallyReal F] in
lemma quat_eval_singleQuatUnit_mem (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hK_max : IsMaximalCompactAt D K v φ_v)
    {k : D.QuatAdelic} (hk : k ∈ K) :
    D.singleQuatUnit v (D.evalAt v k) ∈ K := by
  obtain ⟨gk, hgk⟩ := hK_max.2 k hk
  have hge : D.evalAt v k = Units.map φ_v.symm.toMonoidHom
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) gk) :=
    Units.ext <| by simpa using congrArg Units.val (congrArg (Units.map φ_v.symm.toMonoidHom) hgk.symm)
  rw [hge]; exact hK_max.1 gk

omit [IsTotallyReal F] in
lemma singleQuatUnit_comm_of_ne (D : QuatAlg F) {v₁ v₂ : New.FinPlace F} (hne : v₁ ≠ v₂)
    (a : (D.atFinPlace v₁)ˣ) (b : (D.atFinPlace v₂)ˣ) :
    D.singleQuatUnit v₁ a * D.singleQuatUnit v₂ b = D.singleQuatUnit v₂ b * D.singleQuatUnit v₁ a :=
  quatAdelic_ext'' fun w ↦ by
    simp only [map_mul]
    by_cases h1 : w = v₁
    · subst h1; simp [evalAt_singleQuatUnit_eq, evalAt_singleQuatUnit_ne D hne]
    · by_cases h2 : w = v₂
      · subst h2; simp [evalAt_singleQuatUnit_eq, evalAt_singleQuatUnit_ne D hne.symm]
      · simp [evalAt_singleQuatUnit_ne D h1, evalAt_singleQuatUnit_ne D h2]

omit [IsTotallyReal F] in
lemma diagAtPlace_same_central (D : QuatAlg F) (w : New.FinPlace F)
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (a : (New.LocField w)ˣ) (g : D.QuatAdelic) :
    g * D.diagAtPlace w φ_w a a = D.diagAtPlace w φ_w a a * g := by
  refine quatAdelic_ext'' fun v ↦ ?_
  simp only [map_mul, QuatAlg.diagAtPlace]
  by_cases hv : v = w
  · subst hv
    rw [evalAt_singleQuatUnit_eq]
    apply Units.ext
    change (D.evalAt v g : D.atFinPlace v) * φ_w.symm (TauCeti.diagGL ![a, a]).val =
      φ_w.symm (TauCeti.diagGL ![a, a]).val * (D.evalAt v g : D.atFinPlace v)
    have hdiag : (TauCeti.diagGL ![a, a]).val =
        algebraMap (New.LocField v) (Matrix (Fin 2) (Fin 2) (New.LocField v)) a.1 := by
      rw [TauCeti.diagGL_coe]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.algebraMap_eq_diagonal]
    rw [hdiag, AlgEquiv.commutes, Algebra.commutes]
  · simp [evalAt_singleQuatUnit_ne D hv]

omit [IsTotallyReal F] in
lemma diagAtPlace_inv_eq (D : QuatAlg F) (w : New.FinPlace F)
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (a b : (New.LocField w)ˣ) :
    (D.diagAtPlace w φ_w a b)⁻¹ = D.diagAtPlace w φ_w a⁻¹ b⁻¹ := by
  refine quatAdelic_ext'' fun v ↦ ?_
  simp only [map_inv, QuatAlg.diagAtPlace]
  by_cases hv : v = w
  · subst hv
    simp only [evalAt_singleQuatUnit_eq]
    rw [← map_inv]; congr 1
    apply Units.ext; ext i j
    have hmul : (TauCeti.diagGL ![a, b]).val * (TauCeti.diagGL ![a⁻¹, b⁻¹]).val = 1 := by
      rw [TauCeti.diagGL_coe, TauCeti.diagGL_coe]
      ext i' j'; fin_cases i' <;> fin_cases j' <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hinv : (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] :=
      inv_eq_of_mul_eq_one_right (Units.ext hmul)
    rw [hinv]
  · simp [evalAt_singleQuatUnit_ne D hv]

omit [IsTotallyReal F] in
lemma quatRightTranslate_mem_definiteQuatForms_of_central (D : QuatAlg F) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (z : D.QuatAdelic) (hz : ∀ g, g * z = z * g)
    {f : DefiniteQuatFn D w} (hf : f ∈ DefiniteQuatForms D w K) :
    quatRightTranslate z f ∈ DefiniteQuatForms D w K := by
  have := isTopologicalRing_adelicRing D
  refine ⟨hf.1.comp_continuous (continuous_mul_const z), fun γ g ↦ ?_, fun u hu g ↦ ?_⟩
  · simpa [quatRightTranslate, mul_assoc] using hf.2.1 γ (g * z)
  · simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mul_assoc g u z, hz u, ← mul_assoc g z u, hf.2.2 u hu]

omit [IsTotallyReal F] in
lemma isQuatTestFn_localProjTestFn (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K' K₀ : Subgroup D.QuatAdelic) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic)) (hK₀_le : K₀ ≤ K') (m : ℕ)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔
      Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g) :
    IsQuatTestFn D K₀ (localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2) := by
  have := isTopologicalRing_adelicRing D
  refine ⟨fun u hu g ↦ ?_, fun u hu g ↦ ?_, ?_⟩
  · by_cases hg : g ∈ K'
    · have hug : u * g ∈ K' := K'.mul_mem (hK₀_le hu) hg
      simp only [localProjTestFn, hg, hug, ↓reduceIte, map_mul]
      rw [(hbiinv _ ((hK₀_char u (hK₀_le hu)).mp hu) _).1]
    · have hug : u * g ∉ K' := fun h ↦ hg (by simpa using K'.mul_mem (K'.inv_mem (hK₀_le hu)) h)
      simp [localProjTestFn, hg, hug]
  · by_cases hg : g ∈ K'
    · have hgu : g * u ∈ K' := K'.mul_mem hg (hK₀_le hu)
      simp only [localProjTestFn, hg, hgu, ↓reduceIte, map_mul]
      rw [(hbiinv _ ((hK₀_char u (hK₀_le hu)).mp hu) _).2]
    · have hgu : g * u ∉ K' := fun h ↦ hg (by simpa using K'.mul_mem h (K'.inv_mem (hK₀_le hu)))
      simp [localProjTestFn, hg, hgu]
  · have hdisc : DiscreteTopology (D.QuatAdelic ⧸ K₀) := QuotientGroup.discreteTopology hK₀_open
    have hS_fin : ((QuotientGroup.mk : D.QuatAdelic → D.QuatAdelic ⧸ K₀) '' (K' : Set D.QuatAdelic)).Finite :=
      (hK'_cpt.image QuotientGroup.continuous_mk).finite_of_discrete
    refine hS_fin.subset fun q hq ↦ ?_
    have hqK' : (q.out : D.QuatAdelic) ∈ K' := by
      by_contra h; exact hq (by simp [localProjTestFn, h])
    exact ⟨q.out, hqK', QuotientGroup.out_eq' q⟩

omit [IsTotallyReal F] in
lemma quatHeckeOp_comm_localProjConv (D : QuatAlg F) (w_wt : QuatWeight F)
    (v₀ w : New.FinPlace F) (hwv : w ≠ v₀)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (φ_w : D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (K' K₀ : Subgroup D.QuatAdelic) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀) (m : ℕ)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔
      Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D K' v₀ φ_v₀) (hmax_w : IsMaximalCompactAt D K₀ w φ_w)
    (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (x₀ : (D.atFinPlace w)ˣ) {f : DefiniteQuatFn D w_wt} (hf : f ∈ DefiniteQuatForms D w_wt K₀) :
    quatHeckeOp (D.singleQuatUnit w x₀) K₀
        (quatConvOp D w_wt K₀ (localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2) f) =
      quatConvOp D w_wt K₀ (localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2)
        (quatHeckeOp (D.singleQuatUnit w x₀) K₀ f) := by
  classical
  let ψ := localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2
  have hψ : IsQuatTestFn D K₀ ψ :=
    isQuatTestFn_localProjTestFn D v₀ φ_v₀ K' K₀ hK'_cpt hK₀_open hK₀_le m hK₀_char c_idemp f_GL2 hbiinv
  have hψf : quatConvOp D w_wt K₀ ψ f ∈ DefiniteQuatForms D w_wt K₀ :=
    quatConvOp_mem_definiteQuatForms D w_wt K₀ hψ hf
  have hHf : quatHeckeOp (D.singleQuatUnit w x₀) K₀ f ∈ DefiniteQuatForms D w_wt K₀ :=
    quatHeckeOp_mem_definiteQuatForms D w_wt K₀ hK₀_open hK₀_cpt _ hf
  have : Finite (DecompQuotient K₀ K₀ (D.singleQuatUnit w x₀)) :=
    finite_decompQuotient_quat hK₀_open hK₀_cpt _
  let _ : Fintype (DecompQuotient K₀ K₀ (D.singleQuatUnit w x₀)) := Fintype.ofFinite _
  have hrep (q : DecompQuotient K₀ K₀ (D.singleQuatUnit w x₀)) {h : DefiniteQuatFn D w_wt}
      (hh : ∀ u ∈ K₀, ∀ x, h (x * u) = h x) (x : D.QuatAdelic) :
      h (x * ((q.out : D.QuatAdelic) * D.singleQuatUnit w x₀)) =
        h (x * D.singleQuatUnit w (D.evalAt w q.out * x₀)) := by
    let r := D.singleQuatUnit w (D.evalAt w q.out)
    have hcomm : D.singleQuatUnit w x₀ * (r⁻¹ * (q.out : D.QuatAdelic)) =
        (r⁻¹ * (q.out : D.QuatAdelic)) * D.singleQuatUnit w x₀ := quatAdelic_ext'' fun v ↦ by
      simp only [map_mul, map_inv]
      by_cases hv : v = w
      · subst hv; simp [r, evalAt_singleQuatUnit_eq]
      · simp [r, evalAt_singleQuatUnit_ne D hv]
    have heq : (D.singleQuatUnit w (D.evalAt w q.out * x₀))⁻¹ *
        ((q.out : D.QuatAdelic) * D.singleQuatUnit w x₀) = r⁻¹ * (q.out : D.QuatAdelic) := by
      rw [map_mul, _root_.mul_inv_rev, mul_assoc,
        ← mul_assoc (D.singleQuatUnit w (D.evalAt w q.out))⁻¹ _, ← hcomm]; group
    rw [show x * ((q.out : D.QuatAdelic) * D.singleQuatUnit w x₀) =
        (x * D.singleQuatUnit w (D.evalAt w q.out * x₀)) *
          ((D.singleQuatUnit w (D.evalAt w q.out * x₀))⁻¹ *
            ((q.out : D.QuatAdelic) * D.singleQuatUnit w x₀)) by group]
    exact hh _ (heq ▸ K₀.mul_mem (K₀.inv_mem (quat_eval_singleQuatUnit_mem D w φ_w K₀ hmax_w q.out.2))
      q.out.2) _
  ext x idx
  have hconv (h : DefiniteQuatFn D w_wt) (y : D.QuatAdelic) :
      quatConvOp D w_wt K₀ ψ h y = ∑ p ∈ hψ.2.2.toFinset, ψ p.out • h (y * p.out) :=
    tsum_eq_sum fun p hp ↦ by simp [show ψ p.out = 0 by simpa [Set.Finite.mem_toFinset] using hp]
  change (quatHeckeOp (D.singleQuatUnit w x₀) K₀ (quatConvOp D w_wt K₀ ψ f) x) idx =
    (quatConvOp D w_wt K₀ ψ (quatHeckeOp (D.singleQuatUnit w x₀) K₀ f) x) idx
  have hLHS : quatHeckeOp (D.singleQuatUnit w x₀) K₀ (quatConvOp D w_wt K₀ ψ f) x idx =
      ∑ q : DecompQuotient K₀ K₀ (D.singleQuatUnit w x₀), ∑ p ∈ hψ.2.2.toFinset,
        ψ p.out * f (x * D.singleQuatUnit w (D.evalAt w q.out * x₀) * p.out) idx := by
    simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
      quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show (quatConvOp D w_wt K₀ ψ f (x * ((q.out : D.QuatAdelic) * D.singleQuatUnit w x₀))) =
        quatConvOp D w_wt K₀ ψ f (x * D.singleQuatUnit w (D.evalAt w q.out * x₀)) from
      hrep q hψf.2.2 x]
    rw [hconv f _]; simp [Finset.sum_apply]
  have hRHS : quatConvOp D w_wt K₀ ψ (quatHeckeOp (D.singleQuatUnit w x₀) K₀ f) x idx =
      ∑ p ∈ hψ.2.2.toFinset, ∑ q : DecompQuotient K₀ K₀ (D.singleQuatUnit w x₀),
        ψ p.out * f (x * D.singleQuatUnit w (D.evalAt w q.out * x₀) * p.out) idx := by
    rw [hconv]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpK' : (p.out : D.QuatAdelic) ∈ K' := by
      by_contra hnot
      exact (Set.Finite.mem_toFinset _).mp hp (by simp [ψ, localProjTestFn, hnot])
    let r_p := D.singleQuatUnit v₀ (D.evalAt v₀ p.out)
    have hr_p : r_p ∈ K' := quat_eval_singleQuatUnit_mem D v₀ φ_v₀ K' hmax_v₀ hpK'
    let d_p := r_p⁻¹ * (p.out : D.QuatAdelic)
    have hd_p : d_p ∈ K₀ := hK'_away d_p (K'.mul_mem (K'.inv_mem hr_p) hpK')
      (by simp [d_p, r_p, map_mul, map_inv, evalAt_singleQuatUnit_eq])
    have hp_eq : (p.out : D.QuatAdelic) = r_p * d_p := by dsimp [d_p]; group
    have hH_p : quatHeckeOp (D.singleQuatUnit w x₀) K₀ f (x * p.out) =
        quatHeckeOp (D.singleQuatUnit w x₀) K₀ f (x * r_p) := by
      rw [hp_eq, ← mul_assoc]; exact hHf.2.2 d_p hd_p (x * r_p)
    rw [hH_p]
    simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
      quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
    rw [hrep q hf.2.2 (x * r_p), mul_assoc x r_p _, singleQuatUnit_comm_of_ne D hwv.symm,
      ← mul_assoc x _ r_p, hp_eq, ← mul_assoc (x * D.singleQuatUnit w _)]
    exact congrFun (hf.2.2 d_p hd_p _).symm idx
  rw [hLHS, hRHS, Finset.sum_comm]

omit [IsTotallyReal F] in
lemma quatRightTranslate_comm_localProjConv_of_central (D : QuatAlg F) (w_wt : QuatWeight F)
    (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K' K₀ : Subgroup D.QuatAdelic) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic)) (hK₀_le : K₀ ≤ K') (m : ℕ)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔
      Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (z : D.QuatAdelic) (hz : ∀ g, g * z = z * g) (f : DefiniteQuatFn D w_wt) :
    quatRightTranslate z (quatConvOp D w_wt K₀ (localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2) f) =
      quatConvOp D w_wt K₀ (localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2) (quatRightTranslate z f) := by
  classical
  let ψ := localProjTestFn D v₀ φ_v₀ K' c_idemp f_GL2
  have hψ : IsQuatTestFn D K₀ ψ :=
    isQuatTestFn_localProjTestFn D v₀ φ_v₀ K' K₀ hK'_cpt hK₀_open hK₀_le m hK₀_char c_idemp f_GL2 hbiinv
  ext x idx
  have hconv (h : DefiniteQuatFn D w_wt) (y : D.QuatAdelic) :
      quatConvOp D w_wt K₀ ψ h y = ∑ p ∈ hψ.2.2.toFinset, ψ p.out • h (y * p.out) :=
    tsum_eq_sum fun p hp ↦ by simp [show ψ p.out = 0 by simpa [Set.Finite.mem_toFinset] using hp]
  have hL := congrFun (hconv f (x * z)) idx
  have hR := congrFun (hconv (quatRightTranslate z f) x) idx
  simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk] at hR ⊢
  rw [hL, hR]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_assoc x z p.out, ← hz p.out, ← mul_assoc x p.out z]

omit [IsTotallyReal F] in
lemma quatHeckeOp_rightTranslate_comm_of_central (D : QuatAlg F) (w_wt : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g z : D.QuatAdelic) (hz : ∀ a, a * z = z * a)
    (f : DefiniteQuatFn D w_wt) :
    quatHeckeOp g K (quatRightTranslate z f) = quatRightTranslate z (quatHeckeOp g K f) := by
  classical
  have : Finite (DecompQuotient K K g) := finite_decompQuotient_quat hopen hcpt g
  let _ : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  ext x idx
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
    quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [mul_assoc x z _, ← hz ((q.out : D.QuatAdelic) * g), ← mul_assoc x _ z]

omit [IsTotallyReal F] in
lemma quatHeckeOp_central_eq (D : QuatAlg F) (w_wt : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (z : D.QuatAdelic) (hz : ∀ a, a * z = z * a)
    {f : DefiniteQuatFn D w_wt} (hf : f ∈ DefiniteQuatForms D w_wt K) :
    quatHeckeOp z K f = quatRightTranslate z f := by
  classical
  have : Finite (DecompQuotient K K z) := finite_decompQuotient_quat hopen hcpt z
  let _ : Fintype (DecompQuotient K K z) := Fintype.ofFinite _
  have hsub : (ConjAct.toConjAct z • K).subgroupOf K = ⊤ := by
    ext u; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_top, iff_true, Subgroup.mem_smul_pointwise_iff_exists]
    refine ⟨u.1, u.2, ?_⟩
    change z * u.1 * z⁻¹ = u.1
    rw [← hz u.1]; group
  have : Subsingleton (DecompQuotient K K z) := by
    dsimp [DecompQuotient]; rw [hsub]; exact QuotientGroup.subsingleton_quotient_top
  have : Inhabited (DecompQuotient K K z) := ⟨QuotientGroup.mk 1⟩
  have : Unique (DecompQuotient K K z) := Unique.mk' _
  ext x idx
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, quatRightTranslate, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_unique]
  have hd (q : DecompQuotient K K z) :
      f (x * ((q.out : D.QuatAdelic) * z)) idx = f (x * z) idx := by
    rw [hz (q.out : D.QuatAdelic), ← mul_assoc]
    exact congrFun (hf.2.2 _ q.out.2 (x * z)) idx
  exact hd _

end EigenformSpan

end Lib.HilbertGalois.QWC
