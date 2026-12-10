module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP07Aux1
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP05
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section UniformClosure
open scoped Classical Pointwise

lemma qwc7_h_fiber (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (hk3 : 3 ≤ k) (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hf1_ne : f_GL2 1 ≠ 0)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (hcent_gl2 : ∀ (u : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)),
      f_GL2 (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) * g) =
        ((ω u)⁻¹ : ℂ) * f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D K' v₀ φ_v₀)
    (T : Set (InfinitePlace F)) (hT_v₀ : ∃ τ ∈ T, New.inducedPrime (p := ℓ) τ.embedding = v₀)
    (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀)
    (h_cent_f : ∀ (u : (New.LocInt v₀)ˣ) (g : D.QuatAdelic),
      f (g * D.singleQuatUnit v₀ (Units.map φ_v₀.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)))) =
      (ω u : ℂ) • f g)
    (c : D.QuatAdelic) (y : QuatWeightIdx F (QuatWeight.parallel k))
    (Φ_c : C(K', PadicAlgCl ℓ))
    (hΦ_def : ∀ x : K', Φ_c x =
      (quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
        (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x.1))⁻¹) *ᵥ
          fun j ↦ New.ιℓ (f (c * x.1) j)) y) :
    ∀ a₀ : K',
      ∃ d ∈ Submodule.span (PadicAlgCl ℓ)
          (qwc7SK ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c),
        ∀ x : K',
          (∀ u ∈ (Submodule.span (PadicAlgCl ℓ)
              (qwc7SK ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c)).leftOrder,
            u x = u a₀) →
          Φ_c x = d x := by
  let _ := isTopologicalRing_adelicRing D
  let gen := qwc7Gen ℓ D v₀ φ_v₀ m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c
  let u_mult := qwc7UMult ℓ D K' T c
  have hu_mult (τ₀ : T) (a b a' b' : Fin 2) :=
    qwc7_hu_mult ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c τ₀ a b a' b'
  intro a₀
  let e₀ := quatWeightIdxEquiv T (QuatWeight.parallel k)
  have hf1_ℓ : New.ιℓ (f_GL2 1) ≠ 0 := fun h ↦ hf1_ne (New.ιℓ.injective (by simpa using h))
  let d : C(K', PadicAlgCl ℓ) :=
    ∑ s₁ : ∀ τ : T, Fin ((QuatWeight.parallel k).k τ.1 - 2 + 1),
      ((New.ιℓ (f_GL2 1))⁻¹ * New.ιℓ (f (c * a₀.1) (e₀.symm (s₁, (e₀ y).2)))) •
        gen (QuatWeight.parallel k) a₀ (e₀ y).1 s₁
  refine ⟨d, Submodule.sum_mem _ fun s₁ _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨QuatWeight.parallel k, fun _ ↦ by simp [QuatWeight.parallel]; omega,
        fun _ ↦ by simp [QuatWeight.parallel], fun _ _ ↦ by simp [QuatWeight.parallel],
        a₀, (e₀ y).1, s₁, rfl⟩),
    fun x hx_mult ↦ ?_⟩
  have hcomp_sc (τ : T) : ∃ μ : (PadicAlgCl ℓ)ˣ,
      (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) μ * (quatPadicComponent D ℓ τ.1 (c * a₀.1))⁻¹ := by
    refine gl2_eq_scalar_mul_of_adj_eq fun a b a' b' ↦ ?_
    simpa [u_mult, qwc7UMult] using hx_mult (u_mult τ a b a' b') (hu_mult τ a b a' b')
  choose μ hμ using hcomp_sc
  obtain ⟨τ₀, hτ₀, hv₀_eq⟩ := hT_v₀
  have hcomp_v₀ : quatPadicComponent D ℓ τ₀ (x.1⁻¹ * a₀.1) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (μ ⟨τ₀, hτ₀⟩) := by
    have hmul : x.1⁻¹ * a₀.1 = (c * x.1)⁻¹ * (c * a₀.1) := by group
    rw [hmul, map_mul, map_inv, hμ ⟨τ₀, hτ₀⟩, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨r₀, hr₀⟩ :=
    evalAt_eq_scalar_of_quatPadicComponent_eq_scalar D ℓ τ₀ hv₀_eq hcomp_v₀
  obtain ⟨gk, hgk⟩ := hmax_v₀.2 (x.1⁻¹ * a₀.1) (K'.mul_mem (K'.inv_mem x.2) a₀.2)
  have hgk_diag : (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) gk :
        Matrix (Fin 2) (Fin 2) (New.LocField v₀)) = Matrix.diagonal fun _ ↦ r₀.1 := by
    have hφ : (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x.1⁻¹ * a₀.1)) :
          Matrix (Fin 2) (Fin 2) (New.LocField v₀)) = Matrix.diagonal fun _ ↦ r₀.1 := by
      change φ_v₀ (D.evalAt v₀ (x.1⁻¹ * a₀.1)) = _
      rw [hr₀, AlgEquiv.commutes]
      ext i j
      simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    exact (congrArg Units.val hgk).trans hφ
  have hr₀_00 : (gk.val 0 0 : New.LocField v₀) = r₀.1 := by
    have h := congrFun (congrFun hgk_diag 0) 0
    simpa using h
  have hr₀_01 : (gk.val 0 1 : New.LocField v₀) = 0 := by
    have h := congrFun (congrFun hgk_diag 0) 1
    simpa using h
  have hmul_00 : (gk.val 0 0 : New.LocField v₀) * (gk.inv 0 0 : New.LocField v₀) = 1 := by
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) (New.LocField v₀) ↦ m 0 0)
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) gk).val_inv
    change (gk.val.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) *
        gk.inv.map (algebraMap (New.LocInt v₀) (New.LocField v₀))) 0 0 = 1 at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h
    have h01' : algebraMap (New.LocInt v₀) (New.LocField v₀) (gk.val 0 1) = 0 := hr₀_01
    simpa [h01'] using h
  have hinj := IsFractionRing.injective (New.LocInt v₀) (New.LocField v₀)
  have h_uv_mul : gk.val 0 0 * gk.inv 0 0 = 1 := hinj (by simpa using hmul_00)
  have h_uv_mul' : gk.inv 0 0 * gk.val 0 0 = 1 := mul_comm (gk.val 0 0) (gk.inv 0 0) ▸ h_uv_mul
  let u_v : (New.LocInt v₀)ˣ := ⟨gk.val 0 0, gk.inv 0 0, h_uv_mul, h_uv_mul'⟩
  have hu_eq : (u_v : New.LocField v₀) = r₀.1 := hr₀_00
  let u_gl2 : GL (Fin 2) (New.LocInt v₀) := Matrix.GeneralLinearGroup.scalar (Fin 2) u_v
  let x_u_unit : (D.atFinPlace v₀)ˣ := Units.map φ_v₀.symm.toMonoidHom
    (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) u_gl2)
  let z_v₀ : D.QuatAdelic := D.singleQuatUnit v₀ x_u_unit
  have hz_v₀_K' : z_v₀ ∈ K' := hmax_v₀.1 u_gl2
  let d_away : D.QuatAdelic := z_v₀⁻¹ * (x.1⁻¹ * a₀.1)
  have hd_away_K₀ : d_away ∈ K₀ := by
    refine hK'_away d_away (K'.mul_mem (K'.inv_mem hz_v₀_K') (K'.mul_mem (K'.inv_mem x.2) a₀.2)) ?_
    have hz_ev : D.evalAt v₀ z_v₀ = D.evalAt v₀ (x.1⁻¹ * a₀.1) := by
      rw [evalAt_singleQuatUnit_eq]
      apply Units.ext; rw [hr₀]
      have hx_sc : (x_u_unit : D.atFinPlace v₀) =
          φ_v₀.symm (algebraMap (New.LocField v₀) (Matrix (Fin 2) (Fin 2) (New.LocField v₀)) r₀.1) := by
        dsimp [x_u_unit, u_gl2]; congr 1; ext i j
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
        split_ifs <;> simp [hu_eq]
      rw [hx_sc, AlgEquiv.commutes]
    rw [map_mul, map_inv, hz_ev, inv_mul_cancel]
  have h_rel : c * a₀.1 = (c * x.1 * z_v₀) * d_away := by dsimp [d_away]; group
  have hf_eq (j : QuatWeightIdx F (QuatWeight.parallel k)) :
      f (c * x.1) j = ((ω u_v)⁻¹ : ℂ) * f (c * a₀.1) j := by
    have h1 : f (c * a₀.1) = f (c * x.1 * z_v₀) := by
      rw [h_rel]; exact hf.2.2 d_away hd_away_K₀ _
    have h2 : f (c * x.1 * z_v₀) = (ω u_v : ℂ) • f (c * x.1) := by
      have hx_sc : x_u_unit = Units.map φ_v₀.symm.toMonoidHom
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u_v)) := by
        dsimp [x_u_unit, u_gl2]; congr 1; apply Units.ext; ext i j
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply]
        split_ifs <;> rfl
      simpa [z_v₀, hx_sc] using h_cent_f u_v (c * x.1)
    have h3 : f (c * a₀.1) j = (ω u_v : ℂ) * f (c * x.1) j := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun (h1.trans h2) j
    rw [h3, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  have hfGL2_eq : f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x.1⁻¹ * a₀.1))) =
      ((ω u_v)⁻¹ : ℂ) * f_GL2 1 := by
    have hev : Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x.1⁻¹ * a₀.1)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u_v) * 1 := by
      apply Units.ext
      change φ_v₀ (D.evalAt v₀ (x.1⁻¹ * a₀.1)) = _
      rw [hr₀, AlgEquiv.commutes]
      ext i j
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, hu_eq]
    rw [hev, hcent_gl2 u_v 1]
  have hΦ_x : Φ_c x = ∑ s₁ : ∀ τ : T, Fin ((QuatWeight.parallel k).k τ.1 - 2 + 1),
      quatPadicWeightMatrixOn ℓ Subtype.val (QuatWeight.parallel k)
        (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) (e₀ y).1 s₁ *
        New.ιℓ (f (c * x.1) (e₀.symm (s₁, (e₀ y).2))) := by
    rw [hΦ_def x]
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_equiv e₀ _ (fun s ↦
        (quatPadicWeightMatrixOn ℓ Subtype.val (QuatWeight.parallel k)
            (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) (e₀ y).1 s.1 *
          (if (e₀ y).2 = s.2 then 1 else 0)) * New.ιℓ (f (c * x.1) (e₀.symm s))) fun idx' ↦ by
      refine congrArg₂ (· * ·) ?_ (by simp)
      rw [quatPadicWeightMatrix_eq_kronecker ℓ T (QuatWeight.parallel k)]
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e₀]
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1; ext τ; simp
      · have h1 : (fun τ : { τ : InfinitePlace F // τ ∉ T } ↦
            T.mulIndicator (fun τ ↦ (quatPadicComponent D ℓ τ (c * x.1))⁻¹) τ.1) = fun _ ↦ 1 := by
          ext τ; simp [Set.mulIndicator_of_notMem τ.2]
        rw [h1]
        dsimp only [quatPadicWeightMatrixOn]
        simp only [Units.val_one, map_one, _root_.one_zpow, Finset.prod_const_one, one_mul,
          symMatrix_one, Matrix.one_apply]
        split_ifs with heq
        · exact Finset.prod_eq_one fun τ _ ↦ by simp [congrFun heq τ]
        · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp heq
          exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single (e₀ y).2 (fun s₂ _ hs₂ ↦
        Finset.sum_eq_zero fun s₁ _ ↦ by simp [Ne.symm hs₂])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hΦ_x]
  simp only [d, ContinuousMap.coe_sum, ContinuousMap.smul_apply, Finset.sum_apply, smul_eq_mul,
    gen, qwc7Gen, ContinuousMap.coe_mk]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [hf_eq _, hfGL2_eq, map_mul, map_mul]
  have hmul_cancel : New.ιℓ ((ω u_v)⁻¹ : ℂ) * New.ιℓ (f_GL2 1) *
      ((New.ιℓ (f_GL2 1))⁻¹ * New.ιℓ (f (c * a₀.1) (e₀.symm (s₁, (e₀ y).2)))) =
      New.ιℓ ((ω u_v)⁻¹ : ℂ) * New.ιℓ (f (c * a₀.1) (e₀.symm (s₁, (e₀ y).2))) := by
    rw [mul_assoc, ← mul_assoc (New.ιℓ (f_GL2 1)), mul_inv_cancel₀ hf1_ℓ, one_mul]
  calc quatPadicWeightMatrixOn ℓ Subtype.val (QuatWeight.parallel k)
          (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) (e₀ y).1 s₁ *
          (New.ιℓ ((ω u_v)⁻¹ : ℂ) * New.ιℓ (f (c * a₀.1) (e₀.symm (s₁, (e₀ y).2))))
      = (New.ιℓ ((ω u_v)⁻¹ : ℂ) * New.ιℓ (f (c * a₀.1) (e₀.symm (s₁, (e₀ y).2)))) *
          quatPadicWeightMatrixOn ℓ Subtype.val (QuatWeight.parallel k)
            (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) (e₀ y).1 s₁ := by ring
    _ = ((New.ιℓ ((ω u_v)⁻¹ : ℂ) * New.ιℓ (f_GL2 1)) *
          ((New.ιℓ (f_GL2 1))⁻¹ * New.ιℓ (f (c * a₀.1) (e₀.symm (s₁, (e₀ y).2))))) *
          quatPadicWeightMatrixOn ℓ Subtype.val (QuatWeight.parallel k)
            (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) (e₀ y).1 s₁ := by rw [hmul_cancel]
    _ = _ := by ring

end UniformClosure

end Lib.HilbertGalois.QWC
