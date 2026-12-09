module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatPadicDefs
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP06
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP07Aux2
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.Topology.ContinuousMap.UltrametricStoneWeierstrass

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section UniformClosure
open scoped Pointwise

/-- Definite quaternionic ultrametric Stone–Weierstrass approximation: any form `f` at level `K₀`
invariant under elements of `K'` trivial at all `τ ∈ T` and transforming by `ω` on `Z_{v₀}(𝓞)`
has its `ℓ`-adic model in the uniform closure of `S_span`. -/
theorem quatPadicModel_mem_uniformClosure
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (v₀ : New.FinPlace F) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hc_ne : c_idemp ≠ 0) (hf1_ne : f_GL2 1 ≠ 0)
    (hsupp : ∀ g, f_GL2 g ≠ 0 → g ∈ New.localIntGL (Fin 2) v₀)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (hconj : ∀ g₀ ∈ New.localIntGL (Fin 2) v₀, ∀ g, f_GL2 (g₀⁻¹ * g * g₀) = f_GL2 g)
    (hcent_gl2 : ∀ (u : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)),
      f_GL2 (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) * g) =
        ((ω u)⁻¹ : ℂ) * f_GL2 g)
    (hidemp : ∀ g : GL (Fin 2) (New.LocField v₀),
      c_idemp * (∑' r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
        f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * g)) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D.QuatAdelic, D.cosetStab K₀ g ≤ D.centerUnits)
    (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D K' v₀ φ_v₀)
    (hcent : ∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
      ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (T : Set (InfinitePlace F)) (hT_v₀ : ∃ τ ∈ T, New.inducedPrime (p := ℓ) τ.embedding = v₀)
    (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₀)
    (h_fix : ∀ d ∈ K', (∀ τ ∈ T, quatPadicComponent D ℓ τ d = 1) →
      ∀ g : D.QuatAdelic, f (g * d) = f g)
    (h_cent_f : ∀ (u : (New.LocInt v₀)ˣ) (g : D.QuatAdelic),
      f (g * D.singleQuatUnit v₀ (Units.map φ_v₀.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)))) =
      (ω u : ℂ) • f g)
    (S_span : Set (D.QuatAdelic × QuatWeightIdx F (QuatWeight.parallel k) → PadicAlgCl ℓ))
    (hS : ∀ (w : QuatWeight F),
      (∀ τ : InfinitePlace F, 2 ≤ w.k τ) →
      (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
      (∀ τ : InfinitePlace F, τ ∉ T → w.k τ = k ∧ w.detPow τ = 0) →
      ∀ (φ : DefiniteQuatFn D w), IsSupercuspidalForm D w K' K₀ v₀ φ_v₀ c_idemp f_GL2 φ →
      ∀ (M : Matrix (QuatWeightIdx F (QuatWeight.parallel k)) (QuatWeightIdx F w) (PadicAlgCl ℓ)),
        (∀ z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ), (∀ τ ∈ T, z τ = 1) →
          quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z * M *
            quatPadicWeightMatrix ℓ w (fun τ ↦ (z τ)⁻¹) = M) →
        quatPadicModel D ℓ (QuatWeight.parallel k) w M φ ∈ Submodule.span (PadicAlgCl ℓ) S_span) :
    quatPadicModel D ℓ (QuatWeight.parallel k) (QuatWeight.parallel k) 1 f ∈
      New.uniformClosure S_span := by
  classical
  have _ := hv₀; have _ := hc_ne; have _ := hsupp; have _ := hconj
  have _ := hK₀_cpt; have _ := hneat; have _ := h_fix
  have : Finite (QuatDoubleCoset D K') := D.finite_quatDoubleCoset_of_definite hdef K' hK'_open
  have : Fintype (QuatDoubleCoset D K') := Fintype.ofFinite _
  let _ := isTopologicalRing_adelicRing D
  let _ : CompactSpace K' := isCompact_iff_compactSpace.mp hK'_cpt
  let hcomp_inv := qwc7_comp_inv ℓ D
  let hcont_sym (n : ℕ) := qwc7_cont_sym (X := K') ℓ n
  rw [quatPadicModel_eq_sum_transporterLinearMap D hdef ℓ k K' K₀ hK'_open hK'_cpt hK₀_le T f hf]
  refine Submodule.sum_mem _ fun c₀ _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ ↦ ?_)
  generalize c₀.out = c
  have hR_cont : Continuous fun x : K' ↦ fun i : QuatWeightIdx F (QuatWeight.parallel k) ↦
      offPlaceTwist D ℓ k T c x.1 i y := by
    refine continuous_pi fun i ↦ Continuous.mul ?_ ?_
    · refine continuous_finsetProd _ fun τ _ ↦ ?_
      by_cases hτ : τ ∈ T
      · simp [Set.mulIndicator_of_notMem (Set.notMem_compl_iff.mpr hτ)]; exact continuous_const
      · simp only [Set.mulIndicator_of_mem (Set.mem_compl hτ)]
        refine Continuous.zpow₀ (by
          change Continuous fun x : K' ↦ (((quatPadicComponent D ℓ τ (c * x.1))⁻¹).val).det
          simp only [Matrix.det_fin_two]
          have h' (a b : Fin 2) : Continuous fun x : K' ↦ ((quatPadicComponent D ℓ τ (c * x.1))⁻¹).val a b :=
            (hcomp_inv τ a b).comp ((continuous_const_mul c).comp continuous_subtypeVal)
          exact ((h' 0 0).mul (h' 1 1)).sub ((h' 0 1).mul (h' 1 0))) _
          fun x ↦ Or.inl ((quatPadicComponent D ℓ τ (c * x.1))⁻¹.det.ne_zero)
    · refine continuous_finsetProd _ fun τ _ ↦ ?_
      by_cases hτ : τ ∈ T
      · simp [Set.mulIndicator_of_notMem (Set.notMem_compl_iff.mpr hτ), symMatrix_one]; exact continuous_const
      · simp only [Set.mulIndicator_of_mem (Set.mem_compl hτ)]
        exact hcont_sym ((QuatWeight.parallel k).k τ - 2)
          (fun x : K' ↦ ((quatPadicComponent D ℓ τ (c * x.1))⁻¹).val)
          (fun a b ↦ (hcomp_inv τ a b).comp ((continuous_const_mul c).comp continuous_subtypeVal))
          (i τ) (y τ)
  obtain ⟨B, hB, hR_le⟩ := (isCompact_range hR_cont).isBounded.exists_pos_norm_le
  let Φ (x : K') : PadicAlgCl ℓ :=
    (quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
      (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x.1))⁻¹) *ᵥ
        fun j ↦ New.ιℓ (f (c * x.1) j)) y
  have hΦ_cont : Continuous Φ := by
    have hf_cont (j : QuatWeightIdx F (QuatWeight.parallel k)) :
        Continuous fun x : K' ↦ New.ιℓ (f (c * x.1) j) :=
      ((hf.1.comp fun v ↦ New.ιℓ (v j)).comp_continuous
        ((continuous_const_mul c).comp continuous_subtypeVal)).continuous
    have hmat_T (i j : QuatWeightIdx F (QuatWeight.parallel k)) :
        Continuous fun x : K' ↦ quatPadicWeightMatrix ℓ (QuatWeight.parallel k)
          (T.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x.1))⁻¹) i j := by
      refine Continuous.mul ?_ ?_
      · refine continuous_finsetProd _ fun τ _ ↦ ?_
        by_cases hτ : τ ∈ T
        · simp only [Set.mulIndicator_of_mem hτ]
          refine Continuous.zpow₀ (by
            change Continuous fun x : K' ↦ (((quatPadicComponent D ℓ τ (c * x.1))⁻¹).val).det
            simp only [Matrix.det_fin_two]
            have h' (a b : Fin 2) : Continuous fun x : K' ↦ ((quatPadicComponent D ℓ τ (c * x.1))⁻¹).val a b :=
              (hcomp_inv τ a b).comp ((continuous_const_mul c).comp continuous_subtypeVal)
            exact ((h' 0 0).mul (h' 1 1)).sub ((h' 0 1).mul (h' 1 0))) _
            fun x ↦ Or.inl ((quatPadicComponent D ℓ τ (c * x.1))⁻¹.det.ne_zero)
        · simp [Set.mulIndicator_of_notMem hτ]; exact continuous_const
      · refine continuous_finsetProd _ fun τ _ ↦ ?_
        by_cases hτ : τ ∈ T
        · simp only [Set.mulIndicator_of_mem hτ]
          exact hcont_sym ((QuatWeight.parallel k).k τ - 2)
            (fun x : K' ↦ ((quatPadicComponent D ℓ τ (c * x.1))⁻¹).val)
            (fun a b ↦ (hcomp_inv τ a b).comp ((continuous_const_mul c).comp continuous_subtypeVal))
            (i τ) (j τ)
        · simp [Set.mulIndicator_of_notMem hτ, symMatrix_one]; exact continuous_const
    simp only [Φ, Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ (hmat_T y j).mul (hf_cont j)
  let Φ_c : C(K', PadicAlgCl ℓ) := ⟨Φ, hΦ_cont⟩
  let gen := qwc7Gen ℓ D v₀ φ_v₀ m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c
  let S_K := qwc7SK ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_open hK₀_char T c
  let 𝒩 : Submodule (PadicAlgCl ℓ) C(K', PadicAlgCl ℓ) := Submodule.span (PadicAlgCl ℓ) S_K
  have h_fiber : ∀ a₀ : K', ∃ d ∈ 𝒩, ∀ x : K', (∀ u ∈ 𝒩.leftOrder, u x = u a₀) → Φ_c x = d x :=
    qwc7_h_fiber ℓ D v₀ φ_v₀ k hk3 ω m f_GL2 hf1_ne hbiinv hcent_gl2 K' K₀ hK₀_open hK'_away
      hK₀_char hmax_v₀ T hT_v₀ f hf h_cent_f c y Φ_c fun _ ↦ rfl
  have hΦ_closure : Φ ∈ New.uniformClosure ((fun f : C(K', PadicAlgCl ℓ) ↦ (f : K' → PadicAlgCl ℓ)) '' S_K) := by
    refine New.mem_uniformClosure.mpr fun ε hε ↦ ?_
    obtain ⟨g, hg, hle⟩ := ContinuousMap.exists_mem_norm_sub_le_of_eq_on_multiplier_fibers 𝒩 Φ_c h_fiber hε
    have hg_span : (g : K' → PadicAlgCl ℓ) ∈
        Submodule.span (PadicAlgCl ℓ) ((fun f : C(K', PadicAlgCl ℓ) ↦ (f : K' → PadicAlgCl ℓ)) '' S_K) := by
      clear hle
      induction hg using Submodule.span_induction with
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
      | smul a₁ _ _ ih => exact Submodule.smul_mem _ a₁ ih
      | mem ψ hψ => exact Submodule.subset_span ⟨ψ, hψ, rfl⟩
    refine ⟨g, hg_span, fun x ↦ (ContinuousMap.norm_coe_le_norm (Φ_c - g) x).trans hle⟩
  refine map_mem_uniformClosure_of_bound (transporterLinearMap D hdef ℓ k K' hK'_open hK'_cpt T c y)
    hB (fun φ δ hδ hφ p ↦ ?_) ?_ hΦ_closure
  · refine norm_sum_le_of_nonarch' (PadicAlgCl.isNonarchimedean ℓ) _ _ (mul_nonneg hB.le hδ.le) fun q _ ↦ ?_
    by_cases hmem : c⁻¹ * D.diagEmb q.out * p.1 ∈ K'
    · simp only [hmem, ↓reduceDIte]
      have h_off : ‖offPlaceTwist D ℓ k T c (c⁻¹ * D.diagEmb q.out * p.1) p.2 y‖ ≤ B :=
        (norm_le_pi_norm _ p.2).trans (hR_le _ ⟨⟨_, hmem⟩, rfl⟩)
      rw [norm_mul]
      exact mul_le_mul h_off (hφ ⟨_, hmem⟩) (norm_nonneg _) hB.le
    · simp [hmem, mul_nonneg hB.le hδ.le]
  · rintro _ ⟨_, ⟨w, hw2, hwk, hwT, k₀, r, s, rfl⟩, rfl⟩
    obtain ⟨φ, M, hφ_sc, hM_inter, h_eq⟩ :=
      exists_supercuspidal_padicModel_eq_transporterLinearMap ℓ D hdef v₀ φ_v₀ k hk_odd hk3 ω m c_idemp f_GL2
        hbiinv hcent_gl2 hidemp K' K₀ hK'_open hK'_cpt hK₀_open hK₀_le hK'_away hK₀_char hmax_v₀ hcent
        T c y w hw2 hwk hwT k₀ (Pi.single r 1) (Pi.single s 1)
    have hgen_eq : (fun x : K' ↦ (gen w k₀ r s : K' → PadicAlgCl ℓ) x) =
        fun x : K' ↦ New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ ((x⁻¹ * k₀ : K').1)))) *
          ((Pi.single r 1) ⬝ᵥ quatPadicWeightMatrixOn ℓ Subtype.val w
            (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) *ᵥ (Pi.single s 1)) := by
      ext x; simp [gen, qwc7Gen, Matrix.mulVec_single, Subgroup.coe_mul]
    change (transporterLinearMap D hdef ℓ k K' hK'_open hK'_cpt T c y
        (fun x : K' ↦ (gen w k₀ r s : K' → PadicAlgCl ℓ) x)) ∈ Submodule.span (PadicAlgCl ℓ) S_span
    rw [hgen_eq, ← h_eq]
    exact hS w hw2 hwk hwT φ hφ_sc M hM_inter

end UniformClosure

section EigenformSpan

open DoubleCoset ComplexConjugate Pointwise

end EigenformSpan

end Lib.HilbertGalois.QWC
