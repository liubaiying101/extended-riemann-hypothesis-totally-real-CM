module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtAnalyticEval
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartTriv
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Chart Algebra, Rational Coordinates, and Nonvanishing Clearings (`ExtGAGACompat`)

1. `dense_W_ℂ_zero` and `rationalFunction_s_gen_ℂ`: identifies
   `rationalFunction ℒ.obj e₀ hU₀ (W_ℂ ep j.1) (s_gen_ℂ ep D j.1)` as a multiple of
   `rationalFunction ℒ.obj e₀ hU₀ (W_ℂ ep j₀.1) (s_gen_ℂ ep D j₀.1)`.
2. `extRatioA_overlap_mul`: cocycle relation `extRatioA ep j a * extRatioA ep j₀ j.1 = extRatioA ep j₀ a`.
3. `extF0W`, `extFkW`, `xAlg_ext`, `αAlg_ext`, chart-invariance `xAlg_ext_eq_on_chart`,
   `αAlg_ext_eq_on_chart`, and `mvpolyClearDen_extF0W_ne_zero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter HomogeneousLocalization Limits MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry
  TopologicalSpace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ChartAlgebraCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma dense_W_ℂ_zero (ep : ExtParams P 𝔫 cl) :
    Dense (W_ℂ ep (Sum.inl (Sum.inl 0)) : Set (Y0ℂ (C_ext_O ep))) :=
  let : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  dense_iff_inter_open.mpr fun U hUo ⟨x, hx⟩ ↦
    let ⟨y, hy⟩ := PreirreducibleSpace.isPreirreducible_univ U
      (W_ℂ ep (Sum.inl (Sum.inl 0))) hUo (W_ℂ ep _).isOpen (by rw [Set.univ_inter]; exact ⟨x, hx⟩)
      (by rw [Set.univ_inter]; exact Opens.nonempty_coeSort.mp (W_ℂ_zero_nonempty ep))
    ⟨y, hy.2.1, hy.2.2⟩

lemma rationalFunction_s_gen_ℂ (ep : ExtParams P 𝔫 cl) {D : ℕ} (hD : 0 < D) (j : ExtNonemptyIdx ep) :
    letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
    letI : Nonempty (W_ℂ ep j.1) := j.2
    letI : Nonempty (W_ℂ ep (Sum.inl (Sum.inl 0))) := W_ℂ_zero_nonempty ep
    let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    let ℒ := TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D
    Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep) (W_ℂ ep j.1)
      (s_gen_ℂ ep D j.1) =
      ((Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1)) ^ D *
        Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep) (W_ℂ ep j₀.1)
          (s_gen_ℂ ep D j₀.1) := by
  let : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  let : Nonempty (W_ℂ ep j.1) := j.2
  let Y := Y0ℂ (C_ext_O ep); let ℒ := TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D
  let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  let : Nonempty (W_ℂ ep j₀.1) := j₀.2
  let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
  have hW_ne : Nonempty W := Opens.nonempty_coeSort.mpr
    (((dense_W_ℂ_zero ep).inter_open_nonempty _ (W_ℂ ep j.1).isOpen
      (Opens.nonempty_coeSort.mp j.2)).imp fun _ h ↦ ⟨h.2, h.1⟩)
  have hmap : Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep) (W_ℂ ep j.1)
        (s_gen_ℂ ep D j.1) =
      Scheme.Modules.rationalFunction ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep) W
        (ℒ.obj.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1).op (s_gen_ℂ ep D j.1)) :=
    (Scheme.Modules.rationalFunction_map ℒ.obj (t_ℂ ep hD j₀) (dense_W_ℂ_zero ep)
      (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1) (s_gen_ℂ ep D j.1)).symm
  have hg1_j : (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1).op
      (g1_W_ℂ ep j.1) = (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep j.1) := by
    dsimp only [g1_W_ℂ]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  have hg1_0 : (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op
      (g1_W_ℂ ep j₀.1) = (L0ℂ (C_ext_O ep)).obj.presheaf.map (homOfLE le_top : W ⟶ ⊤).op (g1_ℂ ep j₀.1) := by
    dsimp only [g1_W_ℂ]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  have hrel_s : ℒ.obj.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1).op (s_gen_ℂ ep D j.1) =
      (Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extRatioA ep j₀ j.1) ^ D) •
        ℒ.obj.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (s_gen_ℂ ep D j₀.1) := by
    dsimp only [s_gen_ℂ]
    rw [map_sectionTensorPow, map_sectionTensorPow, hg1_j, hg1_0, g1_ℂ_rel ep j₀ j, sectionTensorPow_smul]
  dsimp only
  rw [hmap, hrel_s, Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map, map_pow,
    Y.presheaf.germ_res_apply (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1) (genericPoint Y)
      (Scheme.genericPoint_mem _)]

lemma extRatioA_overlap_mul (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) (a : ExtIndex ep) :
    let Y := Y0ℂ (C_ext_O ep); let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
    Y.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1).op (extRatioA ep j a) *
        Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extRatioA ep j₀ j.1) =
      Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extRatioA ep j₀ a) := by
  intro Y j₀ W
  let := MvPolynomial.gradedAlgebra (R := ℤ) (σ := ExtIndex ep)
  let U : (ProjSpace (ExtIndex ep)).Opens :=
    (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j₀.1 ⊓
      (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens j.1
  have hprod : ((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_right : U ⟶ _).op
        (ProjSpace.coordSection j.1 a)) *
      ((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
        (ProjSpace.coordSection j₀.1 j.1)) =
      (ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
        (ProjSpace.coordSection j₀.1 a) := by
    refine Subtype.ext (funext fun x ↦ ?_); apply HomogeneousLocalization.val_injective
    have hja : (((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_right : U ⟶ _).op
          (ProjSpace.coordSection j.1 a)).val x).val =
        Localization.mk (MvPolynomial.X (R := ℤ) a ^ 1) ⟨MvPolynomial.X (R := ℤ) j.1 ^ 1,
          fun h ↦ x.2.2 (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
    have h0j : (((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
          (ProjSpace.coordSection j₀.1 j.1)).val x).val =
        Localization.mk (MvPolynomial.X (R := ℤ) j.1 ^ 1) ⟨MvPolynomial.X (R := ℤ) j₀.1 ^ 1,
          fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
    have h0a : (((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
          (ProjSpace.coordSection j₀.1 a)).val x).val =
        Localization.mk (MvPolynomial.X (R := ℤ) a ^ 1) ⟨MvPolynomial.X (R := ℤ) j₀.1 ^ 1,
          fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
    change (((((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_right : U ⟶ _).op
          (ProjSpace.coordSection j.1 a)).val x) *
        (((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE inf_le_left : U ⟶ _).op
          (ProjSpace.coordSection j₀.1 j.1)).val x)).val) = _
    rw [HomogeneousLocalization.val_mul, hja, h0j, h0a, Localization.mk_mul]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
    dsimp only; simp only [pow_one, Submonoid.coe_mul]; ring
  let W_O : (Y0Ext_O ep).Opens := W_ext ep j₀.1 ⊓ W_ext ep j.1
  have hWO_le : W_O ≤ πY0_ext ep ⁻¹ᵁ U := (Scheme.Hom.preimage_inf (πY0_ext ep)).ge
  have hW_le : W ≤ pY0ℂ ep ⁻¹ᵁ W_O := (Scheme.Hom.preimage_inf (pY0ℂ ep)).ge
  let f_pull := ((πY0_ext ep).appLE U W_O hWO_le ≫ (pY0ℂ ep).appLE W_O W hW_le).hom
  have h_pull (i k : ExtIndex ep) (h_iU : U ≤ (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i)
      (h_iW : W ≤ W_ℂ ep i) :
      f_pull ((ProjSpace (ExtIndex ep)).presheaf.map (homOfLE h_iU).op (ProjSpace.coordSection i k)) =
        Y.presheaf.map (homOfLE h_iW).op (((pY0ℂ ep).appLE (W_ext ep i) (W_ℂ ep i) le_rfl).hom
          (ratio_Y0 ep i k)) := by
    dsimp only [f_pull, ratio_Y0]
    have hpre : W ≤ (pY0ℂ ep ≫ πY0_ext ep) ⁻¹ᵁ (ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i := by
      rw [Scheme.Hom.comp_preimage]; exact h_iW
    have h1 : (ProjSpace (ExtIndex ep)).presheaf.map (homOfLE h_iU).op ≫
          (πY0_ext ep).appLE U W_O hWO_le ≫ (pY0ℂ ep).appLE W_O W hW_le =
        (pY0ℂ ep ≫ πY0_ext ep).appLE _ W hpre := by
      rw [← Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE]
    have h2 : (πY0_ext ep).appLE _ (W_ext ep i) le_rfl ≫
          (pY0ℂ ep).appLE (W_ext ep i) (W_ℂ ep i) le_rfl ≫ Y.presheaf.map (homOfLE h_iW).op =
        (pY0ℂ ep ≫ πY0_ext ep).appLE _ W hpre := by
      rw [Scheme.Hom.appLE_map (pY0ℂ ep) le_rfl (homOfLE h_iW).op, Scheme.Hom.appLE_comp_appLE]
    exact ConcreteCategory.congr_hom (h1.trans h2.symm) (ProjSpace.coordSection i k)
  have hprod' := congrArg f_pull hprod
  rw [map_mul, h_pull j.1 a inf_le_right inf_le_right, h_pull j₀.1 j.1 inf_le_left inf_le_left,
    h_pull j₀.1 a inf_le_left inf_le_left] at hprod'
  simpa only [pY0ℂ_appLE_ratio_Y0] using hprod'

/-- Chart-level `f₀ / h_j` in `Γ(Y0ℂ, W_ℂ ep j.1)`. -/
def extF0W (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep) :
    Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) :=
  extChartPullbackAlgHom ep j (extF0C ep j pkg)

/-- Chart-level `f_basis k / h_j` in `Γ(Y0ℂ, W_ℂ ep j.1)`. -/
def extFkW (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep)
    (k : Fin (Fintype.card (InfinitePlace F))) : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) :=
  extChartPullbackAlgHom ep j (extFkC ep j pkg k)

lemma extF0W_eval (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    (evChart_ext ep j (extF0W ep pkg j)).eval hz =
      pkg.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
        (rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
  rw [extF0W]; change (evChart_ext ep j (((ν0ℂ ep).appLE _ _ _).hom _)).eval hz = _
  rw [evChart_ext_comp_ν0ℂ]; exact extF0C_eval ep j pkg hz

lemma extFkW_eval (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep)
    (k : Fin (Fintype.card (InfinitePlace F))) {z : InfinitePlace F → ℂ} (hz : z ∈ V_chart ep j.1) :
    (evChart_ext ep j (extFkW ep pkg j k)).eval hz =
      (pkg.f_basis k).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) /
        (rmExtNullForm ep j.1).1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) := by
  rw [extFkW]; change (evChart_ext ep j (((ν0ℂ ep).appLE _ _ _).hom _)).eval hz = _
  rw [evChart_ext_comp_ν0ℂ]; exact extFkC_eval ep j pkg k hz

lemma extF0W_ne_zero (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep) :
    extF0W ep pkg j ≠ 0 := fun h0 ↦ by
  obtain ⟨z₀, hz₀⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hz₀)
  obtain ⟨z₁, hz₁_ball, hz₁_ne⟩ := halfSpaceSet_restrict_ne_zero pkg.hf₀_ne hr fun u hu ↦ (hr_sub hu).1
  have h1 := congrArg (fun x ↦ (evChart_ext ep j x).eval (hr_sub hz₁_ball)) h0
  rw [map_zero, HolomorphicOnOpen.eval_zero, extF0W_eval ep pkg j (hr_sub hz₁_ball)] at h1
  exact hz₁_ne (div_eq_zero_iff.mp h1 |>.resolve_right (hr_sub hz₁_ball).2)

private lemma extLinSum_overlap (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (c : (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1) ⊕ Unit) → ℂ) :
    let Y := Y0ℂ (C_ext_O ep); let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
    (Y.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1).op
        (extChartPullbackAlgHom ep j (letI : Algebra ℂ _ := cExtCAlgebra ep (V_ℂ ep j.1);
          letI := ep.instFiniteAug; letI := Fintype.ofFinite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
          ∑ a, c a • extRatioC ep j (Sum.inl a))) *
      Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extRatioA ep j₀ j.1)) =
      Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op
        (extChartPullbackAlgHom ep j₀ (letI : Algebra ℂ _ := cExtCAlgebra ep (V_ℂ ep j₀.1);
          letI := ep.instFiniteAug; letI := Fintype.ofFinite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
          ∑ a, c a • extRatioC ep j₀ (Sum.inl a))) := by
  let Y := Y0ℂ (C_ext_O ep); let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
  let : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
  let : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := Fintype.ofFinite _
  have hsum (u : ExtNonemptyIdx ep) :
      (letI : Algebra ℂ _ := y0CAlgebra ep (W_ℂ ep u.1); extChartPullbackAlgHom ep u
        (letI : Algebra ℂ _ := cExtCAlgebra ep (V_ℂ ep u.1); ∑ a, c a • extRatioC ep u (Sum.inl a))) =
        (letI : Algebra ℂ _ := y0CAlgebra ep (W_ℂ ep u.1); ∑ a, c a • extRatioA ep u (Sum.inl a)) := by
    let : Algebra ℂ _ := y0CAlgebra ep (W_ℂ ep u.1)
    let : Algebra ℂ _ := cExtCAlgebra ep (V_ℂ ep u.1)
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [map_smul]; rfl
  have hsm (u : ExtNonemptyIdx ep) {h : W ≤ W_ℂ ep u.1} (r : ℂ) (x : Γ(Y, W_ℂ ep u.1)) :
      (letI : Algebra ℂ _ := y0CAlgebra ep (W_ℂ ep u.1); Y.presheaf.map (homOfLE h).op (r • x)) =
        (letI : Algebra ℂ _ := y0CAlgebra ep W; r • Y.presheaf.map (homOfLE h).op x) := by
    let : Y.Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    let : Algebra ℂ _ := y0CAlgebra ep (W_ℂ ep u.1); let : Algebra ℂ _ := y0CAlgebra ep W
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1; rw [y0CAlgebra_eq_baseRing, y0CAlgebra_eq_baseRing]
    change (ConcreteCategory.hom (Y.presheaf.map (homOfLE h).op))
        (((Y.baseRingToStructurePresheaf ℂ).app (op (W_ℂ ep u.1))).hom r) = _
    rw [← ConcreteCategory.comp_apply, ← (Y.baseRingToStructurePresheaf ℂ).naturality (homOfLE h).op]; rfl
  let : Algebra ℂ _ := y0CAlgebra ep W
  dsimp only; rw [hsum j, hsum j₀, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsm j (h := inf_le_right), hsm j₀ (h := inf_le_left), smul_mul_assoc]
  exact congrArg (c a • ·) (extRatioA_overlap_mul ep j (Sum.inl a))

lemma extF0W_overlap (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep) :
    let Y := Y0ℂ (C_ext_O ep); let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
    Y.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1).op (extF0W ep pkg j) *
        Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extRatioA ep j₀ j.1) =
      Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extF0W ep pkg j₀) :=
  extLinSum_overlap ep j (pkg.Λ' 0)

lemma extFkW_overlap (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep)
    (k : Fin (Fintype.card (InfinitePlace F))) :
    let Y := Y0ℂ (C_ext_O ep); let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
    let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
    Y.presheaf.map (homOfLE inf_le_right : W ⟶ W_ℂ ep j.1).op (extFkW ep pkg j k) *
        Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extRatioA ep j₀ j.1) =
      Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op (extFkW ep pkg j₀ k) :=
  extLinSum_overlap ep j (pkg.Λ' k.succ)

/-- Rational coordinates `x_k = f_basis k / f₀` in `Y0ℂ.functionField`. -/
def xAlg_ext (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep)
    (k : Fin (Fintype.card (InfinitePlace F))) :
    letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
    (Y0ℂ (C_ext_O ep)).functionField :=
  letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  letI : Nonempty (W_ℂ ep (Sum.inl (Sum.inl 0))) := W_ℂ_zero_nonempty ep
  (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep (Sum.inl (Sum.inl 0)))
      (extFkW ep pkg ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩ k) /
    (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep (Sum.inl (Sum.inl 0)))
      (extF0W ep pkg ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩)

/-- Primitive element `α = P_α(h_a / f₀)` in `Y0ℂ.functionField`. -/
def αAlg_ext (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) :
    letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
    (Y0ℂ (C_ext_O ep)).functionField :=
  let Y := Y0ℂ (C_ext_O ep); let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  letI : AlgebraicGeometry.IsIntegral Y := isIntegral_Y0ℂ_ext ep
  letI : Nonempty (W_ℂ ep j₀.1) := j₀.2; letI : Y.Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  MvPolynomial.eval₂ (algebraMap ℂ Y.functionField)
    (fun a ↦ Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ a) /
      Y.germToFunctionField (W_ℂ ep j₀.1) (extF0W ep pkg j₀)) pkg.P_α

lemma ratio_eq_on_chart_germ (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep)
    (j : ExtNonemptyIdx ep) (num : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1))
    (num0 : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (Sum.inl (Sum.inl 0))))
    (h_ov : (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_right :
          W_ℂ ep (Sum.inl (Sum.inl 0)) ⊓ W_ℂ ep j.1 ⟶ W_ℂ ep j.1).op num *
        (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left :
          W_ℂ ep (Sum.inl (Sum.inl 0)) ⊓ W_ℂ ep j.1 ⟶ W_ℂ ep (Sum.inl (Sum.inl 0))).op
          (extRatioA ep ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩ j.1) =
        (Y0ℂ (C_ext_O ep)).presheaf.map (homOfLE inf_le_left :
          W_ℂ ep (Sum.inl (Sum.inl 0)) ⊓ W_ℂ ep j.1 ⟶ W_ℂ ep (Sum.inl (Sum.inl 0))).op num0) :
    letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
    letI : Nonempty (W_ℂ ep j.1) := j.2; letI : Nonempty (W_ℂ ep (Sum.inl (Sum.inl 0))) := W_ℂ_zero_nonempty ep
    (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep j.1) num /
        (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep j.1) (extF0W ep pkg j) =
      (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep (Sum.inl (Sum.inl 0))) num0 /
        (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep (Sum.inl (Sum.inl 0)))
          (extF0W ep pkg ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩) := by
  let : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  let : Nonempty (W_ℂ ep j.1) := j.2
  let Y := Y0ℂ (C_ext_O ep); let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  let : Nonempty (W_ℂ ep j₀.1) := j₀.2; let W : Y.Opens := W_ℂ ep j₀.1 ⊓ W_ℂ ep j.1
  have hW_ne : Nonempty W := Opens.nonempty_coeSort.mpr
    (((dense_W_ℂ_zero ep).inter_open_nonempty _ (W_ℂ ep j.1).isOpen
      (Opens.nonempty_coeSort.mp j.2)).imp fun _ h ↦ ⟨h.2, h.1⟩)
  have hrat_ne : Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1) ≠ 0 := by
    have h0 : extRatioA ep j₀ j.1 ≠ 0 := fun h0 ↦ by
      have hW0 := congrArg (Y.presheaf.map (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1).op) h0
      rw [map_zero] at hW0
      have hF := extF0W_overlap ep pkg j; dsimp only at hF; rw [hW0, mul_zero] at hF
      exact extF0W_ne_zero ep pkg j₀ (Y.germToFunctionField_injective (W_ℂ ep j₀.1) <| by
        rw [← Y.presheaf.germ_res_apply (homOfLE inf_le_left : W ⟶ W_ℂ ep j₀.1) (genericPoint Y)
          (Scheme.genericPoint_mem _), ← hF, map_zero, map_zero])
    exact (map_ne_zero_iff _ (Y.germToFunctionField_injective (W_ℂ ep j₀.1))).mpr h0
  have hf0_ne : Y.germToFunctionField (W_ℂ ep j.1) (extF0W ep pkg j) ≠ 0 :=
    (map_ne_zero_iff _ (Y.germToFunctionField_injective (W_ℂ ep j.1))).mpr (extF0W_ne_zero ep pkg j)
  have hf00_ne : Y.germToFunctionField (W_ℂ ep j₀.1) (extF0W ep pkg j₀) ≠ 0 :=
    (map_ne_zero_iff _ (Y.germToFunctionField_injective (W_ℂ ep j₀.1))).mpr (extF0W_ne_zero ep pkg j₀)
  have heq0 := congrArg (Y.germToFunctionField W) (extF0W_overlap ep pkg j)
  have heqn := congrArg (Y.germToFunctionField W) h_ov
  rw [map_mul, Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply] at heq0 heqn
  rw [div_eq_div_iff hf0_ne hf00_ne]
  exact mul_right_cancel₀ hrat_ne (by calc
    _ = (Y.germToFunctionField (W_ℂ ep j.1) num * Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1)) *
        Y.germToFunctionField (W_ℂ ep j₀.1) (extF0W ep pkg j₀) := by ring
    _ = Y.germToFunctionField (W_ℂ ep j₀.1) num0 *
          (Y.germToFunctionField (W_ℂ ep j.1) (extF0W ep pkg j) *
            Y.germToFunctionField (W_ℂ ep j₀.1) (extRatioA ep j₀ j.1)) := by rw [heqn, heq0]
    _ = _ := by ring)

lemma xAlg_ext_eq_on_chart (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep)
    (j : ExtNonemptyIdx ep) (k : Fin (Fintype.card (InfinitePlace F))) :
    letI : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
    letI : Nonempty (W_ℂ ep j.1) := j.2
    (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep j.1) (extFkW ep pkg j k) /
        (Y0ℂ (C_ext_O ep)).germToFunctionField (W_ℂ ep j.1) (extF0W ep pkg j) = xAlg_ext ep pkg k :=
  ratio_eq_on_chart_germ ep pkg j (extFkW ep pkg j k)
    (extFkW ep pkg ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩ k) (extFkW_overlap ep pkg j k)

lemma αAlg_ext_eq_on_chart (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (j : ExtNonemptyIdx ep) :
    let Y := Y0ℂ (C_ext_O ep); letI : AlgebraicGeometry.IsIntegral Y := isIntegral_Y0ℂ_ext ep
    letI : Nonempty (W_ℂ ep j.1) := j.2; letI : Y.Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
    MvPolynomial.eval₂ (algebraMap ℂ Y.functionField)
      (fun a ↦ Y.germToFunctionField (W_ℂ ep j.1) (extRatioA ep j a) /
        Y.germToFunctionField (W_ℂ ep j.1) (extF0W ep pkg j)) pkg.P_α = αAlg_ext ep pkg := by
  intro Y
  let : AlgebraicGeometry.IsIntegral Y := isIntegral_Y0ℂ_ext ep
  let : Y.Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  refine congr_arg (fun f ↦ MvPolynomial.eval₂ (algebraMap ℂ Y.functionField) f pkg.P_α) ?_
  funext a; exact ratio_eq_on_chart_germ ep pkg j (extRatioA ep j a)
    (extRatioA ep ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩ a) (extRatioA_overlap_mul ep j a)

lemma mvpolyClearDen_extF0W_ne_zero (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep)
    (j : ExtNonemptyIdx ep) {Q : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ}
    (hQ : Q ≠ 0) {D_deg : ℕ} (hD_deg : Q.totalDegree ≤ D_deg) :
    (letI : Algebra ℂ _ := y0CAlgebra ep (W_ℂ ep j.1)
     mvpolyClearDen (extFkW ep pkg j) (fun _ ↦ extF0W ep pkg j) Q D_deg) ≠ 0 := by
  let : Algebra ℂ _ := y0CAlgebra ep (W_ℂ ep j.1)
  let : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  by_contra h0
  let G_Q := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) Q Q.totalDegree
  have hGQ_ne : G_Q ≠ 0 := mvpoly_nonzero_on_halfSpace pkg.hf₀_ne pkg.hx_indep hQ
  obtain ⟨z₀, hz₀⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hz₀)
  obtain ⟨z₁, hz₁_ball, hz₁_ne⟩ := halfSpaceSet_restrict_ne_zero (mul_ne_zero pkg.hf₀_ne hGQ_ne)
    hr fun u hu ↦ (hr_sub hu).1
  have hz₁ := hr_sub hz₁_ball
  let τ₁ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₁ w)
  have hf0_τ : pkg.f₀.1 τ₁ ≠ 0 := fun h ↦ hz₁_ne (by change pkg.f₀.1 τ₁ * G_Q.1 τ₁ = 0; rw [h, zero_mul])
  have hGQ_τ : G_Q.1 τ₁ ≠ 0 := fun h ↦ hz₁_ne (by change pkg.f₀.1 τ₁ * G_Q.1 τ₁ = 0; rw [h, mul_zero])
  have hev := congrArg (fun x ↦ (evChart_ext ep j x).eval hz₁) h0
  rw [map_zero, HolomorphicOnOpen.eval_zero] at hev
  let ev_j := (openHolEvalAlgHom hz₁).comp (evChart_ext ep j)
  have hx_ev (k : Fin (Fintype.card (InfinitePlace F))) :
      ev_j (extF0W ep pkg j) * ((pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) = ev_j (extFkW ep pkg j k) := by
    change (evChart_ext ep j (extF0W ep pkg j)).eval hz₁ * _ = (evChart_ext ep j (extFkW ep pkg j k)).eval hz₁
    rw [extF0W_eval ep pkg j hz₁, extFkW_eval ep pkg j k hz₁]
    change (pkg.f₀.1 τ₁ / _) * ((pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) = (pkg.f_basis k).1 τ₁ / _
    field_simp [hf0_τ, hz₁.2]
  have hm := map_mvpolyClearDen ev_j (extFkW ep pkg j) (fun _ ↦ extF0W ep pkg j)
    (fun k ↦ (pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) hx_ev Q hD_deg
  change (evChart_ext ep j (mvpolyClearDen _ _ Q D_deg)).eval hz₁ = _ at hm
  rw [hev, Finset.prod_const, Finset.card_fin] at hm
  let evH : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 τ₁, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hGQ_eval : evH G_Q = (evH pkg.f₀ ^ Q.totalDegree) ^ Fintype.card (InfinitePlace F) *
      MvPolynomial.eval (fun k ↦ (pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) Q := by
    simpa [G_Q, Finset.prod_const] using map_mvpolyClearDen evH pkg.f_basis (fun _ ↦ pkg.f₀)
      (fun k ↦ (pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) (fun k ↦ mul_div_cancel₀ _ hf0_τ) Q le_rfl
  change G_Q.1 τ₁ = (pkg.f₀.1 τ₁ ^ Q.totalDegree) ^ Fintype.card (InfinitePlace F) * _ at hGQ_eval
  have hQ_τ : MvPolynomial.eval (fun k ↦ (pkg.f_basis k).1 τ₁ / pkg.f₀.1 τ₁) Q ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hGQ_eval; exact hGQ_τ hGQ_eval
  have hev0_nz : ev_j (extF0W ep pkg j) ≠ 0 := by
    change (evChart_ext ep j (extF0W ep pkg j)).eval hz₁ ≠ 0
    rw [extF0W_eval ep pkg j hz₁]; exact div_ne_zero hf0_τ hz₁.2
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero D_deg hev0_nz)) hQ_τ hm.symm

end ChartAlgebraCompat

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
