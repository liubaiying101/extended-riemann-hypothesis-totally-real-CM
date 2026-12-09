module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeFiber
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSNF
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeTrans
public import Lib.Shimura.ThetaGroup
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSeries
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Power Tuple `F_M_entire` and Automorphy Factor `a_M` over `F₂`

Constructs `F_M_entire` (`snf.M`-th power projective tuple on `EntireLaurent F₂ g`), its
`EntireAutomorphyFactor` `a_M` over `snf.u_F₂.ker` with `a_M.φ y = snf.M • w.a.φ y₁`,
membership `F_M_entire α ∈ ThetaSpace a_M`, ideal-span `⊤` on every `symmBox`, and character
triviality on `w.u_F₁.ker` via ampleness.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section PowerAutomorphy
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} {arc : RMGenericArc X w₀}
  {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
  [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
  {eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver}
  {M_tor : ℕ} {F₁ : Type}
  [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
  (snf : PolRangeSNFData w)

noncomputable def kerEquiv : w.u_F₁.ker ≃* snf.u_F₂.ker :=
  MulEquiv.ofBijective
    ({ toFun := fun y ↦ ⟨torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) y.1, by
        rw [snf.hu_F₂_ker]; exact Subgroup.mem_map_of_mem _ y.2⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) } : w.u_F₁.ker →* snf.u_F₂.ker)
    ⟨fun _ _ h ↦ Subtype.ext <| funext fun k ↦ Units.ext <|
      (algebraMap F₁ snf.F₂).injective (congrArg (fun z ↦ (z.1 k : snf.F₂)) h),
     fun y ↦ by
      have hy_mem : (y : Fin (Module.finrank ℚ F) → snf.F₂ˣ) ∈
          w.u_F₁.ker.map (torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F)) := by
        rw [← snf.hu_F₂_ker]; exact y.2
      obtain ⟨y₁, hy₁, hy⟩ := Subgroup.mem_map.mp hy_mem
      exact ⟨⟨y₁, hy₁⟩, Subtype.ext hy⟩⟩

noncomputable def F_base (j : RMLevelIndex P e (r * r * n)) :
    EntireLaurent snf.F₂ (Module.finrank ℚ F) :=
  mapEntireLaurent snf.hF₂_algMap_norm (w.F_laurent j)

noncomputable def F_M_entire (α : Fin snf.M → RMLevelIndex P e (r * r * n)) :
    EntireLaurent snf.F₂ (Module.finrank ℚ F) :=
  ∏ k : Fin snf.M, F_base snf (α k)

private lemma mapEntireLaurent_monomial (m : Fin (Module.finrank ℚ F) → ℤ) (c : F₁) :
    mapEntireLaurent snf.hF₂_algMap_norm (EntireLaurent.monomial m c) =
      EntireLaurent.monomial m (algebraMap F₁ snf.F₂ c) := by
  ext k; simp only [EntireLaurent.monomial_coeff]
  change algebraMap F₁ snf.F₂ (if k = m then c else 0) = _
  split_ifs <;> simp

private lemma mapEntireLaurent_translate (y : Fin (Module.finrank ℚ F) → F₁ˣ)
    (f : EntireLaurent F₁ (Module.finrank ℚ F)) :
    mapEntireLaurent snf.hF₂_algMap_norm (EntireLaurent.translate y f) =
      EntireLaurent.translate (torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) y)
        (mapEntireLaurent snf.hF₂_algMap_norm f) := by
  ext m
  change algebraMap F₁ snf.F₂ (f.coeff m * (evalChar m y).val) =
    algebraMap F₁ snf.F₂ (f.coeff m) * (evalChar m (torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) y)).val
  rw [map_mul]; congr 1
  unfold evalChar AlgebraicGeometry.Degeneration.torusMap
  rw [Units.coe_prod, Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl

noncomputable def a_M : EntireAutomorphyFactor snf.F₂ (Module.finrank ℚ F) snf.u_F₂.ker where
  factor y := (Units.map (mapEntireLaurent snf.hF₂_algMap_norm).toMonoidHom
    (w.a.factor ((kerEquiv snf).symm y))) ^ snf.M
  factor_one := by simp [w.a.factor_one]
  factor_mul y₁ y₂ := by
    have hker : (kerEquiv snf).symm (y₁ * y₂) = (kerEquiv snf).symm y₁ * (kerEquiv snf).symm y₂ :=
      map_mul (kerEquiv snf).symm y₁ y₂
    have hmul := w.a.factor_mul ((kerEquiv snf).symm y₁) ((kerEquiv snf).symm y₂)
    have hy₂ : torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) ((kerEquiv snf).symm y₂).1 = y₂.1 :=
      congrArg Subtype.val ((kerEquiv snf).apply_symm_apply y₂)
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.coe_map, Units.coe_map, Units.coe_map]
    change (mapEntireLaurent snf.hF₂_algMap_norm (w.a.factor ((kerEquiv snf).symm (y₁ * y₂)) : EntireLaurent F₁ (Module.finrank ℚ F))) ^ snf.M =
      EntireLaurent.translate y₂.1 ((mapEntireLaurent snf.hF₂_algMap_norm (w.a.factor ((kerEquiv snf).symm y₁) : EntireLaurent F₁ (Module.finrank ℚ F))) ^ snf.M) *
        (mapEntireLaurent snf.hF₂_algMap_norm (w.a.factor ((kerEquiv snf).symm y₂) : EntireLaurent F₁ (Module.finrank ℚ F))) ^ snf.M
    rw [hker, hmul, map_mul, mul_pow, map_pow, mapEntireLaurent_translate, hy₂]

lemma a_M_φ (y : snf.u_F₂.ker) :
    (a_M snf).φ y = (snf.M : ℤ) • w.a.φ ((kerEquiv snf).symm y) := by
  let y₁ := (kerEquiv snf).symm y
  have h1 := (a_M snf).factor_eq_monomial y
  have h2 := w.a.factor_eq_monomial y₁
  have hm : ((a_M snf).factor y : EntireLaurent snf.F₂ (Module.finrank ℚ F)) =
      EntireLaurent.monomial (-((snf.M : ℤ) • w.a.φ y₁))
        ((algebraMap F₁ snf.F₂ (w.a.d y₁ : F₁)⁻¹) ^ snf.M) := by
    change (mapEntireLaurent snf.hF₂_algMap_norm (w.a.factor y₁ : EntireLaurent F₁ (Module.finrank ℚ F))) ^ snf.M = _
    rw [h2, mapEntireLaurent_monomial]
    clear h1 h2
    induction snf.M with
    | zero => ext m; simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Nat.cast_succ, add_smul, one_smul, neg_add]
      ext m; rw [EntireLaurent.mul_coeff, tsum_eq_single (-((k : ℤ) • w.a.φ y₁))
        (fun b hb ↦ by rw [EntireLaurent.monomial_coeff, ite_eq_right hb, zero_mul])]
      simp only [EntireLaurent.monomial_coeff, ↓reduceIte, sub_eq_iff_eq_add]
      split_ifs with h_eq1 h_eq2 h_eq2
      · rfl
      · exfalso; apply h_eq2; rw [h_eq1]; abel
      · exfalso; apply h_eq1; rw [h_eq2]; abel
      · rw [mul_zero]
  have hcoeff := congrArg (fun f : EntireLaurent snf.F₂ (Module.finrank ℚ F) ↦
    f.coeff (-((snf.M : ℤ) • w.a.φ y₁))) (h1.symm.trans hm)
  simp only [EntireLaurent.monomial_coeff, ↓reduceIte] at hcoeff
  have hnz : (algebraMap F₁ snf.F₂ (w.a.d y₁ : F₁)⁻¹) ^ snf.M ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap F₁ snf.F₂).injective).mpr (inv_ne_zero (w.a.d y₁).ne_zero))
  split_ifs at hcoeff with h_eq
  · exact neg_inj.mp h_eq.symm
  · exact absurd hcoeff hnz.symm

lemma F_M_mem_thetaSpace (α : Fin snf.M → RMLevelIndex P e (r * r * n)) :
    F_M_entire snf α ∈ ThetaSpace (a_M snf) := by
  intro y
  let y₁ := (kerEquiv snf).symm y
  have hy_eq : torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) y₁.1 = y.1 :=
    congrArg Subtype.val ((kerEquiv snf).apply_symm_apply y)
  have hstep (k : Fin snf.M) : EntireLaurent.translate y.1 (F_base snf (α k)) =
      (Units.map (mapEntireLaurent snf.hF₂_algMap_norm).toMonoidHom (w.a.factor y₁) :
        EntireLaurent snf.F₂ _) * F_base snf (α k) := by
    rw [← hy_eq, F_base, ← mapEntireLaurent_translate, w.hF_mem (α k) y₁, map_mul]; rfl
  calc EntireLaurent.translate y.1 (F_M_entire snf α)
      = ∏ k : Fin snf.M, EntireLaurent.translate y.1 (F_base snf (α k)) := by
          dsimp only [F_M_entire]; exact map_prod _ _ _
    _ = ∏ k : Fin snf.M, ((Units.map (mapEntireLaurent snf.hF₂_algMap_norm).toMonoidHom (w.a.factor y₁) :
          EntireLaurent snf.F₂ _) * F_base snf (α k)) := Finset.prod_congr rfl fun k _ ↦ hstep k
    _ = (a_M snf).factor y * F_M_entire snf α := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          change _ ^ snf.M * F_M_entire snf α = _
          rw [← Units.val_pow_eq_pow_val]; rfl

omit [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] in
lemma evalChar_eq_one_imp_zero (χ : Fin (Module.finrank ℚ F) → ℤ)
    (h : ∀ y : w.u_F₁.ker, evalChar χ y.1 = 1) : χ = 0 := by
  let b := EntireAutomorphyFactor.ampleBasis w.ha_ample
  have hlin : LinearIndependent ℝ (fun j ↦ logNorm (b j).1) := w.ha_ample.2.2.choose_spec.choose_spec.2.1
  let S : Submodule ℝ (Fin (Module.finrank ℚ F) → ℝ) := Submodule.span ℝ (Set.range fun j ↦ logNorm (b j).1)
  have hS_top : S = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun]
  have hv (v : Fin (Module.finrank ℚ F) → ℝ) (hv : v ∈ S) :
      ∑ k : Fin (Module.finrank ℚ F), (χ k : ℝ) * v k = 0 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hlog := congrArg (fun u : F₁ˣ ↦ -Real.log ‖(u : F₁)‖) (h (b j))
      simpa [neg_log_norm_evalChar] using hlog
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul c x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (χ _ : ℝ) c, ← Finset.mul_sum, hx, mul_zero]
  ext k
  exact Int.cast_injective (α := ℝ) (by
    simpa [Pi.single_apply] using hv (Pi.single k 1) (hS_top ▸ Submodule.mem_top))

lemma hF_M_span (N : ℕ) (hN : 1 ≤ N) :
    let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
    let hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
    let hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    Ideal.span (Set.range fun α : Fin snf.M → RMLevelIndex P e (r * r * n) ↦
      (F_M_entire snf α).toPolyannulus (symmBox q hq0 hq1 (Module.finrank ℚ F) N)) = ⊤ := by
  intro q hq0 hq1
  let rN := symmBox q hq0 hq1 (Module.finrank ℚ F) N
  have hbase : Ideal.span (Set.range fun j ↦ (F_base snf j).toPolyannulus rN) = ⊤ := by
    have heq : (fun j ↦ (F_base snf j).toPolyannulus rN) =
        fun j ↦ mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN ((w.F_laurent j).toPolyannulus rN) :=
      funext fun j ↦ mapEntireLaurent_toPolyannulus (hnorm := snf.hF₂_algMap_norm) rN (w.F_laurent j)
    rw [heq]
    exact ideal_span_mapPolyannulus_eq_top (hnorm := snf.hF₂_algMap_norm) rN _ (w.hF_span N hN)
  have hpow := ideal_span_pow_eq_top _ hbase snf.M
  have heq2 : (fun α : Fin snf.M → RMLevelIndex P e (r * r * n) ↦
      ∏ k : Fin snf.M, (F_base snf (α k)).toPolyannulus rN) =
      fun α ↦ (F_M_entire snf α).toPolyannulus rN :=
    funext fun α ↦ (map_prod (EntireLaurent.toPolyannulus rN) _ _).symm
  rwa [← heq2]

end PowerAutomorphy
end Lib.HilbertModularForms.Geometry.Engine
