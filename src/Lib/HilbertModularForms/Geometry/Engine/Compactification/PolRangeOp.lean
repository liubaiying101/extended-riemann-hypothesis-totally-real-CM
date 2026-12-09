module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeEval
import Lib.AlgebraicGeometry.Degeneration.UniformizationAutomorphy
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeDescent
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSeries
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeTrans
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation Operators on `L_M.H0 F₂` and Commutativity from Pairing Equality

1. `isSpan_ev_F₂_of_isTranslationLift`: `ev_F₂ (Φ (coordSection α))` spans `⊤` on every `symmBox`.
2. `cross_mul_of_isTranslationLift`: `ev_F₂ (Φ s)` cross-multiplies with `translate x₀ F_M_entire`.
3. `ev_F₂_apply_of_isTranslationLift`: every `IsTranslationLift` acts via `thetaTranslate x₀ χ' c'`
   on `ev_F₂` with `evalChar χ' y = evalChar ((a_M snf).φ y) x₀`.
4. `commute_of_pairing_eq`: compatible points `x₁, x₂` with `evalChar χ₂ x₁ = evalChar χ₁ x₂`
   give commuting lifts `Φ₁ * Φ₂ = Φ₂ * Φ₁`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

local instance instOverFiberMapOp {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {R : Type} [CommRing R]
    (b : Spec (CommRingCat.of R) ⟶ X.U_ab.toScheme) :
    ((Over.map b).obj (X.fiber b)).left.Over (Spec (CommRingCat.of R)) :=
  ⟨(X.fiber b).hom⟩

section Operators
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
  {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
  [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
  (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver)
  [IsMonHom eA.hom] {M_tor : ℕ} {F₁ : Type}
  [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
  (snf : PolRangeSNFData w)

omit [IsMonHom eA.hom] in
lemma isLinearSystem_pow :
    ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).IsLinearSystem :=
  ((X.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F)
    (arcBaseMapF₁ arc E' snf.F₂)).isPullback).pow snf.hM_pos.ne').isLinearSystem

omit [IsMonHom eA.hom] in
lemma hasConstFunctions_fiberF₂ :
    HasConstFunctions (X.fiber (arcBaseMapF₁ arc E' snf.F₂)).hom := by
  let bF₂ := arcBaseMapF₁ arc E' snf.F₂
  let A_E' := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜
  let A₀ := (arc.abelianVariety.baseChange E').toOver
  have hpb1 : IsPullback (fiberGrpIso arc eA (F₁ := snf.F₂)).inv.left (X.fiber bF₂).hom
      ((Over.pullback (Spec.algebraMap E' snf.F₂)).obj A_E').hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w _).trans (Category.comp_id _).symm⟩
  have hpb2 : IsPullback (Limits.pullback.fst A_E'.hom (Spec.algebraMap E' snf.F₂))
      ((Over.pullback (Spec.algebraMap E' snf.F₂)).obj A_E').hom A_E'.hom (Spec.algebraMap E' snf.F₂) :=
    IsPullback.of_hasPullback _ _
  have hpb3 : IsPullback eA.hom.left A_E'.hom A₀.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w _).trans (Category.comp_id _).symm⟩
  have hpb := (hpb1.paste_horiz hpb2).paste_horiz hpb3
  rw [Category.id_comp, Category.comp_id] at hpb
  exact hasConstFunctions_of_isPullback (Over.w (1 : 𝟙_ (Over (Spec (CommRingCat.of E'))) ⟶ A₀)) hpb

omit [IsMonHom eA.hom] in
lemma isSpan_ev_F₂_of_isTranslationLift
    (hL : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).IsLinearSystem)
    (x₀ : Fin (Module.finrank ℚ F) → snf.F₂ˣ)
    {Φ : Module.End snf.F₂ (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)}
    (hΦ : IsTranslationLift ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M)
      (snf.u_F₂ x₀ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom) Φ) :
    ∀ N : ℕ, 1 ≤ N →
      Ideal.span (Set.range fun α : Fin snf.M → RMLevelIndex P e (r * r * n) ↦
        (ev_F₂ arc eA snf (Φ (coordSection hL α))).toPolyannulus
          (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
            (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity))
            (Module.finrank ℚ F) N)) = ⊤ := by
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let L_M := (X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M
  let z₀ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂) :=
    snf.u_F₂ x₀ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
  have hge2 (N : ℕ) (hN : 2 ≤ N) :
      Ideal.span (Set.range fun α : Fin snf.M → RMLevelIndex P e (r * r * n) ↦
        (ev_F₂ arc eA snf (Φ (coordSection hL α))).toPolyannulus (symmBox q hq0 hq1 (Module.finrank ℚ F) N)) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪_max, h𝔪_le⟩ := Ideal.exists_le_maximal _ hne
    let k := Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox q hq0 hq1 (Module.finrank ℚ F) N) ⧸ 𝔪
    have : 𝔪.IsMaximal := h𝔪_max
    let : Field k := Ideal.Quotient.field 𝔪
    let π := Ideal.Quotient.mk 𝔪
    have hπ0 (α : Fin snf.M → RMLevelIndex P e (r * r * n)) :
        π ((ev_F₂ arc eA snf (Φ (coordSection hL α))).toPolyannulus (symmBox q hq0 hq1 (Module.finrank ℚ F) N)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (h𝔪_le (Ideal.subset_span ⟨α, rfl⟩))
    let p : Spec (CommRingCat.of k) ⟶ (X.fiber (arcBaseMapF₁ arc E' snf.F₂)).left :=
      Spec.map (CommRingCat.ofHom π) ≫ (uSymmF₂ arc eA snf N (by omega)).left
    obtain ⟨u_lift, hu_frame, hu_eq⟩ := hΦ
    obtain ⟨α, hα⟩ := L_M.exists_landsIn p
    obtain ⟨β, hβ⟩ := L_M.exists_landsIn (p ≫ (New.translation z₀).left)
    have hev := ev_F₂_spec arc eA snf N hN (Φ (coordSection hL β)) α (.of k) π hα
    rw [hπ0 β, hu_eq (coordSection hL β) α β (.of k) p hα hβ, coordSection_val,
      L_M.transition_self β (.of k) _ hβ, mul_one] at hev
    have huF : IsUnit (π ((F_M_entire snf α).toPolyannulus (symmBox q hq0 hq1 (Module.finrank ℚ F) N))) :=
      ((isHomogeneousCoords_pow arc eA snf N (by omega) (.of k) π).landsIn_iff_isUnit α).mp hα
    have hu_l : IsUnit (u_lift (α, β) (.of k) p) :=
      hu_frame.2 (α, β) (.of k) p (landsIn_inf.mpr ⟨hα, hβ⟩)
    exact (huF.mul hu_l).ne_zero hev.symm
  intro N hN
  by_cases h2 : 2 ≤ N
  · exact hge2 N h2
  · have hle : symmBox q hq0 hq1 (Module.finrank ℚ F) N ≤ symmBox q hq0 hq1 (Module.finrank ℚ F) 2 :=
      boxRadii_le_boxRadii (fun _ ↦ Int.ofNat_le.mpr (by omega)) (fun _ ↦ Int.neg_le_neg (Int.ofNat_le.mpr (by omega)))
    have heq : (fun α : Fin snf.M → RMLevelIndex P e (r * r * n) ↦
        (ev_F₂ arc eA snf (Φ (coordSection hL α))).toPolyannulus (symmBox q hq0 hq1 (Module.finrank ℚ F) N)) =
        (Polyannulus.restrict (K := snf.F₂) hle).toRingHom ∘
          (fun α ↦ (ev_F₂ arc eA snf (Φ (coordSection hL α))).toPolyannulus
            (symmBox q hq0 hq1 (Module.finrank ℚ F) 2)) :=
      funext fun α ↦ Polyannulus.ext fun _ ↦ rfl
    rw [heq, Set.range_comp, ← Ideal.map_span, hge2 2 le_rfl, Ideal.map_top]

lemma cross_mul_of_isTranslationLift
    (hL : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).IsLinearSystem)
    (x₀ : Fin (Module.finrank ℚ F) → snf.F₂ˣ)
    {Φ : Module.End snf.F₂ (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)}
    (hΦ : IsTranslationLift ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M)
      (snf.u_F₂ x₀ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom) Φ)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)
    (α : Fin snf.M → RMLevelIndex P e (r * r * n)) :
    ev_F₂ arc eA snf (Φ s) * EntireLaurent.translate x₀ (F_M_entire snf α) =
      ev_F₂ arc eA snf (Φ (coordSection hL α)) * EntireLaurent.translate x₀ (ev_F₂ arc eA snf s) := by
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let r2 := symmBox q hq0 hq1 (Module.finrank ℚ F) 2
  refine EntireLaurent.toPolyannulus_injective r2 ?_
  obtain ⟨K, h2K, hsc⟩ := exists_symmBox_scaleUnits_le hq0 hq1 2 x₀
  let rK := symmBox q hq0 hq1 (Module.finrank ℚ F) K
  let tr := (Polyannulus.translate x₀ r2).toRingHom.comp (Polyannulus.restrict (K := snf.F₂) hsc).toRingHom
  have htr_el (f : EntireLaurent snf.F₂ (Module.finrank ℚ F)) :
      (EntireLaurent.translate x₀ f).toPolyannulus r2 = tr (f.toPolyannulus rK) := Polyannulus.ext fun _ ↦ rfl
  rw [map_mul, map_mul, htr_el, htr_el]
  refine Polyannulus.restrict_injective (symmBox_unit_le hq0 hq1 (Module.finrank ℚ F) 2) ?_
  rw [← sub_eq_zero, ← map_sub]
  let ϖ₂ : snf.F₂ := algebraMap F₁ snf.F₂ w.ϖ_F₁
  have hϖ₂0 : 0 < ‖ϖ₂‖ := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ0
  have hϖ₂1 : ‖ϖ₂‖ < 1 := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ1
  refine polyannulus_eq_zero_of_eval_unit_seq_zero ϖ₂ hϖ₂0 hϖ₂1 _ fun m ↦ ?_
  rw [Polyannulus.eval_restrict, map_sub, sub_eq_zero]
  let y := fun k ↦ unitSeq ϖ₂ hϖ₂0 hϖ₂1 (m k)
  have hy_norm : ∀ k, ‖(y k : snf.F₂)‖ = 1 := fun k ↦ norm_unitSeq ϖ₂ hϖ₂0 hϖ₂1 (m k)
  have hr2 : PolyannulusRadii.unit (Module.finrank ℚ F) ≤ r2 := symmBox_unit_le hq0 hq1 _ 2
  have hy2 : ∀ k, r2.ρ k ≤ ‖(y k : snf.F₂)‖ ∧ ‖(y k : snf.F₂)‖ ≤ r2.R k :=
    fun k ↦ ⟨(hr2 k).1.trans (hy_norm k).ge, (hy_norm k).le.trans (hr2 k).2⟩
  have hyK : ∀ k, rK.ρ k ≤ ‖((y * x₀) k : snf.F₂)‖ ∧ ‖((y * x₀) k : snf.F₂)‖ ≤ rK.R k := fun k ↦ by
    have hsc' := hsc k
    simp only [PolyannulusRadii.scaleUnits, PolyannulusRadii.scale] at hsc'
    rw [Pi.mul_apply, Units.val_mul, norm_mul, hy_norm k, one_mul]
    exact ⟨hsc'.1.trans ((mul_le_mul_of_nonneg_left ((hy2 k).1.trans_eq (hy_norm k)) (norm_nonneg _)).trans_eq (mul_one _)),
      ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left ((hy_norm k).symm.trans_le (hy2 k).2) (norm_nonneg _))).trans hsc'.2⟩
  have hy_sc : ∀ k, (r2.scaleUnits x₀).ρ k ≤ ‖((y * x₀) k : snf.F₂)‖ ∧
      ‖((y * x₀) k : snf.F₂)‖ ≤ (r2.scaleUnits x₀).R k := fun k ↦ by
    simp only [PolyannulusRadii.scaleUnits, PolyannulusRadii.scale, Pi.mul_apply, Units.val_mul,
      norm_mul, hy_norm k, one_mul]
    exact ⟨(mul_le_mul_of_nonneg_left ((hy2 k).1.trans_eq (hy_norm k)) (norm_nonneg _)).trans_eq (mul_one _),
      (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left ((hy_norm k).symm.trans_le (hy2 k).2) (norm_nonneg _))⟩
  let ψ₂ := (Polyannulus.eval (K := snf.F₂) (L := snf.F₂) r2 y hy2).toRingHom
  let ψK := (Polyannulus.eval (K := snf.F₂) (L := snf.F₂) rK (y * x₀) hyK).toRingHom
  have hψ_tr : ψ₂.comp tr = ψK := RingHom.ext fun f ↦
    (eval_translate_polyannulus r2 x₀ y hy2 hy_sc (Polyannulus.restrict (K := snf.F₂) hsc f)).trans
      (Polyannulus.eval_restrict hsc _ _ _)
  have hcomp_tr : ∀ g : Polyannulus snf.F₂ (Module.finrank ℚ F) rK, ψ₂ (tr g) = ψK g :=
    fun g ↦ congrFun (congrArg DFunLike.coe hψ_tr) g
  change ψ₂ (_ * tr _) = ψ₂ (_ * tr _)
  rw [map_mul, map_mul, hcomp_tr, hcomp_tr]
  let L_M := (X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M
  let z₀ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂) :=
    snf.u_F₂ x₀ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
  let p₂ : Spec (CommRingCat.of snf.F₂) ⟶ (X.fiber (arcBaseMapF₁ arc E' snf.F₂)).left :=
    Spec.map (CommRingCat.ofHom ψ₂) ≫ (uSymmF₂ arc eA snf 2 (by omega)).left
  have hpK : Spec.map (CommRingCat.ofHom ψK) ≫ (uSymmF₂ arc eA snf K (by omega)).left =
      p₂ ≫ (New.translation z₀).left := by
    rw [← hψ_tr, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom ψ₂) ≫ ·) (uSymmF₂_translate arc eA snf x₀ 2 K le_rfl h2K hsc)
  obtain ⟨u_lift, _, hu_eq⟩ := hΦ
  obtain ⟨i₀, hi₀⟩ := L_M.exists_landsIn p₂
  rw [ev_F₂_spec arc eA snf 2 le_rfl (Φ s) i₀ (.of snf.F₂) ψ₂ hi₀,
    ev_F₂_spec arc eA snf 2 le_rfl (Φ (coordSection hL α)) i₀ (.of snf.F₂) ψ₂ hi₀]
  by_cases hα_tr : LandsIn (p₂ ≫ (New.translation z₀).left) (L_M.opens α)
  · have hα_K : LandsIn (Spec.map (CommRingCat.ofHom ψK) ≫ (uSymmF₂ arc eA snf K (by omega)).left) (L_M.opens α) := by
      rwa [hpK]
    rw [ev_F₂_spec arc eA snf K h2K s α (.of snf.F₂) ψK hα_K,
      hu_eq s i₀ α (.of snf.F₂) p₂ hi₀ hα_tr,
      hu_eq (coordSection hL α) i₀ α (.of snf.F₂) p₂ hi₀ hα_tr,
      coordSection_val, L_M.transition_self α (.of snf.F₂) _ hα_tr, hpK]
    ring
  · have hα_K : ¬ LandsIn (Spec.map (CommRingCat.ofHom ψK) ≫ (uSymmF₂ arc eA snf K (by omega)).left) (L_M.opens α) := by
      rwa [hpK]
    have hF0 : ψK ((F_M_entire snf α).toPolyannulus rK) = 0 := by
      have hnu : ¬ IsUnit (ψK ((F_M_entire snf α).toPolyannulus rK)) :=
        fun hu ↦ hα_K (((isHomogeneousCoords_pow arc eA snf K (by omega) (.of snf.F₂) ψK).landsIn_iff_isUnit α).mpr hu)
      exact not_ne_iff.mp fun hne ↦ hnu hne.isUnit
    obtain ⟨j₀, hj₀⟩ := L_M.exists_landsIn (p₂ ≫ (New.translation z₀).left)
    have hj₀_K : LandsIn (Spec.map (CommRingCat.ofHom ψK) ≫ (uSymmF₂ arc eA snf K (by omega)).left) (L_M.opens j₀) := by
      rwa [hpK]
    have hcoK := isHomogeneousCoords_pow arc eA snf K (by omega) (.of snf.F₂) ψK
    have htrK := hcoK.transition_mul_eq ((hcoK.landsIn_iff_isUnit j₀).mp hj₀_K) α
    rw [hF0, hpK] at htrK
    have huj₀ : IsUnit (ψK ((F_M_entire snf j₀).toPolyannulus rK)) := (hcoK.landsIn_iff_isUnit j₀).mp hj₀_K
    have htrans0 : L_M.transition j₀ α (.of snf.F₂) (p₂ ≫ (New.translation z₀).left) = 0 :=
      (mul_eq_zero.mp htrK).resolve_right huj₀.ne_zero
    rw [hu_eq (coordSection hL α) i₀ j₀ (.of snf.F₂) p₂ hi₀ hj₀, coordSection_val, htrans0, hF0]
    simp

omit [IsMonHom eA.hom] in
private lemma exists_F_M_entire_ne_zero : ∃ α₀, F_M_entire snf α₀ ≠ 0 := by
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  by_contra! hzero
  have hbot : Ideal.span (Set.range fun α : Fin snf.M → RMLevelIndex P e (r * r * n) ↦
      (F_M_entire snf α).toPolyannulus (symmBox q hq0 hq1 (Module.finrank ℚ F) 1)) = ⊥ :=
    Ideal.span_eq_bot.mpr fun _ ⟨α, hα⟩ ↦ by dsimp only at hα; rw [← hα, hzero α, map_zero]
  have h1 := hF_M_span snf 1 le_rfl
  dsimp only at h1
  rw [hbot] at h1
  have hc0 := congrArg (fun p : Polyannulus snf.F₂ (Module.finrank ℚ F) _ ↦ p.coeff 0)
    (Ideal.mem_bot.mp (h1 ▸ Submodule.mem_top) : (1 : Polyannulus snf.F₂ (Module.finrank ℚ F) _) = 0)
  change (if (0 : Fin (Module.finrank ℚ F) → ℤ) = 0 then (1 : snf.F₂) else 0) = 0 at hc0
  simp at hc0

lemma ev_F₂_apply_of_isTranslationLift
    (hL : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).IsLinearSystem)
    (x₀ : Fin (Module.finrank ℚ F) → snf.F₂ˣ)
    {Φ : Module.End snf.F₂ (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)}
    (hΦ : IsTranslationLift ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M)
      (snf.u_F₂ x₀ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom) Φ) :
    ∃ (χ' : Fin (Module.finrank ℚ F) → ℤ) (c' : snf.F₂ˣ),
      (∀ s, ev_F₂ arc eA snf (Φ s) = thetaTranslate x₀ χ' c' (ev_F₂ arc eA snf s)) ∧
      (∀ y : snf.u_F₂.ker, evalChar χ' y.1 = evalChar ((a_M snf).φ y) x₀) := by
  let ϖ₂ : snf.F₂ := algebraMap F₁ snf.F₂ w.ϖ_F₁
  have hϖ₂0 : 0 < ‖ϖ₂‖ := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ0
  have hϖ₂1 : ‖ϖ₂‖ < 1 := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ1
  let F_op (α : Fin snf.M → RMLevelIndex P e (r * r * n)) := ev_F₂ arc eA snf (Φ (coordSection hL α))
  have hF_op_mem (α) : F_op α ∈ ThetaSpace (a_M snf) := ev_F₂_mem_thetaSpace arc eA snf _
  have hcross (α₁ α₂) : F_op α₁ * EntireLaurent.translate x₀ (F_M_entire snf α₂) =
      F_op α₂ * EntireLaurent.translate x₀ (F_M_entire snf α₁) := by
    have hc := cross_mul_of_isTranslationLift arc eA snf hL x₀ hΦ (coordSection hL α₂) α₁
    rw [ev_F₂_coordSection arc eA snf hL α₂] at hc
    exact hc.symm
  have hq_eq : ‖ϖ₂‖ ^ (1 / (w.m_rat : ℝ)) = ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)) := by
    simp [ϖ₂, snf.hF₂_algMap_norm]
  have hbox (N : ℕ) : symmBox (‖ϖ₂‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ₂0 _)
      (Real.rpow_lt_one hϖ₂0.le hϖ₂1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N =
      symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N := by
    simp only [symmBox, boxRadii, hq_eq]
  obtain ⟨χ', c', h_op, h_aut⟩ := exists_thetaTranslate_of_cross_mul ϖ₂ hϖ₂0 hϖ₂1 w.hm_rat (a_M snf)
    (fun N hN ↦ by rw [hbox N]; exact hF_M_span snf N hN)
    (F_M_mem_thetaSpace snf) x₀
    (fun N hN ↦ by rw [hbox N]; exact isSpan_ev_F₂_of_isTranslationLift arc eA snf hL x₀ hΦ N hN)
    hF_op_mem hcross
  refine ⟨χ', c', fun s ↦ ?_, h_aut⟩
  obtain ⟨α₀, hα₀⟩ := exists_F_M_entire_ne_zero arc eA snf
  have htr_nz : EntireLaurent.translate x₀ (F_M_entire snf α₀) ≠ 0 := by
    intro h0; exact hα₀ ((EntireLaurent.translate x₀).injective (h0.trans (map_zero _).symm))
  have : IsDomain (EntireLaurent snf.F₂ (Module.finrank ℚ F)) := isDomain_entireLaurent
  have hc := cross_mul_of_isTranslationLift arc eA snf hL x₀ hΦ s α₀
  rw [show ev_F₂ arc eA snf (Φ (coordSection hL α₀)) = thetaTranslate x₀ χ' c' (F_M_entire snf α₀) from h_op α₀] at hc
  have hsw : thetaTranslate x₀ χ' c' (F_M_entire snf α₀) * EntireLaurent.translate x₀ (ev_F₂ arc eA snf s) =
      thetaTranslate x₀ χ' c' (ev_F₂ arc eA snf s) * EntireLaurent.translate x₀ (F_M_entire snf α₀) := by
    simp only [thetaTranslate]; ring
  exact mul_right_cancel₀ htr_nz (hc.trans hsw)

omit [IsMonHom eA.hom] in
private lemma evalChar_kerEquiv (χ : Fin (Module.finrank ℚ F) → ℤ) (y₁ : w.u_F₁.ker) :
    Units.map (algebraMap F₁ snf.F₂).toMonoidHom (evalChar χ y₁.1) = evalChar χ (kerEquiv snf y₁).1 := by
  ext
  change algebraMap F₁ snf.F₂ (evalChar χ y₁.1).val =
    (evalChar χ (torusMap (algebraMap F₁ snf.F₂) (Module.finrank ℚ F) y₁.1)).val
  unfold evalChar AlgebraicGeometry.Degeneration.torusMap
  rw [Units.coe_prod, Units.coe_prod, map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]; rfl

omit [IsMonHom eA.hom] in
private lemma chi_eq_of_evalChar_snf {χ'₀ χ'₁ : Fin (Module.finrank ℚ F) → ℤ}
    (h0 : ∀ y : snf.u_F₂.ker, evalChar χ'₀ y.1 = evalChar χ'₁ y.1) : χ'₀ = χ'₁ := by
  refine sub_eq_zero.mp (evalChar_eq_one_imp_zero (w := w) (χ'₀ - χ'₁) fun y₁ ↦ ?_)
  apply Units.map_injective (algebraMap F₁ snf.F₂).injective
  rw [map_one, evalChar_kerEquiv, evalChar_sub, h0 (kerEquiv snf y₁), mul_inv_cancel]

theorem commutator_scalar_of_char_eq
    (x₁ x₂ : Fin (Module.finrank ℚ F) → snf.F₂ˣ)
    (χ'₁ χ'₂ : Fin (Module.finrank ℚ F) → ℤ)
    (hchar₁ : ∀ y : snf.u_F₂.ker, evalChar χ'₁ y.1 = evalChar ((a_M snf).φ y) x₁)
    (hchar₂ : ∀ y : snf.u_F₂.ker, evalChar χ'₂ y.1 = evalChar ((a_M snf).φ y) x₂)
    {Φ₁ Φ₂ : Module.End snf.F₂ (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)}
    (hΦ₁ : IsTranslationLift ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M)
      (snf.u_F₂ x₁ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom) Φ₁)
    (hΦ₂ : IsTranslationLift ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M)
      (snf.u_F₂ x₂ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom) Φ₂) :
    Φ₁ * Φ₂ = (((evalChar χ'₂ x₁ * (evalChar χ'₁ x₂)⁻¹ : snf.F₂ˣ) : snf.F₂)) • (Φ₂ * Φ₁) := by
  let bF₂ := arcBaseMapF₁ arc E' snf.F₂
  let L_M := (X.N_U.pull (X.toFamily bF₂).left).pow snf.M
  have hL : L_M.IsLinearSystem := isLinearSystem_pow arc eA snf
  let z₁ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ :=
    snf.u_F₂ x₁ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
  let z₂ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ :=
    snf.u_F₂ x₂ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
  have : IsMonHom (fiberGrpIso arc eA (F₁ := snf.F₂)).hom := isMonHom_fiberGrpIso arc eA
  have hz_eq : z₁ + z₂ = z₂ + z₁ := by
    rw [fiber_add_of_isMonHom bF₂ _ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom (𝟙_ _) (snf.u_F₂ x₁) (snf.u_F₂ x₂),
      fiber_add_of_isMonHom bF₂ _ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom (𝟙_ _) (snf.u_F₂ x₂) (snf.u_F₂ x₁),
      ← map_mul snf.u_F₂, ← map_mul snf.u_F₂, mul_comm x₁ x₂]
  have h12 : IsTranslationLift L_M (z₁ + z₂) (Φ₁ * Φ₂) := hΦ₁.mul hΦ₂
  have h21 : IsTranslationLift L_M (z₁ + z₂) (Φ₂ * Φ₁) := hz_eq ▸ (hΦ₂.mul hΦ₁)
  obtain ⟨c, hc⟩ := IsSectionLift.exists_eq_smul (hasConstFunctions_fiberF₂ arc eA snf) h12 h21
  obtain ⟨ψ₁, c'₁, hΦ₁_ev, hψ₁⟩ := ev_F₂_apply_of_isTranslationLift arc eA snf hL x₁ hΦ₁
  obtain ⟨ψ₂, c'₂, hΦ₂_ev, hψ₂⟩ := ev_F₂_apply_of_isTranslationLift arc eA snf hL x₂ hΦ₂
  have hψ₁_eq : ψ₁ = χ'₁ := chi_eq_of_evalChar_snf arc eA snf fun y ↦ (hψ₁ y).trans (hchar₁ y).symm
  have hψ₂_eq : ψ₂ = χ'₂ := chi_eq_of_evalChar_snf arc eA snf fun y ↦ (hψ₂ y).trans (hchar₂ y).symm
  subst hψ₁_eq hψ₂_eq
  obtain ⟨α₀, hα₀⟩ := exists_F_M_entire_ne_zero arc eA snf
  have hev_eq : c • ev_F₂ arc eA snf ((Φ₂ * Φ₁) (coordSection hL α₀)) =
      (evalChar ψ₂ x₁ * (evalChar ψ₁ x₂)⁻¹ : snf.F₂ˣ).val •
        ev_F₂ arc eA snf ((Φ₂ * Φ₁) (coordSection hL α₀)) := by
    have h1 := congrArg (ev_F₂ arc eA snf) (hc (coordSection hL α₀))
    rw [map_smul] at h1
    change ev_F₂ arc eA snf (Φ₁ (Φ₂ (coordSection hL α₀))) = _ at h1
    rw [hΦ₁_ev, hΦ₂_ev, ev_F₂_coordSection arc eA snf hL α₀, thetaTranslate_commutator] at h1
    rw [show thetaTranslate x₂ ψ₂ c'₂ (thetaTranslate x₁ ψ₁ c'₁ (F_M_entire snf α₀)) =
        ev_F₂ arc eA snf ((Φ₂ * Φ₁) (coordSection hL α₀)) from by
      change _ = ev_F₂ arc eA snf (Φ₂ (Φ₁ (coordSection hL α₀)))
      rw [hΦ₂_ev, hΦ₁_ev, ev_F₂_coordSection arc eA snf hL α₀]] at h1; exact h1.symm
  have h21_nz : ev_F₂ arc eA snf ((Φ₂ * Φ₁) (coordSection hL α₀)) ≠ 0 := by
    change ev_F₂ arc eA snf (Φ₂ (Φ₁ (coordSection hL α₀))) ≠ 0
    rw [hΦ₂_ev, hΦ₁_ev, ev_F₂_coordSection arc eA snf hL α₀, thetaTranslate_comp]
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, (F_M_entire snf α₀).coeff m₀ ≠ 0 := by
      by_contra! hm; exact hα₀ (EntireLaurent.ext hm)
    intro h0
    have h0m := congrArg (fun f : EntireLaurent snf.F₂ (Module.finrank ℚ F) ↦ f.coeff (m₀ + (ψ₂ + ψ₁))) h0
    rw [thetaTranslate_coeff_add] at h0m
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hm₀ h0m
  have hc_eq : c = (evalChar ψ₂ x₁ * (evalChar ψ₁ x₂)⁻¹ : snf.F₂ˣ).val := by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, (ev_F₂ arc eA snf ((Φ₂ * Φ₁) (coordSection hL α₀))).coeff m₀ ≠ 0 := by
      by_contra! hm; exact h21_nz (EntireLaurent.ext hm)
    have hc_m := congrArg (fun f : EntireLaurent snf.F₂ (Module.finrank ℚ F) ↦ f.coeff m₀) hev_eq
    rw [EntireLaurent.smul_coeff, EntireLaurent.smul_coeff] at hc_m
    exact mul_right_cancel₀ hm₀ hc_m
  exact LinearMap.ext fun s ↦ (hc s).trans (by rw [hc_eq]; rfl)

theorem commute_of_pairing_eq
    (x₁ x₂ : Fin (Module.finrank ℚ F) → snf.F₂ˣ)
    (χ₁ χ₂ : Fin (Module.finrank ℚ F) → ℤ)
    (hcompat₁ : ∀ y : w.u_F₁.ker, evalChar (w.a.φ y) x₁ =
      Units.map (algebraMap F₁ snf.F₂).toMonoidHom (evalChar χ₁ y.1))
    (hcompat₂ : ∀ y : w.u_F₁.ker, evalChar (w.a.φ y) x₂ =
      Units.map (algebraMap F₁ snf.F₂).toMonoidHom (evalChar χ₂ y.1))
    (h_pair : evalChar χ₂ x₁ = evalChar χ₁ x₂)
    {Φ₁ Φ₂ : Module.End snf.F₂ (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)}
    (hΦ₁ : IsTranslationLift ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M)
      (snf.u_F₂ x₁ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom) Φ₁)
    (hΦ₂ : IsTranslationLift ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M)
      (snf.u_F₂ x₂ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom) Φ₂) :
    Φ₁ * Φ₂ = Φ₂ * Φ₁ := by
  have hchar (x₀ : Fin (Module.finrank ℚ F) → snf.F₂ˣ) (χ₀ : Fin (Module.finrank ℚ F) → ℤ)
      (hcomp : ∀ y : w.u_F₁.ker, evalChar (w.a.φ y) x₀ =
        Units.map (algebraMap F₁ snf.F₂).toMonoidHom (evalChar χ₀ y.1)) :
      ∀ y : snf.u_F₂.ker, evalChar ((snf.M : ℤ) • χ₀) y.1 = evalChar ((a_M snf).φ y) x₀ := fun y ↦ by
    let y₁ := (kerEquiv snf).symm y
    have hy : (kerEquiv snf y₁).1 = y.1 := congrArg Subtype.val ((kerEquiv snf).apply_symm_apply y)
    rw [evalChar_zsmul, ← hy, ← evalChar_kerEquiv, ← hcomp y₁, ← evalChar_zsmul, ← a_M_φ snf y]
  rw [commutator_scalar_of_char_eq arc eA snf x₁ x₂ ((snf.M : ℤ) • χ₁) ((snf.M : ℤ) • χ₂)
      (hchar x₁ χ₁ hcompat₁) (hchar x₂ χ₂ hcompat₂) hΦ₁ hΦ₂,
    evalChar_zsmul, evalChar_zsmul, h_pair, mul_inv_cancel, Units.val_one, one_smul]

end Operators
end Lib.HilbertModularForms.Geometry.Engine
