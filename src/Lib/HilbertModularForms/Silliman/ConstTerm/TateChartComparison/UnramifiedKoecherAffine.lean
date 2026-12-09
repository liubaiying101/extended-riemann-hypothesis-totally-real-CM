module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConstAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaBaseO
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedBirationalData
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith

/-!
# Affine Pullback Tensor Structure & Monic Bounds on `unramifiedCurve U c`

1. `unramifiedToUab_comp_hom`, `liftComplexPtBir`, and `liftComplexPtBir_unique`: unique canonical
   `ℂ`-point lift of `(U.G.X c).ηU τ` to `unramifiedCurve U c` over `Spec.map φO` on `{H_bir ≠ 0}`.
2. `analyticAt_ofSection_Uab` & `analyticAt_unramified_tensorProd_eval`: analyticity on
   `W ×_{Spec OGlob} Spec OUnr` via `pullbackSpecIso` and `holomorphicAt_rmLevelClosure_point`.
3. `exists_local_monic_bound_unramified` & `analyticAt_ofSection_unramified_bir`: Cauchy monic
   polynomial bound near any `z₀ ∈ halfSpaceSet F` and local analyticity on `B.W_ab`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section BirationalPointLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma unramifiedToUab_comp_hom (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    unramifiedToUab U c ≫ (U.G.X c).U_ab.ι ≫ (U.G.C c).scheme.hom =
      unramifiedToBase U c ≫ unramifiedBaseMap U := by
  let X := U.G.X c; let C_aug := U.G.C_aug c; let C0 := U.G.C0_aug c; let hA3 := U.G.hA3 c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have h_ab_base : rmAugNullMapToC0 X C0 ≫ C0.scheme.hom = X.U_ab.ι ≫ (U.G.C c).scheme.hom := by
    rw [← Over.w (C0.proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]
    exact rmAugNullMap_snd X
  have hp_base : finiteToAbelianOfRmMinCompactAug X C_aug hA3 ≫ X.U_ab.ι ≫
      (U.G.C c).scheme.hom =
      (augMinCompactOpen X C_aug).ι ≫ rmMinCompactAugBase X C_aug := by
    rw [← h_ab_base, ← Category.assoc, finiteToAbelianOfRmMinCompactAug_comp, Category.assoc]
  rw [show unramifiedToUab U c =
      unramifiedToOpen U c ≫ finiteToAbelianOfRmMinCompactAug X C_aug hA3 from rfl,
    Category.assoc, hp_base]
  exact pullback.condition

/-- Unique `ℂ`-point lift of `(U.G.X c).ηU τ` to `unramifiedCurve U c` over `Spec.map φO`
whenever `B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0`. -/
def liftComplexPtBir (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) (τ : HilbertHalfSpace F)
    (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0) :
    Spec (.of ℂ) ⟶ unramifiedCurve U c :=
  let X := U.G.X c; let C_aug := U.G.C_aug c; let hA3 := U.G.hA3 c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let p_aug := finiteToAbelianOfRmMinCompactAug X C_aug hA3
  let p_W := p_aug.resLE B.W_ab (p_aug ⁻¹ᵁ B.W_ab) le_rfl
  let : IsIso p_W := B.hW_ab_iso
  let η_W : Spec (.of ℂ) ⟶ B.W_ab.toScheme := IsOpenImmersion.lift B.W_ab.ι (X.ηU τ)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨⟨X.ηU τ x, B.hH_lands τ hτ (Set.mem_univ x)⟩, rfl⟩)
  let q_aug : Spec (.of ℂ) ⟶ (augMinCompactOpen X C_aug).toScheme :=
    η_W ≫ inv p_W ≫ (p_aug ⁻¹ᵁ B.W_ab).ι
  pullback.lift q_aug (Spec.map (CommRingCat.ofHom φO)) (by
    have hq_ab : q_aug ≫ p_aug = X.ηU τ := by
      dsimp only [q_aug]
      rw [Category.assoc, Category.assoc, ← Scheme.Hom.resLE_comp_ι p_aug le_rfl,
        ← Category.assoc (inv p_W), IsIso.inv_hom_id, Category.id_comp]
      exact IsOpenImmersion.lift_fac _ _ _
    have h_ab_base : rmAugNullMapToC0 X (U.G.C0_aug c) ≫ (U.G.C0_aug c).scheme.hom =
        X.U_ab.ι ≫ (U.G.C c).scheme.hom := by
      rw [← Over.w ((U.G.C0_aug c).proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]
      exact rmAugNullMap_snd X
    have hp_base : p_aug ≫ X.U_ab.ι ≫ (U.G.C c).scheme.hom =
        (augMinCompactOpen X C_aug).ι ≫ rmMinCompactAugBase X C_aug := by
      rw [← h_ab_base, ← Category.assoc, finiteToAbelianOfRmMinCompactAug_comp, Category.assoc]
    calc q_aug ≫ (augMinCompactOpen X C_aug).ι ≫ rmMinCompactAugBase X C_aug
        = q_aug ≫ p_aug ≫ X.U_ab.ι ≫ (U.G.C c).scheme.hom := by rw [← hp_base, Category.assoc]
      _ = X.ηU τ ≫ X.U_ab.ι ≫ (U.G.C c).scheme.hom := by rw [← Category.assoc, hq_ab]
      _ = Spec.map (CommRingCat.ofHom U.G.ιO) := by
            rw [← Category.assoc, X.ηU_eq, ((U.G.C c).point τ).w]; rfl
      _ = Spec.map (CommRingCat.ofHom φO) ≫ unramifiedBaseMap U := by
            rw [unramifiedBaseMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφO])

lemma liftComplexPtBir_comp_uab (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) (τ : HilbertHalfSpace F)
    (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0) :
    liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToUab U c = (U.G.X c).ηU τ := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let p_aug := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
  let p_W := p_aug.resLE B.W_ab (p_aug ⁻¹ᵁ B.W_ab) le_rfl
  let : IsIso p_W := B.hW_ab_iso
  rw [show unramifiedToUab U c = unramifiedToOpen U c ≫ p_aug from rfl, ← Category.assoc,
    show liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToOpen U c = _ from pullback.lift_fst _ _ _]
  rw [Category.assoc, Category.assoc, ← Scheme.Hom.resLE_comp_ι p_aug le_rfl,
    ← Category.assoc (inv p_W), IsIso.inv_hom_id, Category.id_comp]
  exact IsOpenImmersion.lift_fac _ _ _

lemma liftComplexPtBir_comp_base (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) (τ : HilbertHalfSpace F)
    (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0) :
    liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToBase U c =
      Spec.map (CommRingCat.ofHom φO) :=
  pullback.lift_snd _ _ _

theorem liftComplexPtBir_unique (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) {τ : HilbertHalfSpace F}
    (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0)
    (q : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    (hq_ab : q ≫ unramifiedToUab U c = (U.G.X c).ηU τ)
    (hq_base : q ≫ unramifiedToBase U c = Spec.map (CommRingCat.ofHom φO)) :
    q = liftComplexPtBir U c B φO hφO τ hτ := by
  let X := U.G.X c; let C_aug := U.G.C_aug c; let hA3 := U.G.hA3 c
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let p_aug := finiteToAbelianOfRmMinCompactAug X C_aug hA3
  let p_W := p_aug.resLE B.W_ab (p_aug ⁻¹ᵁ B.W_ab) le_rfl
  let : IsIso p_W := B.hW_ab_iso
  let q' := liftComplexPtBir U c B φO hφO τ hτ
  have hmem (r : Spec (.of ℂ) ⟶ unramifiedCurve U c) (hr : r ≫ unramifiedToUab U c = X.ηU τ) :
      Set.range (r ≫ unramifiedToOpen U c) ⊆ Set.range (p_aug ⁻¹ᵁ B.W_ab).ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨(r ≫ unramifiedToOpen U c) x, ?_⟩, rfl⟩
    change p_aug ((r ≫ unramifiedToOpen U c) x) ∈ B.W_ab
    have hcomp : (r ≫ unramifiedToOpen U c) ≫ p_aug = X.ηU τ := hr
    rw [← Scheme.Hom.comp_apply, hcomp]
    exact B.hH_lands τ hτ (Set.mem_univ x)
  let lq := IsOpenImmersion.lift (p_aug ⁻¹ᵁ B.W_ab).ι (q ≫ unramifiedToOpen U c) (hmem q hq_ab)
  let lq' := IsOpenImmersion.lift (p_aug ⁻¹ᵁ B.W_ab).ι (q' ≫ unramifiedToOpen U c)
    (hmem q' (liftComplexPtBir_comp_uab U c B φO hφO τ hτ))
  have hlq_eq : lq = lq' := by
    rw [← cancel_mono p_W, ← cancel_mono B.W_ab.ι]
    calc lq ≫ p_W ≫ B.W_ab.ι = (lq ≫ (p_aug ⁻¹ᵁ B.W_ab).ι) ≫ p_aug := by
            rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
      _ = (q ≫ unramifiedToOpen U c) ≫ p_aug := by rw [IsOpenImmersion.lift_fac]
      _ = X.ηU τ := hq_ab
      _ = (q' ≫ unramifiedToOpen U c) ≫ p_aug :=
            (liftComplexPtBir_comp_uab U c B φO hφO τ hτ).symm
      _ = (lq' ≫ (p_aug ⁻¹ᵁ B.W_ab).ι) ≫ p_aug := by rw [IsOpenImmersion.lift_fac]
      _ = lq' ≫ p_W ≫ B.W_ab.ι := by rw [Scheme.Hom.resLE_comp_ι, Category.assoc]
  apply pullback.hom_ext
  · have hq1 : q ≫ unramifiedToOpen U c = lq ≫ (p_aug ⁻¹ᵁ B.W_ab).ι :=
      (IsOpenImmersion.lift_fac (p_aug ⁻¹ᵁ B.W_ab).ι (q ≫ unramifiedToOpen U c) (hmem q hq_ab)).symm
    have hq2 : q' ≫ unramifiedToOpen U c = lq' ≫ (p_aug ⁻¹ᵁ B.W_ab).ι :=
      (IsOpenImmersion.lift_fac (p_aug ⁻¹ᵁ B.W_ab).ι (q' ≫ unramifiedToOpen U c)
        (hmem q' (liftComplexPtBir_comp_uab U c B φO hφO τ hτ))).symm
    exact hq1.trans ((congrArg (· ≫ (p_aug ⁻¹ᵁ B.W_ab).ι) hlq_eq).trans hq2.symm)
  · exact hq_base.trans (liftComplexPtBir_comp_base U c B φO hφO τ hτ).symm

end BirationalPointLift

section AffinePullbackAnalyticity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma cauchy_monic_root_norm_le (Q : Polynomial ℂ) (hQ : Q.Monic) (u : ℂ)
    (hu : Q.eval u = 0) :
    ‖u‖ ≤ 1 + ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖ := by
  by_cases h1 : ‖u‖ ≤ 1
  · exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  push Not at h1
  have hdeg : 0 < Q.natDegree := by
    by_contra hd0
    have hd : Q.natDegree = 0 := by omega
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ hd
    rw [hQ1, Polynomial.eval_one] at hu
    exact one_ne_zero hu
  have hsum : u ^ Q.natDegree + ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * u ^ k = 0 := by
    have hev := Polynomial.eval_eq_sum_range (p := Q) u
    rw [Finset.sum_range_succ, hQ.coeff_natDegree, one_mul, add_comm] at hev
    exact hev.symm.trans hu
  have hnorm_eq : ‖u‖ ^ Q.natDegree = ‖∑ k ∈ Finset.range Q.natDegree, Q.coeff k * u ^ k‖ := by
    have heq : u ^ Q.natDegree = -(∑ k ∈ Finset.range Q.natDegree, Q.coeff k * u ^ k) :=
      eq_neg_of_add_eq_zero_left hsum
    rw [← norm_pow, heq, norm_neg]
  have hle_sum : ‖u‖ ^ Q.natDegree ≤
      (∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖) * ‖u‖ ^ (Q.natDegree - 1) := by
    rw [hnorm_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, norm_pow]
    have hkle : k ≤ Q.natDegree - 1 := by
      have := Finset.mem_range.mp hk; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hkle) (norm_nonneg _)
  have hpow_pos : 0 < ‖u‖ ^ (Q.natDegree - 1) := pow_pos (lt_trans zero_lt_one h1) _
  have hsplit : ‖u‖ ^ Q.natDegree = ‖u‖ * ‖u‖ ^ (Q.natDegree - 1) := by
    conv_lhs => rw [show Q.natDegree = Q.natDegree - 1 + 1 by omega, pow_succ']
  rw [hsplit] at hle_sum
  exact ((mul_le_mul_iff_left₀ hpow_pos).mp hle_sum).trans (by linarith)

lemma analyticAt_ofSection_Uab (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {W : (U.G.X c).U_ab.toScheme.Opens} {z₀ : InfinitePlace F → ℂ}
    (hz₀ : z₀ ∈ halfSpaceSet F)
    (hz₀W : (U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) (closedPoint ℂ) ∈ W)
    (a : Γ((U.G.X c).U_ab.toScheme, W)) :
    (∀ᶠ z in 𝓝 z₀,
        New.LandsIn ((U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) W) ∧
      AnalyticAt ℂ (fun z ↦ ofSection a (.of ℂ)
        ((U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)))) z₀ := by
  let X := U.G.X c
  let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let hC_hol : New.HolomorphicAt (fun z : InfinitePlace F → ℂ ↦ ((U.G.C c).point (hτ z)).left) z₀ :=
    holomorphicAt_rmLevelClosure_point (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) U.G.ιO (U.G.C c) hz₀
  let W_C : (U.G.C c).scheme.left.Opens := (W.ι ≫ X.U_ab.ι).opensRange
  have hx₀W_C : New.LandsIn ((U.G.C c).point (hτ z₀)).left W_C := by
    have h1 : New.LandsIn (X.ηU (hτ z₀) ≫ X.U_ab.ι) W_C := fun x _ ↦ by
      change (X.ηU (hτ z₀) ≫ X.U_ab.ι) x ∈ W_C
      rw [Scheme.Hom.comp_apply, Subsingleton.elim x (closedPoint ℂ)]
      exact ⟨⟨X.ηU (hτ z₀) (closedPoint ℂ), hz₀W⟩, rfl⟩
    rwa [X.ηU_eq] at h1
  have hnear_W : ∀ᶠ z in 𝓝 z₀, New.LandsIn (X.ηU (hτ z)) W := by
    filter_upwards [(hC_hol (New.PointFn.isRegularOn_ofSection (0 : Γ((U.G.C c).scheme.left, W_C)))
      hx₀W_C).1] with z hz x _
    obtain ⟨y, hy⟩ := hz (Set.mem_univ x)
    have hy' : X.U_ab.ι (W.ι y) = X.U_ab.ι (X.ηU (hτ z) x) := by
      rw [← Scheme.Hom.comp_apply W.ι X.U_ab.ι y, ← Scheme.Hom.comp_apply (X.ηU (hτ z)) X.U_ab.ι x,
        X.ηU_eq]; exact hy
    change X.ηU (hτ z) x ∈ W
    rw [← X.U_ab.ι.isOpenEmbedding.injective hy']; exact y.2
  refine ⟨hnear_W, ?_⟩
  let e_iso_W := (W.ι ≫ X.U_ab.ι).isoOpensRange
  let a_C : Γ((U.G.C c).scheme.left, W_C) := W_C.topIso.hom (e_iso_W.inv.appTop (W.topIso.inv a))
  refine (hC_hol (New.PointFn.isRegularOn_ofSection a_C) hx₀W_C).2.congr ?_
  filter_upwards [hnear_W] with z hzW
  obtain ⟨tW, htW⟩ := hzW.exists_lift
  have hpt : ((U.G.C c).point (hτ z)).left = (tW ≫ e_iso_W.hom) ≫ W_C.ι := by
    rw [← X.ηU_eq, ← htW, Category.assoc, Category.assoc, ← Scheme.Hom.isoOpensRange_inv_comp,
      ← Category.assoc]
    change tW ≫ (W.ι ≫ X.U_ab.ι) = tW ≫ (e_iso_W.hom ≫ e_iso_W.inv) ≫ (W.ι ≫ X.U_ab.ι)
    rw [Iso.hom_inv_id, Category.id_comp]
  rw [hpt, New.PointFn.ofSection_topIso_hom, New.PointFn.ofSection_appTop, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← New.PointFn.ofSection_topIso_hom,
    show W.topIso.hom (W.topIso.inv a) = a from ConcreteCategory.congr_hom W.topIso.inv_hom_id a,
    htW]

def pullbackIsoLeft' {X₁ X₂ Y Z : Scheme.{0}} (e : X₁ ≅ X₂) (f₁ : X₁ ⟶ Z)
    (f₂ : X₂ ⟶ Z) (g : Y ⟶ Z) (h : e.hom ≫ f₂ = f₁) :
    pullback f₁ g ≅ pullback f₂ g where
  hom := pullback.map f₁ g f₂ g e.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, h]) (Category.comp_id _)
  inv := pullback.map f₂ g f₁ g e.inv (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← h, Iso.inv_hom_id_assoc]) (Category.comp_id _)
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

lemma module_finite_tensorProduct_baseChange {R S A B : Type*}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.Finite A B] :
    letI : Algebra (A ⊗[R] S) (B ⊗[R] S) :=
      (Algebra.TensorProduct.map (Algebra.ofId A B) (AlgHom.id R S)).toRingHom.toAlgebra
    Module.Finite (A ⊗[R] S) (B ⊗[R] S) := by
  let : Algebra (A ⊗[R] S) (B ⊗[R] S) :=
    (Algebra.TensorProduct.map (Algebra.ofId A B) (AlgHom.id R S)).toRingHom.toAlgebra
  have hsmul (a : A) (s s' : S) (b : B) :
      (a ⊗ₜ[R] s) • (b ⊗ₜ[R] s') = (a • b) ⊗ₜ[R] (s * s') := by
    change Algebra.TensorProduct.map (Algebra.ofId A B) (AlgHom.id R S) (a ⊗ₜ[R] s) *
        (b ⊗ₜ[R] s') = _
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp [Algebra.smul_def]
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := B)
  have h_span : ∀ x : B ⊗[R] S, x ∈ Submodule.span (A ⊗[R] S) ↑(t.image (· ⊗ₜ[R] (1 : S))) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b s =>
      have hb : b ∈ Submodule.span A (t : Set B) := ht.symm ▸ Submodule.mem_top
      have hsm : ((1 : A) ⊗ₜ[R] s) • (b ⊗ₜ[R] (1 : S)) = b ⊗ₜ[R] s := by
        rw [hsmul, one_smul, mul_one]
      rw [← hsm]
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ hy))) (by simp)
        (fun u v _ _ hu hv ↦ by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hu hv)
        (fun a y _ hy ↦ by
          have h1 : (a ⊗ₜ[R] (1 : S)) • (y ⊗ₜ[R] (1 : S)) = (a • y) ⊗ₜ[R] (1 : S) := by
            rw [hsmul, mul_one]
          rw [← h1]
          exact Submodule.smul_mem _ _ hy) hb
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  refine ⟨⟨t.image (· ⊗ₜ[R] (1 : S)), eq_top_iff.mpr fun x _ ↦ h_span x⟩⟩

lemma isoSpec_comp_base {R : Type} [CommRing R] {Z : Scheme.{0}} [IsAffine Z]
    (f : Z ⟶ Spec (.of R)) :
    letI : Algebra R Γ(Z, ⊤) := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    Z.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))) = f := by
  let _ : Algebra R Γ(Z, ⊤) := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
  have h1 : CommRingCat.ofHom (algebraMap R Γ(Z, ⊤)) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop := rfl
  rw [h1, Spec.map_comp, Scheme.isoSpec_hom, ← Category.assoc, ← Scheme.toSpecΓ_naturality f,
    Category.assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

lemma analyticAt_tensorProd_ofSection (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (W : (U.G.X c).U_ab.toScheme.Opens)
    {S : Type} [CommRing S] [Algebra U.G.OGlob S] (φO : S →+* ℂ)
    (hφO : φO.comp (algebraMap U.G.OGlob S) = U.G.ιO) {z₀ : InfinitePlace F → ℂ}
    (hz₀ : z₀ ∈ halfSpaceSet F)
    (hz₀W : (U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) (closedPoint ℂ) ∈ W) :
    let X := U.G.X c
    let s_W : W.toScheme ⟶ Spec (.of U.G.OGlob) := W.ι ≫ X.U_ab.ι ≫ (U.G.C c).scheme.hom
    letI : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
      (s_W.appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
    letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
    ∀ x : Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] S,
      ∃ (evalZ : (InfinitePlace F → ℂ) → ℂ),
        AnalyticAt ℂ evalZ z₀ ∧
        ∀ᶠ z in 𝓝 z₀,
          ∀ (q_W : Spec (.of ℂ) ⟶ W.toScheme)
            (hqW : q_W ≫ W.ι = X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))),
            let ψ_W : Γ(W.toScheme, ⊤) →ₐ[U.G.OGlob] ℂ :=
              { toRingHom := (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp q_W.appTop.hom
                commutes' := fun r ↦ by
                  have hcomp : q_W ≫ s_W = Spec.map (CommRingCat.ofHom U.G.ιO) := by
                    rw [show s_W = W.ι ≫ X.U_ab.ι ≫ (U.G.C c).scheme.hom from rfl,
                      ← Category.assoc, hqW, ← Category.assoc, X.ηU_eq, ((U.G.C c).point _).w]
                    rfl
                  have hnat : (Spec.map (CommRingCat.ofHom U.G.ιO)).appTop.hom
                      ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r) =
                      (Scheme.ΓSpecIso (.of ℂ)).inv.hom (U.G.ιO r) :=
                    ConcreteCategory.congr_hom
                      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom U.G.ιO)).symm r
                  have hcomp_app : q_W.appTop.hom
                      (s_W.appTop.hom ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r)) =
                      (q_W ≫ s_W).appTop.hom ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r) := rfl
                  dsimp only [RingHom.comp_apply]
                  change (Scheme.ΓSpecIso (.of ℂ)).hom.hom
                      (q_W.appTop.hom (s_W.appTop.hom ((Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom r))) =
                    U.G.ιO r
                  rw [hcomp_app, hcomp, hnat]
                  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (U.G.ιO r) }
            let φ_alg : S →ₐ[U.G.OGlob] ℂ :=
              { toRingHom := φO, commutes' := fun r ↦ RingHom.congr_fun hφO r }
            Algebra.TensorProduct.lift ψ_W φ_alg (fun _ _ ↦ Commute.all _ _) x = evalZ z := by
  intro X s_W
  let _ : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
    (s_W.appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
  let _ : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    have ha := analyticAt_ofSection_Uab U c hz₀ hz₀W (W.topIso.hom a)
    refine ⟨fun z ↦ ofSection (W.topIso.hom a) (.of ℂ)
        (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) * φO s,
      ha.2.mul analyticAt_const, ?_⟩
    filter_upwards [ha.1] with z _ q_W hq
    intro ψ_W φ_alg
    have htmul : Algebra.TensorProduct.lift ψ_W φ_alg (fun _ _ ↦ Commute.all _ _)
        (a ⊗ₜ[U.G.OGlob] s) = ψ_W a * φ_alg s := rfl
    rw [htmul]
    congr 1
    have h1 : ofSection (W.topIso.hom a) (.of ℂ) (q_W ≫ W.ι) = ofSection a (.of ℂ) q_W :=
      New.PointFn.ofSection_topIso_hom a q_W
    have h2 : ofSection a (.of ℂ) q_W = (Scheme.ΓSpecIso (.of ℂ)).hom.hom (q_W.appTop.hom a) := by
      have h_app := (New.PointFn.ofSection_appTop (p := q_W) a (.of ℂ) (𝟙 (Spec (.of ℂ)))).symm
      rw [Category.id_comp] at h_app
      rw [h_app, New.PointFn.ofSection_eq New.landsIn_top (q_W.appTop.hom a)]
      rfl
    exact ((congrArg (ofSection (W.topIso.hom a) (.of ℂ)) hq.symm).trans (h1.trans h2)).symm
  | add u v hu hv =>
    obtain ⟨f, hf, huf⟩ := hu; obtain ⟨g, hg, hvf⟩ := hv
    refine ⟨f + g, hf.add hg, ?_⟩
    filter_upwards [huf, hvf] with z hzu hzv q_W hq
    intro ψ_W φ_alg
    rw [map_add, hzu q_W hq, hzv q_W hq]; rfl

end AffinePullbackAnalyticity

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
