module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAddAux
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.MaximalAffineSubgroup
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAlg
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.Image
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GeometricallyIntegral
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Case 2 of Brion's Lemma 4.3.1 (`NewtonSlopeAdd`)

Constructs the leading rational map `D(H_lead) ⊆ 𝔾_a ⟶ U ⊆ G` from `newton_slope_case2_substLead`
and `newton_slope_case2_nonconst`, proves additivity on `mulDomain 𝔾_a D(H_lead)` via
`substBiv_order_and_lead`, extends it to `𝔾_a ⟶ G` via `exists_grpHom_extending_open`, and extracts
a positive-dimensional smooth geometrically connected affine closed subgroup of `G`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma laurentSubst_congr {K E : Type} [Field K] [Field E] [Algebra K E] {φ₁ φ₂ : PowerSeries E} (h : φ₁ = φ₂)
    (h1 : φ₁.constantCoeff = 0) (h1ne : φ₁ ≠ 0) (h2 : φ₂.constantCoeff = 0) (h2ne : φ₂ ≠ 0) :
    laurentSubst K E φ₁ h1 h1ne = laurentSubst K E φ₂ h2 h2ne := by subst h; rfl

/-- **Case 2 of Brion's Lemma 4.3.1 (homomorphism extraction):**
Given the Case 2 Newton slope condition (`newton_slope_case2_substLead` + `newton_slope_case2_nonconst`)
for the bivariate perturbation `Φ_loc : R_U →ₐ[K] Localization.Away h` representing `γ((1 + a)t) · γ(t)⁻¹`,
the leading rational map `D(H_lead) ⊆ 𝔾_a ⟶ U ⊆ G` extends to a nontrivial homomorphism `𝔾_a ⟶ G`. -/
theorem exists_ga_hom_of_newtonSlopeCase2 {K : Type} [Field K] [IsAlgClosed K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] [IsCommMonObj G] [IsSeparated G.hom]
    {R_U : Type} [CommRing R_U] [Algebra K R_U] (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) [Mono ι_U]
    {M : ℕ} (y : Fin M → R_U) (hy_gen : Algebra.adjoin K (Set.range y) = ⊤)
    (γ : (Spec (CommRingCat.of (LaurentSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (h : BivBounded K) (hh0 : h.1.constantCoeff = 1) (q : Fin M → BivBounded K) (hq0 : ∀ j, (q j).1.constantCoeff = 0)
    (e : Fin M → ℕ) (Φ_loc : R_U →ₐ[K] Localization.Away h)
    (hΦ_y : ∀ j : Fin M, Φ_loc (y j) = algebraMap (BivBounded K) (Localization.Away h) (q j) * (IsLocalization.Away.invSelf h) ^ (e j))
    (hΦ_mul : ∀ {E : Type} [Field E] [Algebra K E] (φ₁ ξ : PowerSeries E)
      (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0) (hξ0 : ξ.constantCoeff = 0)
      (hφ₂_ne : φ₁ * (1 + ξ) ≠ 0) (hh_ne : substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 h ≠ 0),
      let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
      (Spec.map (CommRingCat.ofHom (S_away.comp Φ_loc).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom (laurentSubst K E (φ₁ * (1 + ξ)) (by simp [hφ₁0]) hφ₂_ne).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ γ) *
        ((Spec.map (CommRingCat.ofHom (laurentSubst K E φ₁ hφ₁0 hφ₁_ne).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ γ)⁻¹)
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {j₀ : Fin M}
    (hle : ∀ j : Fin M, e j • gaussVal h.1 ((r : ℚ) / s) ≤ gaussVal (q j).1 ((r : ℚ) / s))
    (heq : gaussVal (q j₀).1 ((r : ℚ) / s) = e j₀ • gaussVal h.1 ((r : ℚ) / s)) (hqj₀ : (q j₀).1 ≠ 0)
    (hstrict : ∀ j : Fin M, ∀ w' : ℚ, (r : ℚ) / s < w' → e j • gaussVal h.1 w' < gaussVal (q j).1 w') :
    ∃ φbar : (TauCeti.AdditiveGroup.groupScheme K).X ⟶ G, IsMonHom φbar ∧ φbar ≠ toUnit (TauCeti.AdditiveGroup.groupScheme K).X ≫ η[G] := by
  let H_Ga := (TauCeti.AdditiveGroup.groupScheme K).X
  have : Smooth H_Ga.hom := ga_smooth K; have : GeometricallyConnected H_Ga.hom := ga_geometricallyConnected K
  let d_h := (substLead r s hr hs h).order; let H_lead := weightPoly h r s d_h
  let Q_lead j := weightPoly (q j) r s ((e j : ℤ) * d_h)
  obtain ⟨_, hH_ne, _, _, _, _⟩ := newton_slope_case2_substLead h hh0 q hq0 e hr hs hle heq hqj₀
  obtain ⟨_, hQ_nonconst⟩ := newton_slope_case2_nonconst h hh0 q hq0 e hr hs hle heq hqj₀ hstrict
  obtain ⟨ψ_lead, hψ_y⟩ := exists_leadAlgHom_of_case2 y hy_gen h hh0 q hq0 e Φ_loc hΦ_y hr hs hle heq hqj₀
  let W := gaBasicOpen K H_lead; have hW : Nonempty W := gaBasicOpen_nonempty hH_ne
  let ψ_over : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead)))) ⟶ (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) :=
    @Over.homMk _ _ _ (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead))))) ((Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)))
      (Spec.map (CommRingCat.ofHom (ψ_lead : R_U →+* Localization.Away H_lead))) (Spec.map_algHom_comp_map_algebraMap ψ_lead)
  let φ : Over.mk (W.ι ≫ H_Ga.hom) ⟶ G := (gaBasicOpenIso K H_lead).hom ≫ ψ_over ≫ ι_U
  have hadd : mulDomainMul H_Ga W ≫ φ = (mulDomainFst H_Ga W ≫ φ) * (mulDomainSnd H_Ga W ≫ φ) := by
    let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂
    let c₁ : E := algebraMap A₂ E (MvPolynomial.X 0); let c₂ : E := algebraMap A₂ E (MvPolynomial.X 1)
    have hc₁ := mvPoly_eval_ne_zero hH_ne (MvPolynomial.X 0) (MvPolynomial.aeval ![Polynomial.X, 0]) (by simp)
    have hc₂ := mvPoly_eval_ne_zero hH_ne (MvPolynomial.X 1) (MvPolynomial.aeval ![0, Polynomial.X]) (by simp)
    have hc₁₂ : H_lead.eval₂ (algebraMap K E) (c₁ + c₂) ≠ 0 := by
      simpa [c₁, c₂, ← map_add] using mvPoly_eval_ne_zero hH_ne (MvPolynomial.X 0 + MvPolynomial.X 1) (MvPolynomial.aeval ![Polynomial.X, 0]) (by simp)
    let p₁ := gaPointOfEval H_lead c₁ (IsUnit.mk0 _ hc₁); let p₂ := gaPointOfEval H_lead c₂ (IsUnit.mk0 _ hc₂)
    let p₁₂ := gaPointOfEval H_lead (c₁ + c₂) (IsUnit.mk0 _ hc₁₂); let Ω := mulDomain H_Ga W; let p_Ω := gaGenericPair H_lead hc₁ hc₂ hc₁₂
    have : Smooth (H_Ga ⊗ H_Ga).hom := by rw [Over.tensorObj_hom]; infer_instance
    have : GeometricallyConnected (H_Ga ⊗ H_Ga).hom := by rw [Over.tensorObj_hom]; exact GeometricallyConnected.comp _ _
    have : IsIntegral (H_Ga ⊗ H_Ga).left := GeometricallyIntegral.isIntegral_of_subsingleton (H_Ga ⊗ H_Ga).hom
    have : IsReduced (Over.mk (Ω.ι ≫ (H_Ga ⊗ H_Ga).hom)).left := isReduced_of_isOpenImmersion Ω.ι
    have : IsDominant p_Ω.left := gaGenericPair_isDominant H_lead hc₁ hc₂ hc₁₂
    ext1; refine ext_of_isDominant_of_isSeparated G.hom (by rw [Over.w, Over.w]) p_Ω.left ?_
    rw [← Over.comp_left, ← Over.comp_left]; congr 1
    have hp_lift : p_Ω ≫ openι Ω = lift (p₁ ≫ openι W) (p₂ ≫ openι W) := gaGenericPair_comp_openι H_lead
    have hp1 : p_Ω ≫ mulDomainFst H_Ga W = p₁ := by
      rw [← cancel_mono (openι W), Category.assoc, show mulDomainFst H_Ga W ≫ openι W = openι Ω ≫ fst H_Ga H_Ga by
        ext1; exact IsOpenImmersion.lift_fac W.ι _ _, ← Category.assoc, hp_lift, lift_fst]
    have hp2 : p_Ω ≫ mulDomainSnd H_Ga W = p₂ := by
      rw [← cancel_mono (openι W), Category.assoc, show mulDomainSnd H_Ga W ≫ openι W = openι Ω ≫ snd H_Ga H_Ga by
        ext1; exact IsOpenImmersion.lift_fac W.ι _ _, ← Category.assoc, hp_lift, lift_snd]
    have hp12 : p_Ω ≫ mulDomainMul H_Ga W = p₁₂ := by
      rw [← cancel_mono (openι W), Category.assoc, show mulDomainMul H_Ga W ≫ openι W = openι Ω ≫ μ[H_Ga] by
        ext1; exact IsOpenImmersion.lift_fac W.ι _ _, ← Category.assoc, hp_lift]
      change (p₁ ≫ openι W) * (p₂ ≫ openι W) = p₁₂ ≫ openι W
      rw [gaPointOfEval_comp_openι, gaPointOfEval_comp_openι, gaPointOfEval_comp_openι, ← map_mul, ← ofAdd_add]
    rw [← Category.assoc, hp12, MonObj.comp_mul]; simp_rw [← Category.assoc, hp1, hp2]
    let asSpec {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
        (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)) ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) :=
      (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of K))
    let π₀ := asSpec (constantCoeffAlgHom K E); let j_PS := asSpec (ofPowerSeriesAlgHom K E)
    have mkExt (c_val : E) (hc_val : H_lead.eval₂ (algebraMap K E) c_val ≠ 0) (v₁ b₁ : PowerSeries E) :
        ∃ P : (Spec (CommRingCat.of (PowerSeries E))).asOver (Spec (CommRingCat.of K)) ⟶ G,
          π₀ ≫ P = gaPointOfEval H_lead c_val (IsUnit.mk0 _ hc_val) ≫ φ ∧
          ∀ hφ₁0 hφ₁_ne (hξ0 : (PowerSeries.X ^ r * (PowerSeries.C c_val + PowerSeries.X * b₁)).constantCoeff = 0) hφ₂_ne, j_PS ≫ P =
            (asSpec (laurentSubst K E ((PowerSeries.X ^ s * (1 + PowerSeries.X * v₁)) *
              (1 + PowerSeries.X ^ r * (PowerSeries.C c_val + PowerSeries.X * b₁))) (by simp [hφ₁0]) hφ₂_ne) ≫ γ) *
            (asSpec (laurentSubst K E (PowerSeries.X ^ s * (1 + PowerSeries.X * v₁)) hφ₁0 hφ₁_ne) ≫ γ)⁻¹ := by
      obtain ⟨hh_ne, hz⟩ := substBiv_ratio_of_case2 y h hh0 q hq0 e Φ_loc hΦ_y hr hs hle heq hqj₀ c_val v₁ b₁ hc_val
      let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
      let hu_c : IsUnit (Polynomial.aeval c_val H_lead) := IsUnit.mk0 _ (by simpa [Polynomial.aeval_def] using hc_val)
      let g₀ := (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead hu_c).comp ψ_lead
      have hz' (j : Fin M) : ∃ z : PowerSeries E, HahnSeries.ofPowerSeries ℤ E z = (S_away.comp Φ_loc) (y j) ∧ z.constantCoeff = g₀ (y j) := by
        obtain ⟨z, hzf, hzc⟩ := hz j; refine ⟨z, hzf, hzc.trans ?_⟩
        change _ = IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead hu_c (ψ_lead (y j))
        rw [hψ_y j, map_mul, map_pow, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, away_lift_invSelf hu_c, inv_pow, div_eq_mul_inv]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def]; rfl
      obtain ⟨Ψ, hΨ_j, hΨ_π⟩ := lift_ofPowerSeries_of_adjoin hy_gen (S_away.comp Φ_loc) g₀ hz'
      refine ⟨asSpec Ψ ≫ ι_U, ?_, fun hφ₁0 hφ₁_ne hξ0 hφ₂_ne ↦ ?_⟩
      · rw [← Category.assoc]; dsimp only [φ]
        rw [← Category.assoc, gaPointOfEval_comp_gaBasicOpenIso, ← Category.assoc]; congr 1
        ext1; change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; exact congrArg AlgHom.toRingHom hΨ_π
      · rw [← Category.assoc, show j_PS ≫ asSpec Ψ = asSpec (S_away.comp Φ_loc) by
          ext1; change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2; exact congrArg AlgHom.toRingHom hΨ_j]
        exact hΦ_mul _ _ hφ₁0 hφ₁_ne hξ0 hφ₂_ne hh_ne
    let v₂ := PowerSeries.C c₁ * PowerSeries.X ^ (r - 1); let b₁₂ := PowerSeries.C (c₁ * c₂) * PowerSeries.X ^ (r - 1)
    obtain ⟨P₁, hP₁π, hP₁j⟩ := mkExt c₁ hc₁ 0 0; obtain ⟨P₂, hP₂π, hP₂j⟩ := mkExt c₂ hc₂ v₂ 0
    obtain ⟨P₁₂, hP₁₂π, hP₁₂j⟩ := mkExt (c₁ + c₂) hc₁₂ 0 b₁₂
    have hφ12_eq : PowerSeries.X ^ s * (1 + PowerSeries.X * (0 : PowerSeries E)) *
        (1 + PowerSeries.X ^ r * (PowerSeries.C c₁ + PowerSeries.X * 0)) = PowerSeries.X ^ s * (1 + PowerSeries.X * v₂) := by
      have hXr : PowerSeries.X * (PowerSeries.C c₁ * PowerSeries.X ^ (r - 1)) = PowerSeries.X ^ r * PowerSeries.C c₁ := by
        rw [← _root_.mul_assoc, _root_.mul_comm PowerSeries.X (PowerSeries.C c₁), _root_.mul_assoc, ← pow_succ', Nat.sub_add_cancel hr, _root_.mul_comm]
      simp [v₂, hXr]
    have hφ212_eq : (PowerSeries.X ^ s * (1 + PowerSeries.X * v₂)) * (1 + PowerSeries.X ^ r * (PowerSeries.C c₂ + PowerSeries.X * 0)) =
        (PowerSeries.X ^ s * (1 + PowerSeries.X * 0)) * (1 + PowerSeries.X ^ r * (PowerSeries.C (c₁ + c₂) + PowerSeries.X * b₁₂)) := by
      rw [← hφ12_eq, _root_.mul_assoc]; congr 1; simp only [map_add, map_mul, mul_zero, b₁₂]
      have hX2r : PowerSeries.X ^ r * (PowerSeries.X * (PowerSeries.C c₁ * PowerSeries.C c₂ * PowerSeries.X ^ (r - 1))) =
          (PowerSeries.X ^ r * PowerSeries.C c₁) * (PowerSeries.X ^ r * PowerSeries.C c₂) := by
        calc PowerSeries.X ^ r * (PowerSeries.X * (PowerSeries.C c₁ * PowerSeries.C c₂ * PowerSeries.X ^ (r - 1)))
            = PowerSeries.X ^ r * ((PowerSeries.X * PowerSeries.X ^ (r - 1)) * (PowerSeries.C c₁ * PowerSeries.C c₂)) := by ring
          _ = PowerSeries.X ^ r * (PowerSeries.X ^ r * (PowerSeries.C c₁ * PowerSeries.C c₂)) := by rw [← pow_succ', Nat.sub_add_cancel hr]
          _ = _ := by ring
      linear_combination -hX2r
    have hPS_ne (f : PowerSeries E) (hne : f ≠ 0) (ξ : PowerSeries E) (hξ : ξ.constantCoeff = 0) : f * (1 + ξ) ≠ 0 :=
      mul_ne_zero hne fun h0 ↦ (one_ne_zero : (1 : E) ≠ 0) (by simpa [hξ] using congrArg PowerSeries.constantCoeff h0)
    have h0_pow {m : ℕ} (hm : 0 < m) (u : PowerSeries E) : (PowerSeries.X ^ m * u).constantCoeff = 0 := by simp [hm.ne']
    have hφ₁_ne : PowerSeries.X ^ s * (1 + PowerSeries.X * (0 : PowerSeries E)) ≠ 0 := by simp
    have hφ₂_ne : PowerSeries.X ^ s * (1 + PowerSeries.X * v₂) ≠ 0 := by rw [← hφ12_eq]; exact hPS_ne _ hφ₁_ne _ (h0_pow hr _)
    have hP_eq : P₂ * P₁ = P₁₂ := by
      have : AlgebraicGeometry.IsReduced ((Spec (CommRingCat.of (PowerSeries E))).asOver (Spec (CommRingCat.of K))).left :=
        inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (PowerSeries E))))
      have : IsDominant j_PS.left := ⟨RingHom.denseRange_comap_of_injective _ HahnSeries.ofPowerSeries_injective⟩
      ext1; refine ext_of_isDominant_of_isSeparated G.hom (by rw [Over.w, Over.w]) j_PS.left ?_
      rw [← Over.comp_left, ← Over.comp_left]; congr 1
      rw [MonObj.comp_mul, hP₁j (h0_pow hs _) hφ₁_ne (h0_pow hr _) (hPS_ne _ hφ₁_ne _ (h0_pow hr _)),
        hP₂j (h0_pow hs _) hφ₂_ne (h0_pow hr _) (hPS_ne _ hφ₂_ne _ (h0_pow hr _)),
        hP₁₂j (h0_pow hs _) hφ₁_ne (h0_pow hr _) (hPS_ne _ hφ₁_ne _ (h0_pow hr _))]
      rw [show laurentSubst K E (PowerSeries.X ^ s * (1 + PowerSeries.X * v₂)) (h0_pow hs _) hφ₂_ne =
            laurentSubst K E _ (by simp [h0_pow hs _]) (hPS_ne _ hφ₁_ne _ (h0_pow hr _)) from laurentSubst_congr hφ12_eq.symm _ _ _ _,
        show laurentSubst K E ((PowerSeries.X ^ s * (1 + PowerSeries.X * v₂)) * (1 + PowerSeries.X ^ r * (PowerSeries.C c₂ + PowerSeries.X * 0)))
            (by simp [h0_pow hs _]) (hPS_ne _ hφ₂_ne _ (h0_pow hr _)) =
            laurentSubst K E _ (by simp [h0_pow hs _]) (hPS_ne _ hφ₁_ne _ (h0_pow hr _)) from laurentSubst_congr hφ212_eq _ _ _ _,
        _root_.mul_assoc, inv_mul_cancel_left]
    have hπ := congrArg (π₀ ≫ ·) hP_eq
    rw [MonObj.comp_mul, hP₁π, hP₂π, hP₁₂π, _root_.mul_comm (p₂ ≫ φ)] at hπ; exact hπ.symm
  have hnonconst : ∃ x y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk (W.ι ≫ H_Ga.hom), x ≫ φ ≠ y ≫ φ := by
    let eUnit : 𝟙_ (Over (Spec (CommRingCat.of K))) ≅ (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) :=
      Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K))
        rw [show algebraMap K K = RingHom.id K from rfl, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
    obtain ⟨α, hα⟩ := (Set.infinite_univ.sdiff H_lead.roots.toFinset.finite_toSet).nonempty
    have hα0 : H_lead.eval α ≠ 0 := fun h0 ↦ hα.2 (by simpa using (Polynomial.mem_roots hH_ne).mpr h0)
    let c := (Q_lead j₀).eval α / (H_lead.eval α) ^ (e j₀)
    have hne : (Q_lead j₀ - Polynomial.C c * H_lead ^ (e j₀)) ≠ 0 := sub_ne_zero.mpr (hQ_nonconst c)
    obtain ⟨β, hβ⟩ := (Set.infinite_univ.sdiff (H_lead.roots.toFinset ∪ (Q_lead j₀ - Polynomial.C c * H_lead ^ (e j₀)).roots.toFinset).finite_toSet).nonempty
    have hβ0 : H_lead.eval β ≠ 0 := fun h0 ↦ hβ.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ (by simpa using (Polynomial.mem_roots hH_ne).mpr h0)))
    have hβ_ne : (Q_lead j₀).eval β / (H_lead.eval β) ^ (e j₀) ≠ c := fun heq_c ↦ hβ.2 <|
      Finset.mem_coe.mpr <| Finset.mem_union_right _ <| by simpa [Polynomial.mem_roots hne, sub_eq_zero] using (div_eq_iff (pow_ne_zero _ hβ0)).mp heq_c
    let hu (t : K) (ht : H_lead.eval t ≠ 0) : IsUnit (Polynomial.aeval t H_lead) := IsUnit.mk0 _ (by simpa [Polynomial.aeval_def] using ht)
    refine ⟨eUnit.hom ≫ gaPointOfEval H_lead α (hu α hα0), eUnit.hom ≫ gaPointOfEval H_lead β (hu β hβ0), fun hxy ↦ hβ_ne ?_⟩
    have hxy' : gaPointOfEval H_lead α (hu α hα0) ≫ φ = gaPointOfEval H_lead β (hu β hβ0) ≫ φ := by rw [← cancel_epi eUnit.hom]; simpa [Category.assoc] using hxy
    let evOver (t : K) (ht : H_lead.eval t ≠ 0) :
        (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶ (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) :=
      (Spec.map (CommRingCat.ofHom ((IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead (hu t ht)).comp ψ_lead).toRingHom)).asOver (Spec (CommRingCat.of K))
    have hspec : evOver α hα0 = evOver β hβ0 := by
      rw [← cancel_mono ι_U]; dsimp only [φ] at hxy'
      have hcomp (t : K) (ht : H_lead.eval t ≠ 0) :
          gaPointOfEval H_lead t (hu t ht) ≫ (gaBasicOpenIso K H_lead).hom ≫ ψ_over ≫ ι_U = evOver t ht ≫ ι_U := by
        rw [← Category.assoc, gaPointOfEval_comp_gaBasicOpenIso, ← Category.assoc]; congr 1
        ext1; change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
      rw [← hcomp α hα0, ← hcomp β hβ0]; exact hxy'
    have hring : ((IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead (hu α hα0)).comp ψ_lead).toRingHom =
        ((IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead (hu β hβ0)).comp ψ_lead).toRingHom :=
      CommRingCat.hom_ext_iff.mp <| Quiver.Hom.op_inj <| Scheme.Spec.map_injective (congrArg Over.Hom.left hspec)
    have hev (t : K) (ht : H_lead.eval t ≠ 0) :
        (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead (hu t ht)) (ψ_lead (y j₀)) = (Q_lead j₀).eval t / (H_lead.eval t) ^ (e j₀) := by
      rw [hψ_y j₀, map_mul, map_pow, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, away_lift_invSelf (hu t ht), inv_pow, div_eq_mul_inv]
      change (Polynomial.aeval t) (Q_lead j₀) * ((Polynomial.aeval t) H_lead ^ e j₀)⁻¹ = (Q_lead j₀).eval t * (H_lead.eval t ^ e j₀)⁻¹
      simp only [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
    have hval := RingHom.congr_fun hring (y j₀)
    change (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead (hu α hα0)) (ψ_lead (y j₀)) =
      (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead (hu β hβ0)) (ψ_lead (y j₀)) at hval
    rw [hev α hα0, hev β hβ0] at hval; exact hval.symm
  obtain ⟨⟨φbar, ⟨hmon, hext⟩, _⟩, hnt⟩ := exists_grpHom_extending_open W hW φ hadd
  exact ⟨φbar, hmon, hnt hnonconst φbar hext⟩

/-- **Subgroup extraction from a nontrivial homomorphism `𝔾_a ⟶ G`:**
Given a nontrivial homomorphism `φbar : (TauCeti.AdditiveGroup.groupScheme K).X ⟶ G`, its
scheme-theoretic image is a positive-dimensional smooth geometrically connected affine closed
subgroup of `G`. -/
theorem exists_affine_closedSubgroup_of_ga_hom {K : Type} [Field K] [IsAlgClosed K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] [IsCommMonObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (φbar : (TauCeti.AdditiveGroup.groupScheme K).X ⟶ G) [IsMonHom φbar]
    (hnt : φbar ≠ toUnit (TauCeti.AdditiveGroup.groupScheme K).X ≫ η[G]) :
    ∃ (L : Over (Spec (CommRingCat.of K))) (_ : GrpObj L) (_ : IsCommMonObj L)
      (_ : IsAffine L.left) (_ : Smooth L.hom) (_ : GeometricallyConnected L.hom)
      (_ : LocallyOfFiniteType L.hom) (i : L ⟶ G),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < topologicalKrullDim L.left := by
  let H_Ga := (TauCeti.AdditiveGroup.groupScheme K).X
  have : Smooth H_Ga.hom := ga_smooth K; have : GeometricallyConnected H_Ga.hom := ga_geometricallyConnected K
  have : IsAffine H_Ga.left := TauCeti.AdditiveGroup.isAffine_groupScheme K
  have : QuasiCompact φbar.left := @QuasiCompact.of_comp _ _ _ φbar.left G.hom (by rw [Over.w]; infer_instance) _
  let _ : GrpObj φbar.imageOver := Over.Hom.grpObjImageOver φbar
  let _ : GrpObj (Over.mk φbar.imageOver.hom) := Over.Hom.grpObjImageOver φbar
  have : IsMonHom φbar.imageιOver := Over.Hom.isMonHom_imageιOver φbar
  have : IsMonHom φbar.toImageOver := Over.Hom.isMonHom_toImageOver φbar
  have : Mono φbar.imageιOver := Over.mono_of_mono_left φbar.imageιOver
  have : IsCommMonObj φbar.imageOver := TauCeti.isCommMonObj_of_mono φbar.imageιOver
  have : GeometricallyIntegral (φbar.left ≫ G.hom) := by rw [Over.w φbar]; exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral H_Ga.hom
  have hgi : GeometricallyIntegral φbar.imageOver.hom := by rw [Over.Hom.imageOver_hom]; exact φbar.left.geometricallyIntegral_imageι_comp G.hom
  have : GeometricallyConnected φbar.imageOver.hom := ⟨fun L _ b Z fst snd h ↦
    have : IsIntegral (pullback φbar.imageOver.hom b) := pullback_of_geometrically hgi.geometrically_isIntegral L b
    have : IsIntegral Z := IsIntegral.of_isIso h.isoPullback.inv; inferInstance⟩
  have : LocallyOfFiniteType φbar.imageOver.hom := by rw [Over.Hom.imageOver_hom]; exact locallyOfFiniteType_comp _ _
  have : Smooth φbar.imageOver.hom := smooth_of_grpObj φbar.imageOver.hom
  have : IsAffine φbar.imageOver.left := isAffine_imageOver_of_isAffine φbar
  have : IsIntegral φbar.imageOver.left := GeometricallyIntegral.isIntegral_of_subsingleton φbar.imageOver.hom
  have hpos : 0 < topologicalKrullDim φbar.imageOver.left := by
    have hnn : 0 ≤ topologicalKrullDim φbar.imageOver.left := by
      have : Nonempty φbar.imageOver.left := inferInstance
      have hnb : topologicalKrullDim φbar.imageOver.left ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr
        ⟨⟨closure {Classical.arbitrary _}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      cases h : topologicalKrullDim φbar.imageOver.left with
      | bot => exact absurd h hnb
      | coe n => cases n with | top => exact le_top | coe n => exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le n))
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hsub := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp h0.symm
    have : IsClosedImmersion η[φbar.imageOver].left := isClosedImmersion_of_comp_eq_id φbar.imageOver.hom _ (Over.w η[φbar.imageOver])
    have : Surjective η[φbar.imageOver].left :=
      ⟨fun x ↦ ⟨(eqToIso (Over.tensorUnit_left : (𝟙_ (Over (Spec (CommRingCat.of K)))).left = Spec (CommRingCat.of K))).inv (IsLocalRing.closedPoint K), Subsingleton.elim _ x⟩⟩
    have : IsIso η[φbar.imageOver].left := isIso_of_isClosedImmersion_of_surjective _
    have : IsIso η[φbar.imageOver] := Over.isIso_of_isIso_left _
    exact hnt <| calc φbar = φbar.toImageOver ≫ φbar.imageιOver := (Over.Hom.toImageOver_imageιOver φbar).symm
      _ = (φbar.toImageOver ≫ inv η[φbar.imageOver]) ≫ (η[φbar.imageOver] ≫ φbar.imageιOver) := by rw [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = toUnit H_Ga ≫ η[G] := by rw [toUnit_unique (φbar.toImageOver ≫ inv η[φbar.imageOver]) (toUnit H_Ga), IsMonHom.one_hom]
  exact ⟨φbar.imageOver, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, φbar.imageιOver, ‹_›, inferInstance, hpos⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
