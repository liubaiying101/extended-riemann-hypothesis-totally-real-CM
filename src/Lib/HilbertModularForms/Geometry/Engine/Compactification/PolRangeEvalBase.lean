module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeAut
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeGlue
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSeries
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeTrans
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Symmetric-Box Localization and Affine Gluing Helpers

Provides `eq_of_localization_away` and `exists_glue_of_localization_away` for integral domains
`R`, plus `landsIn_away` and `evalBox` over `Polyannulus F₂ g (symmBox q N)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

lemma eq_of_localization_away {R : Type} [CommRing R] [IsDomain R] {κ' : Type*} (f : κ' → R)
    (hspan : Ideal.span (Set.range f) = ⊤) {s₁ s₂ : R}
    (h : ∀ α : κ', algebraMap R (Localization.Away (f α)) s₁ = algebraMap R (Localization.Away (f α)) s₂) :
    s₁ = s₂ := by
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, f α₀ ≠ 0 := by
    by_contra! h0
    have hbot : Ideal.span (Set.range f) = ⊥ := Ideal.span_eq_bot.mpr fun _ ⟨α, hα⟩ ↦ hα ▸ h0 α
    rw [hbot] at hspan
    exact one_ne_zero (α := R) (Ideal.mem_bot.mp (hspan ▸ Submodule.mem_top))
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (f α₀))
    (Localization.Away (f α₀))).mp (h α₀)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_sub, sub_eq_zero]; exact hk)).resolve_left
    (pow_ne_zero k hα₀))

private lemma ideal_span_pow_eq_top_of_span_eq_top {R : Type} [CommRing R] {κ' : Type*}
    (f : κ' → R) (hspan : Ideal.span (Set.range f) = ⊤) (K : ℕ) :
    Ideal.span (Set.range fun α ↦ f α ^ K) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪_max, h𝔪_le⟩ := Ideal.exists_le_maximal _ hne
  have hle : Ideal.span (Set.range f) ≤ 𝔪 := Ideal.span_le.mpr fun _ ⟨α, hα⟩ ↦
    hα ▸ h𝔪_max.isPrime.mem_of_pow_mem K (h𝔪_le (Ideal.subset_span ⟨α, rfl⟩))
  exact h𝔪_max.ne_top (top_le_iff.mp (hspan ▸ hle))

lemma exists_glue_of_localization_away {R : Type} [CommRing R] [IsDomain R] {κ' : Type*} [Fintype κ']
    (f : κ' → R) (hspan : Ideal.span (Set.range f) = ⊤)
    (z : ∀ α : κ', Localization.Away (f α))
    (hagree : ∀ (α β : κ') (B : Type) [CommRing B]
      (φ₁ : Localization.Away (f α) →+* B) (φ₂ : Localization.Away (f β) →+* B),
      φ₁.comp (algebraMap R (Localization.Away (f α))) =
        φ₂.comp (algebraMap R (Localization.Away (f β))) →
      φ₁ (z α) = φ₂ (z β)) :
    ∃ s : R, ∀ α : κ', algebraMap R (Localization.Away (f α)) s = z α := by
  classical
  have hf_ex (α : κ') : ∃ (a : R) (k : ℕ), z α * algebraMap R _ (f α) ^ k = algebraMap R _ a := by
    obtain ⟨⟨a, _, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (f α)) (z α)
    exact ⟨a, k, by rwa [← map_pow]⟩
  choose a_of k_of ha_of using hf_ex
  let K : ℕ := max 1 (Finset.univ.sup k_of)
  let b (α : κ') : R := if f α = 0 then 0 else a_of α * f α ^ (K - k_of α)
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, f α₀ ≠ 0 := by
    by_contra! h0
    have hbot : Ideal.span (Set.range f) = ⊥ := Ideal.span_eq_bot.mpr fun _ ⟨α, hα⟩ ↦ hα ▸ h0 α
    rw [hbot] at hspan
    exact one_ne_zero (α := R) (Ideal.mem_bot.mp (hspan ▸ Submodule.mem_top))
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  have hunit (α : κ') (hα : f α ≠ 0) : IsUnit (algebraMap R (FractionRing R) (f α)) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).mpr hα)
  let φ (α : κ') (hα : f α ≠ 0) : Localization.Away (f α) →+* FractionRing R :=
    IsLocalization.Away.lift (f α) (hunit α hα)
  have hφ_eq (α : κ') (hα : f α ≠ 0) (r : R) :
      φ α hα (algebraMap R (Localization.Away (f α)) r) = algebraMap R (FractionRing R) r :=
    IsLocalization.Away.lift_eq (f α) (hunit α hα) r
  have hφ_comp (α : κ') (hα : f α ≠ 0) :
      (φ α hα).comp (algebraMap R (Localization.Away (f α))) = algebraMap R (FractionRing R) :=
    RingHom.ext (hφ_eq α hα)
  let z_frac : FractionRing R := φ α₀ hα₀ (z α₀)
  have hz_eq (α : κ') (hα : f α ≠ 0) : φ α hα (z α) = z_frac :=
    hagree α α₀ (FractionRing R) (φ α hα) (φ α₀ hα₀) ((hφ_comp α hα).trans (hφ_comp α₀ hα₀).symm)
  have hb_frac (α : κ') :
      algebraMap R (FractionRing R) (b α) = algebraMap R (FractionRing R) (f α ^ K) * z_frac := by
    dsimp only [b]
    split_ifs with hα
    · rw [map_zero, hα, zero_pow (by omega), map_zero, zero_mul]
    · have hkK : k_of α ≤ K := (Finset.le_sup (Finset.mem_univ α)).trans (le_max_right _ _)
      have h1 := congrArg (φ α hα) (ha_of α)
      rw [map_mul, map_pow, hφ_eq α hα, hφ_eq α hα, hz_eq α hα] at h1
      rw [map_mul, ← h1, mul_assoc, ← map_pow, ← map_mul, ← pow_add, Nat.add_sub_of_le hkK, mul_comm z_frac]
  have h1_mem : (1 : R) ∈ Ideal.span (Set.range fun α ↦ f α ^ K) := by
    rw [ideal_span_pow_eq_top_of_span_eq_top f hspan K]; trivial
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1_mem
  refine ⟨∑ α : κ', c α * b α, fun α ↦ ?_⟩
  by_cases hα : f α = 0
  · obtain ⟨u, hu⟩ : IsUnit (0 : Localization.Away (f α)) := by
      rw [← map_zero (algebraMap R (Localization.Away (f α))), ← hα]
      exact IsLocalization.Away.algebraMap_isUnit (f α)
    have h01 : (0 : Localization.Away (f α)) = 1 := by rw [← u.mul_inv, hu, zero_mul]
    have : Subsingleton (Localization.Away (f α)) := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim _ _
  · have hs_frac : algebraMap R (FractionRing R) (∑ β : κ', c β * b β) = z_frac := by
      rw [map_sum]
      have hsum : (∑ β : κ', algebraMap R (FractionRing R) (c β * b β)) =
          (∑ β : κ', algebraMap R (FractionRing R) (c β * f β ^ K)) * z_frac := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_mul, hb_frac β, map_mul, mul_assoc]
      rw [hsum, ← map_sum, hc, map_one, one_mul]
    have hmul_eq : f α ^ k_of α * (∑ β : κ', c β * b β) = a_of α := hinj <| by
      have h1 := congrArg (φ α hα) (ha_of α)
      rw [map_mul, map_pow, hφ_eq α hα, hφ_eq α hα, hz_eq α hα] at h1
      rw [map_mul, hs_frac, map_pow, mul_comm, h1]
    have hu_k : IsUnit (algebraMap R (Localization.Away (f α)) (f α) ^ k_of α) :=
      (IsLocalization.Away.algebraMap_isUnit (f α)).pow _
    refine hu_k.mul_left_injective ?_
    dsimp only
    rw [mul_comm _ (algebraMap R _ (f α) ^ k_of α), ← map_pow, ← map_mul, hmul_eq, ← ha_of α, map_pow]

local instance instOverFiberMap {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {R : Type} [CommRing R]
    (b : Spec (CommRingCat.of R) ⟶ X.U_ab.toScheme) :
    ((Over.map b).obj (X.fiber b)).left.Over (Spec (CommRingCat.of R)) :=
  ⟨(X.fiber b).hom⟩

lemma symmBox_unit_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (g N : ℕ) :
    PolyannulusRadii.unit g ≤ symmBox q hq0 hq1 g N := by
  have hle : boxRadii q hq0 hq1 0 0 (fun _ ↦ le_rfl) ≤ symmBox q hq0 hq1 g N :=
    boxRadii_le_boxRadii (fun _ ↦ Int.natCast_nonneg N) (fun _ ↦ Int.neg_nonpos_of_nonneg (Int.natCast_nonneg N))
  exact fun i ↦ by simpa [PolyannulusRadii.unit, boxRadii] using hle i

lemma symmBox_polyannulus_eq_of_away
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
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
    (snf : PolRangeSNFData w) {N : ℕ} (hN : 2 ≤ N)
    {p₁ p₂ : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N)}
    (h : ∀ α : Fin snf.M → RMLevelIndex P e (r * r * n),
      algebraMap _ (Localization.Away ((F_M_entire snf α).toPolyannulus
        (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
          (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N))) p₁ =
        algebraMap _ (Localization.Away ((F_M_entire snf α).toPolyannulus
          (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
            (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N))) p₂) :
    p₁ = p₂ := by
  have : IsDomain (Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _) (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity))
      (Module.finrank ℚ F) N)) :=
    isDomain_polyannulus_of_unit_le (symmBox_unit_le (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) _ N)
  exact eq_of_localization_away _ (hF_M_span snf N (by omega)) h

section SymmBoxEval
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
  {M_tor : ℕ} {F₁ : Type}
  [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
  (snf : PolRangeSNFData w)

lemma isHomogeneousCoords_pow (N : ℕ) (hN : 1 ≤ N) (B : CommRingCat)
    (ψ : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) →+* B) :
    ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).IsHomogeneousCoords
      (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N hN).left)
      (fun γ ↦ ψ ((F_M_entire snf γ).toPolyannulus _)) := by
  have hbase := uSymmF₂_coords arc eA snf N hN B ψ
  have hpi := IsHomogeneousCoords.pi
    (N := fun _ : Fin snf.M ↦ X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left) (fun _ ↦ hbase)
  have heq_f : (fun γ : Fin snf.M → RMLevelIndex P e (r * r * n) ↦
      ∏ k : Fin snf.M, ψ ((F_base snf (γ k)).toPolyannulus _)) =
      fun γ ↦ ψ ((F_M_entire snf γ).toPolyannulus _) := funext fun γ ↦ by
    dsimp only [F_M_entire]; rw [map_prod, map_prod]
  exact (congrArg (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).IsHomogeneousCoords _)
    heq_f).mp hpi

lemma landsIn_of_isUnit_f (N : ℕ) (hN : 1 ≤ N) (B : CommRingCat)
    (ψ : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) →+* B)
    (α : Fin snf.M → RMLevelIndex P e (r * r * n)) (hu : IsUnit (ψ ((F_M_entire snf α).toPolyannulus _))) :
    LandsIn (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N hN).left)
      (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α) :=
  ((isHomogeneousCoords_pow arc eA snf N hN B ψ).landsIn_iff_isUnit α).mpr hu

lemma landsIn_away {N : ℕ} (hN : 2 ≤ N) (α : Fin snf.M → RMLevelIndex P e (r * r * n)) :
    LandsIn (Spec.map (CommRingCat.ofHom (algebraMap (Polyannulus snf.F₂ (Module.finrank ℚ F)
      (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N))
      (Localization.Away ((F_M_entire snf α).toPolyannulus (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
        (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N))))) ≫
        (uSymmF₂ arc eA snf N (by omega)).left)
      (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α) :=
  landsIn_of_isUnit_f arc eA snf N (by omega)
    (.of (Localization.Away ((F_M_entire snf α).toPolyannulus (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N))))
    _ α (IsLocalization.Away.algebraMap_isUnit _)

lemma exists_symmBox_eval_section (N : ℕ) (hN : 2 ≤ N)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂) :
    ∃ p : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N),
      ∀ (α : Fin snf.M → RMLevelIndex P e (r * r * n)) (B : CommRingCat)
        (ψ : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
          (Real.rpow_pos_of_pos w.hϖ0 _)
          (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) →+* B),
        LandsIn (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left)
          (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α) →
        ψ p = ψ ((F_M_entire snf α).toPolyannulus _) *
          s.val α B (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left) := by
  let rN := symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
    (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N
  let R_N := Polyannulus snf.F₂ (Module.finrank ℚ F) rN
  have : IsDomain R_N :=
    isDomain_polyannulus_of_unit_le (symmBox_unit_le (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) _ N)
  let fN : (Fin snf.M → RMLevelIndex P e (r * r * n)) → R_N :=
    fun α ↦ (F_M_entire snf α).toPolyannulus rN
  let pN := (uSymmF₂ arc eA snf N (by omega)).left
  let z : ∀ α, Localization.Away (fN α) := fun α ↦
    algebraMap R_N (Localization.Away (fN α)) (fN α) *
      s.val α (.of (Localization.Away (fN α)))
        (Spec.map (CommRingCat.ofHom (algebraMap R_N (Localization.Away (fN α)))) ≫ pN)
  have hagree : ∀ (α β : Fin snf.M → RMLevelIndex P e (r * r * n)) (B : Type) [CommRing B]
      (φ₁ : Localization.Away (fN α) →+* B) (φ₂ : Localization.Away (fN β) →+* B),
      φ₁.comp (algebraMap R_N (Localization.Away (fN α))) =
        φ₂.comp (algebraMap R_N (Localization.Away (fN β))) →
      φ₁ (z α) = φ₂ (z β) := by
    intro α β B _ φ₁ φ₂ hcomp
    let B' : CommRingCat := .of B
    let ψ : R_N →+* B := φ₁.comp (algebraMap R_N (Localization.Away (fN α)))
    have hLα := landsIn_of_isUnit_f arc eA snf N (by omega) B' ψ α
      ((IsLocalization.Away.algebraMap_isUnit (fN α)).map φ₁)
    have hLβ := landsIn_of_isUnit_f arc eA snf N (by omega) B' ψ β
      (by change IsUnit ((φ₁.comp _) (fN β)); rw [hcomp]; exact (IsLocalization.Away.algebraMap_isUnit (fN β)).map φ₂)
    have hregα : φ₁ (s.val α (.of (Localization.Away (fN α)))
        (Spec.map (CommRingCat.ofHom (algebraMap R_N (Localization.Away (fN α)))) ≫ pN)) =
        s.val α B' (Spec.map (CommRingCat.ofHom ψ) ≫ pN) := by
      have hr := (s.property.1.1 α) (CommRingCat.ofHom φ₁)
        (Spec.map (CommRingCat.ofHom (algebraMap R_N (Localization.Away (fN α)))) ≫ pN)
        (landsIn_away arc eA snf hN α)
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hr
      exact hr.symm
    have hregβ : φ₂ (s.val β (.of (Localization.Away (fN β)))
        (Spec.map (CommRingCat.ofHom (algebraMap R_N (Localization.Away (fN β)))) ≫ pN)) =
        s.val β B' (Spec.map (CommRingCat.ofHom ψ) ≫ pN) := by
      have hr := (s.property.1.1 β) (CommRingCat.ofHom φ₂)
        (Spec.map (CommRingCat.ofHom (algebraMap R_N (Localization.Away (fN β)))) ≫ pN)
        (landsIn_away arc eA snf hN β)
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hcomp] at hr
      exact hr.symm
    have hco := isHomogeneousCoords_pow arc eA snf N (by omega) B' ψ
    have htr := hco.transition_mul_eq ((hco.landsIn_iff_isUnit α).mp hLα) β
    have hsec := s.property.1.2 α β B' (Spec.map (CommRingCat.ofHom ψ) ≫ pN) hLα hLβ
    dsimp only [z]
    rw [map_mul, map_mul, hregα, hregβ, hsec]
    change ψ (fN α) * _ = (φ₂.comp _) (fN β) * _
    rw [← hcomp, ← mul_assoc, mul_comm (ψ (fN α)) _, htr]
  obtain ⟨p, hp⟩ := exists_glue_of_localization_away fN (hF_M_span snf N (by omega)) z hagree
  refine ⟨p, fun α B ψ hψ ↦ ?_⟩
  have hco := isHomogeneousCoords_pow arc eA snf N (by omega) B ψ
  have hu : IsUnit (ψ (fN α)) := (hco.landsIn_iff_isUnit α).mp hψ
  let φ : Localization.Away (fN α) →+* B := IsLocalization.Away.lift (fN α) hu
  have hφ_comp : φ.comp (algebraMap R_N (Localization.Away (fN α))) = ψ :=
    IsLocalization.Away.lift_comp (fN α) hu
  have hreg := (s.property.1.1 α) (CommRingCat.ofHom φ)
    (Spec.map (CommRingCat.ofHom (algebraMap R_N (Localization.Away (fN α)))) ≫ pN)
    (landsIn_away arc eA snf hN α)
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ_comp] at hreg
  have hreg' : φ (s.val α (.of (Localization.Away (fN α)))
      (Spec.map (CommRingCat.ofHom (algebraMap R_N (Localization.Away (fN α)))) ≫ pN)) =
      s.val α B (Spec.map (CommRingCat.ofHom ψ) ≫ pN) := hreg.symm
  have hφ_z := congrArg φ (hp α)
  change (φ.comp _) p = φ (z α) at hφ_z
  rw [hφ_comp] at hφ_z
  dsimp only [z] at hφ_z
  rw [map_mul, hreg'] at hφ_z
  exact hφ_z.trans (by
    change (φ.comp _) (fN α) * _ = _
    rw [hφ_comp])

noncomputable def evalBox (N : ℕ) (hN : 2 ≤ N)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂) :
    Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) :=
  (exists_symmBox_eval_section arc eA snf N hN s).choose

lemma evalBox_spec (N : ℕ) (hN : 2 ≤ N)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)
    (α : Fin snf.M → RMLevelIndex P e (r * r * n)) (B : CommRingCat)
    (ψ : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) →+* B)
    (hψ : LandsIn (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left)
      (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α)) :
    ψ (evalBox arc eA snf N hN s) = ψ ((F_M_entire snf α).toPolyannulus _) *
      s.val α B (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left) :=
  (exists_symmBox_eval_section arc eA snf N hN s).choose_spec α B ψ hψ

lemma evalBox_unique {N : ℕ} (hN : 2 ≤ N)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)
    {p : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N)}
    (hp : ∀ (α : Fin snf.M → RMLevelIndex P e (r * r * n)) (B : CommRingCat)
      (ψ : Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
        (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) →+* B),
      LandsIn (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left)
        (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α) →
      ψ p = ψ ((F_M_entire snf α).toPolyannulus _) *
        s.val α B (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left)) :
    p = evalBox arc eA snf N hN s := by
  refine symmBox_polyannulus_eq_of_away snf hN fun α ↦ ?_
  have hL := landsIn_away arc eA snf hN α
  let rN := symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
    (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N
  let A_α := Localization.Away ((F_M_entire snf α).toPolyannulus rN)
  exact (hp α (.of A_α) (algebraMap _ A_α) hL).trans
    (evalBox_spec arc eA snf N hN s α (.of A_α) (algebraMap _ A_α) hL).symm

lemma evalBox_restrict {N₁ : ℕ} (hN₁ : 2 ≤ N₁) {N₂ : ℕ} (hN₂ : 2 ≤ N₂) (h12 : N₁ ≤ N₂)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂) :
    Polyannulus.restrict (K := snf.F₂) (boxRadii_le_boxRadii
      (fun _ ↦ Int.ofNat_le.mpr h12) (fun _ ↦ Int.neg_le_neg (Int.ofNat_le.mpr h12)))
      (evalBox arc eA snf N₂ hN₂ s) = evalBox arc eA snf N₁ hN₁ s := by
  refine evalBox_unique arc eA snf hN₁ s fun α B ψ hψ ↦ ?_
  let hle : symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N₁ ≤
      symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N₂ :=
    boxRadii_le_boxRadii (fun _ ↦ Int.ofNat_le.mpr h12) (fun _ ↦ Int.neg_le_neg (Int.ofNat_le.mpr h12))
  let ψ₂ := ψ.comp (Polyannulus.restrict (K := snf.F₂) hle).toRingHom
  have hr : Spec.map (CommRingCat.ofHom ψ₂) ≫ (uSymmF₂ arc eA snf N₂ (by omega)).left =
      Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N₁ (by omega)).left := by
    dsimp only [ψ₂]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, uSymmF₂_restrict arc eA snf hN₁ hN₂ hle]
  have hL₂ : LandsIn (Spec.map (CommRingCat.ofHom ψ₂) ≫ (uSymmF₂ arc eA snf N₂ (by omega)).left)
      (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α) := by
    rwa [hr]
  have hspec := evalBox_spec arc eA snf N₂ hN₂ s α B ψ₂ hL₂
  change ψ₂ (evalBox arc eA snf N₂ hN₂ s) = _
  rw [hspec, hr]
  have hF : (Polyannulus.restrict (K := snf.F₂) hle).toRingHom ((F_M_entire snf α).toPolyannulus _) =
      (F_M_entire snf α).toPolyannulus _ := Polyannulus.ext fun _ ↦ rfl
  exact congrArg (· * _) (by
    change ψ ((Polyannulus.restrict (K := snf.F₂) hle).toRingHom ((F_M_entire snf α).toPolyannulus _)) = _
    rw [hF])

end SymmBoxEval
end Lib.HilbertModularForms.Geometry.Engine
