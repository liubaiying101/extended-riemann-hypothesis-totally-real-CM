module

public import Lib.HilbertGalois.Carayol.CarayolOrbitalTerm
public import Mathlib.Order.CompletePartialOrder
import Lib.HilbertGalois.Carayol.CarayolOrbitalSummable
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Conjugation Orbits and Orbital Unfolding on `ConjOrbit`

1. Conjugation `MulAction` of `GammaBar D τ₀ K g` on `PlusBar D τ₀ K` via `barConj`.
2. Orbit decomposition `plusBarEquivSigmaOrbit : (Σ o : ConjOrbit, GammaBar ⧸ stabilizer o.out) ≃ PlusBar`.
3. `conjOrbitFundDomain` for any subgroup `H ≤ GammaBar`: tiling integral, finite-index subgroup
   scaling, and tile-swapping to any `H`-tiling measurable set `S` in `ℍ`.
4. `petersson_trace_eq_tsum_conjOrbit`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section ConjAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Conjugation action of `GammaBar D τ₀ K g` on `PlusBar D τ₀ K`. -/
def barConj (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    (r : GammaBar D τ₀ K g) (q : PlusBar D τ₀ K) : PlusBar D τ₀ K :=
  Quotient.liftOn' r (fun γ ↦ plusConj D τ₀ K γ.1 q) fun γ₁ γ₂ h ↦ by
    rcases (QuotientGroup.leftRel_apply).mp h with ⟨u, _, hcu⟩
    have hγ₂ : γ₂.1 = γ₁.1 * ⟨centralUnit D u, centralUnit_mem_plusGroup D τ₀ u⟩ := by
      apply Subtype.ext
      exact inv_mul_eq_iff_eq_mul.mp (show γ₁.1.1⁻¹ * γ₂.1.1 = centralUnit D u from hcu)
    rw [hγ₂, plusConj_mul]; congr 1
    induction q using QuotientGroup.induction_on with | _ δ =>
    rw [plusConj_mk]; congr 1; apply Subtype.ext
    have hcomm_u : centralUnit D u * δ.1 = δ.1 * centralUnit D u := by
      apply Units.ext
      change algebraMap F D.Carrier u.1 * δ.1.1 = δ.1.1 * algebraMap F D.Carrier u.1
      exact Algebra.commutes u.1 δ.1.1
    change δ.1 = centralUnit D u * δ.1 * (centralUnit D u)⁻¹
    rw [hcomm_u, mul_assoc, mul_inv_cancel, mul_one]

@[simp]
lemma barConj_mk (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (γ : gammaStab D τ₀ K g) (q : PlusBar D τ₀ K) :
    barConj D τ₀ K g (γ : GammaBar D τ₀ K g) q = plusConj D τ₀ K γ.1 q := rfl

instance plusBarMulAction (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) : MulAction (GammaBar D τ₀ K g) (PlusBar D τ₀ K) where
  smul := barConj D τ₀ K g
  one_smul q := plusConj_one D τ₀ K q
  mul_smul r₁ r₂ q := by
    induction r₁ using QuotientGroup.induction_on with | _ γ₁ =>
    induction r₂ using QuotientGroup.induction_on with | _ γ₂ =>
    change barConj D τ₀ K g ((γ₁ * γ₂ : gammaStab D τ₀ K g) : GammaBar D τ₀ K g) q =
      barConj D τ₀ K g γ₁ (barConj D τ₀ K g γ₂ q)
    simp only [barConj_mk, Subgroup.coe_mul, plusConj_mul]

/-- Set of `GammaBar D τ₀ K g`-conjugacy classes in `PlusBar D τ₀ K`. -/
abbrev ConjOrbit (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) :=
  Quotient (MulAction.orbitRel (GammaBar D τ₀ K g) (PlusBar D τ₀ K))

/-- Map `(o, r) ↦ r • o.out` from `Σ o : ConjOrbit, GammaBar ⧸ stabilizer o.out` to `PlusBar`. -/
def sigmaOrbitToPlusBar (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic)
    (p : Σ o : ConjOrbit D τ₀ K g,
      GammaBar D τ₀ K g ⧸ MulAction.stabilizer (GammaBar D τ₀ K g) o.out) :
    PlusBar D τ₀ K :=
  ((MulAction.orbitEquivQuotientStabilizer (GammaBar D τ₀ K g) p.1.out).symm p.2).1

lemma sigmaOrbitToPlusBar_apply (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (o : ConjOrbit D τ₀ K g)
    (r : GammaBar D τ₀ K g ⧸ MulAction.stabilizer (GammaBar D τ₀ K g) o.out) :
    sigmaOrbitToPlusBar D τ₀ K g ⟨o, r⟩ = r.out • o.out := by
  dsimp only [sigmaOrbitToPlusBar]
  conv_lhs => rw [← QuotientGroup.out_eq' r]
  rfl

lemma bijective_sigmaOrbitToPlusBar (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) : Function.Bijective (sigmaOrbitToPlusBar D τ₀ K g) := by
  refine ⟨fun ⟨o₁, r₁⟩ ⟨o₂, r₂⟩ h ↦ ?_, fun q ↦ ?_⟩
  · have hq₁ : Quotient.mk (MulAction.orbitRel (GammaBar D τ₀ K g) (PlusBar D τ₀ K))
        (sigmaOrbitToPlusBar D τ₀ K g ⟨o₁, r₁⟩) = o₁ := by
      rw [sigmaOrbitToPlusBar_apply]; conv_rhs => rw [← Quotient.out_eq o₁]
      exact Quotient.sound ⟨r₁.out, rfl⟩
    have hq₂ : Quotient.mk (MulAction.orbitRel (GammaBar D τ₀ K g) (PlusBar D τ₀ K))
        (sigmaOrbitToPlusBar D τ₀ K g ⟨o₂, r₂⟩) = o₂ := by
      rw [sigmaOrbitToPlusBar_apply]; conv_rhs => rw [← Quotient.out_eq o₂]
      exact Quotient.sound ⟨r₂.out, rfl⟩
    have ho : o₁ = o₂ := by rw [← hq₁, h, hq₂]
    subst ho
    have hs := (MulAction.orbitEquivQuotientStabilizer (GammaBar D τ₀ K g) o₁.out).symm.injective
      (Subtype.ext h)
    exact Sigma.ext rfl (heq_of_eq hs)
  · let o : ConjOrbit D τ₀ K g :=
      Quotient.mk (MulAction.orbitRel (GammaBar D τ₀ K g) (PlusBar D τ₀ K)) q
    have hmem : q ∈ MulAction.orbit (GammaBar D τ₀ K g) o.out := by
      have hrel : MulAction.orbitRel (GammaBar D τ₀ K g) (PlusBar D τ₀ K) q o.out :=
        Quotient.eq.mp (Quotient.out_eq o).symm
      exact MulAction.orbitRel_apply.mp hrel
    refine ⟨⟨o, (MulAction.orbitEquivQuotientStabilizer (GammaBar D τ₀ K g) o.out) ⟨q, hmem⟩⟩, ?_⟩
    exact congrArg Subtype.val
      ((MulAction.orbitEquivQuotientStabilizer (GammaBar D τ₀ K g) o.out).symm_apply_apply ⟨q, hmem⟩)

/-- Equivalence `PlusBar ≃ Σ o : ConjOrbit, GammaBar ⧸ stabilizer o.out`. -/
def plusBarEquivSigmaOrbit (D : QuatAlg F) (τ₀ : InfinitePlace F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) :
    (Σ o : ConjOrbit D τ₀ K g,
        GammaBar D τ₀ K g ⧸ MulAction.stabilizer (GammaBar D τ₀ K g) o.out) ≃
      PlusBar D τ₀ K :=
  Equiv.ofBijective (sigmaOrbitToPlusBar D τ₀ K g) (bijective_sigmaOrbitToPlusBar D τ₀ K g)

end ConjAction

section ConjFundDomain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Conjugation-orbit fundamental domain attached to a subgroup `H ≤ GammaBar D τ₀ K g`. -/
def conjOrbitFundDomain (D : QuatAlg F) (τ₀ : InfinitePlace F) (hF : 2 ≤ Module.finrank ℚ F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    (H : Subgroup (GammaBar D τ₀ K g)) : Set UpperHalfPlane :=
  ⋃ r : GammaBar D τ₀ K g ⧸ H,
    barSmul D τ₀ hsplit K g (r.out⁻¹) ''
      (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g \ quatEllipticFixedSet D τ₀ hsplit K g)

lemma conjOrbitFundDomain_spec (D : QuatAlg F) (τ₀ : InfinitePlace F) (hF : 2 ≤ Module.finrank ℚ F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) (H : Subgroup (GammaBar D τ₀ K g)) :
    let F₀ := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g \ quatEllipticFixedSet D τ₀ hsplit K g
    let T := fun r : GammaBar D τ₀ K g ⧸ H ↦ barSmul D τ₀ hsplit K g r.out⁻¹ '' F₀
    (∀ r, MeasurableSet (T r)) ∧ Pairwise (Function.onFun Disjoint T) ∧
      MeasurableSet (conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H) := by
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  have hq_cnt : Countable (GammaBar D τ₀ K g ⧸ H) := Quotient.countable
  let F₀ := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g \ quatEllipticFixedSet D τ₀ hsplit K g
  let T := fun r : GammaBar D τ₀ K g ⧸ H ↦ barSmul D τ₀ hsplit K g r.out⁻¹ '' F₀
  have hF₀_meas : MeasurableSet F₀ :=
    (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g).diff
      (measurableSet_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK g)
  have hT_meas (r : GammaBar D τ₀ K g ⧸ H) : MeasurableSet (T r) :=
    (barSmulHomeo D τ₀ hsplit K g r.out⁻¹).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      hF₀_meas
  have hT_disj : Pairwise (Function.onFun Disjoint T) := fun r₁ r₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro w ⟨z₁, ⟨hz₁F, hz₁U⟩, rfl⟩ ⟨z₂, ⟨hz₂F, _⟩, hw₂⟩
    have hq := unique_mem_quatFundDomain_of_not_fixed D τ₀ hF hindef hsplit 𝒪 hKo hK g hz₁U
      (q₁ := 1) (q₂ := r₂.out * r₁.out⁻¹) (by simpa using hz₁F)
      (by rw [barSmul_mul, ← hw₂, barSmul_smul_inv]; exact hz₂F)
    have hout : r₁.out = r₂.out := (mul_inv_eq_one.mp hq.symm).symm
    exact hne (by rw [← QuotientGroup.out_eq' r₁, ← QuotientGroup.out_eq' r₂, hout])
  exact ⟨hT_meas, hT_disj, MeasurableSet.iUnion hT_meas⟩

lemma conjOrbitFundDomain_integral_iff (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic)
    (H : Subgroup (GammaBar D τ₀ K g)) {G : UpperHalfPlane → ℂ} (hG_cont : Continuous G) :
    (Summable fun r : GammaBar D τ₀ K g ⧸ H ↦
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
          ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖) →
      IntegrableOn G (conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H) ∧
        ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H, G w =
          ∑' r : GammaBar D τ₀ K g ⧸ H,
            ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g,
              G (barSmul D τ₀ hsplit K g r.out⁻¹ z) := by
  intro hsum
  have := countable_gammaBar D τ₀ hindef hsplit 𝒪 hKo hK g
  have hq_cnt : Countable (GammaBar D τ₀ K g ⧸ H) := Quotient.countable
  obtain ⟨hT_meas, hT_disj, hD_meas⟩ :=
    conjOrbitFundDomain_spec D τ₀ hF hindef hsplit 𝒪 hKo hK g H
  let F_dom := quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g
  let F₀ := F_dom \ quatEllipticFixedSet D τ₀ hsplit K g
  let T := fun r : GammaBar D τ₀ K g ⧸ H ↦ barSmul D τ₀ hsplit K g r.out⁻¹ '' F₀
  have hF_sub := quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK g
  have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK g).choose_spec.1
  have htile (r : GammaBar D τ₀ K g ⧸ H) (φ : UpperHalfPlane → ℂ) :
      ∫ w in T r, φ w = ∫ z in F_dom, φ (barSmul D τ₀ hsplit K g r.out⁻¹ z) := by
    have hU_null := measure_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK g
    have hF₀_ae : F₀ =ᵐ[volume] F_dom := MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (fun _ ⟨h, hn⟩ ↦ False.elim (hn h.1)) measure_empty,
       measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩) hU_null⟩
    have he := (barSmulHomeo D τ₀ hsplit K g r.out⁻¹).toMeasurableEquiv.measurableEmbedding
    have hpre : barSmul D τ₀ hsplit K g r.out⁻¹ ⁻¹' T r = F₀ :=
      (barSmulHomeo D τ₀ hsplit K g r.out⁻¹).injective.preimage_image F₀
    calc ∫ w in T r, φ w
        = ∫ z in F₀, φ (barSmul D τ₀ hsplit K g r.out⁻¹ z) := by
            simpa [hpre] using ((measurePreserving_barSmul D τ₀ hsplit K g r.out⁻¹).setIntegral_preimage_emb
              he φ (T r)).symm
      _ = ∫ z in F_dom, φ (barSmul D τ₀ hsplit K g r.out⁻¹ z) := setIntegral_congr_set hF₀_ae
  have hnorm_eq (r : GammaBar D τ₀ K g ⧸ H) :
      ∫⁻ w in T r, ‖G w‖ₑ =
        ENNReal.ofReal (∫ z in F_dom, ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖) := by
    have hint_r : IntegrableOn (fun z ↦ ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖) F_dom :=
      (((hG_cont.comp (barSmulHomeo D τ₀ hsplit K g r.out⁻¹).continuous).norm).continuousOn.integrableOn_compact
        hKc).mono_set hF_sub
    have hpre : barSmul D τ₀ hsplit K g r.out⁻¹ ⁻¹' T r = F₀ :=
      (barSmulHomeo D τ₀ hsplit K g r.out⁻¹).injective.preimage_image F₀
    have he := (barSmulHomeo D τ₀ hsplit K g r.out⁻¹).toMeasurableEquiv.measurableEmbedding
    have hF₀_ae : F₀ =ᵐ[volume] F_dom := MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (fun _ ⟨h, hn⟩ ↦ False.elim (hn h.1)) measure_empty,
       measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩)
         (measure_quatEllipticFixedSet D τ₀ hindef hsplit 𝒪 hKo hK g)⟩
    calc ∫⁻ w in T r, ‖G w‖ₑ
        = ∫⁻ z in F₀, ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖ₑ := by
            simpa [hpre] using ((measurePreserving_barSmul D τ₀ hsplit K g r.out⁻¹).setLIntegral_comp_preimage_emb
              he (fun w ↦ ‖G w‖ₑ) (T r)).symm
      _ = ∫⁻ z in F_dom, ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖ₑ := setLIntegral_congr hF₀_ae
      _ = ∫⁻ z in F_dom, ENNReal.ofReal ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖ :=
            setLIntegral_congr_fun (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g)
              (fun z _ ↦ by
                have hnz : ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖ ≥ 0 := norm_nonneg _
                rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnz])
      _ = ENNReal.ofReal (∫ z in F_dom, ‖G (barSmul D τ₀ hsplit K g r.out⁻¹ z)‖) :=
            (ofReal_integral_eq_lintegral_ofReal hint_r (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
  have hfin : ∫⁻ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H, ‖G w‖ₑ < ⊤ := by
    change ∫⁻ w in ⋃ r, T r, ‖G w‖ₑ < ⊤
    rw [lintegral_iUnion hT_meas hT_disj, tsum_congr hnorm_eq,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_lt_top
  have hInt : IntegrableOn G (conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK g H) :=
    ⟨hG_cont.aestronglyMeasurable, hfin⟩
  refine ⟨hInt, ?_⟩
  exact (integral_iUnion hT_meas hT_disj hInt).trans (tsum_congr fun r ↦ htile r G)

lemma orbitalTerm_barConj_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (K : Subgroup D.QuatAdelic) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hRight : ∀ u ∈ K, ∀ x : D.QuatAdelic, heckeWeight D K I a h (x * u) = heckeWeight D K I a h x)
    (c_rep : D.QuatAdelic) (r : GammaBar D τ₀ K c_rep) (q : PlusBar D τ₀ K) (z : UpperHalfPlane) :
    heckeWeight D K I a h (c_rep⁻¹ * D.diagEmb (r • q).out.1 * c_rep) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ (r • q) z =
      heckeWeight D K I a h (c_rep⁻¹ * D.diagEmb q.out.1 * c_rep) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q (barSmul D τ₀ hsplit K c_rep r⁻¹ z) := by
  have hr : (r • q) = plusConj D τ₀ K r.out.1 q := by
    conv_lhs => rw [← QuotientGroup.out_eq' r]
    rfl
  rw [hr, heckeWeight_conj_gammaStab D τ₀ K I a h hRight c_rep r.out q]
  congr 1
  have hz : z = D.toGL2Real τ₀ hsplit r.out.1.1 • (barSmul D τ₀ hsplit K c_rep r⁻¹ z) := by
    have h1 : barSmul D τ₀ hsplit K c_rep r.out (barSmul D τ₀ hsplit K c_rep r⁻¹ z) = z := by
      rw [QuotientGroup.out_eq', ← barSmul_mul, mul_inv_cancel, barSmul_one]
    exact h1.symm
  conv_lhs => rw [hz]
  exact orbitalWeightTerm_conj D τ₀ hsplit hw_ge hw_par K hZ r.out.1 q _

lemma conjOrbit_orbital_integrableOn (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hRight : ∀ u ∈ K, ∀ x : D.QuatAdelic, heckeWeight D K I a h (x * u) = heckeWeight D K I a h x)
    (c : QuatCurveComponents D τ₀ K) (o : ConjOrbit D τ₀ K c.out) :
    let H := MulAction.stabilizer (GammaBar D τ₀ K c.out) o.out
    let G := fun z : UpperHalfPlane ↦
      heckeWeight D K I a h (c.out⁻¹ * D.diagEmb o.out.out.1 * c.out) *
        orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ o.out z
    IntegrableOn G (conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out H) ∧
      ∫ w in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out H, G w =
        ∑' r : GammaBar D τ₀ K c.out ⧸ H,
          ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
            G (barSmul D τ₀ hsplit K c.out r.out⁻¹ z) := by
  intro H G
  have hG_cont : Continuous G :=
    continuous_const.mul (continuous_orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ o.out)
  have hsum_all := orbitalUnfold_summable_norm D τ₀ hF hindef hsplit hk₀ hw_ge hw_par
    𝒪 hKo hK hZ I a h c
  have hsum_sig := (plusBarEquivSigmaOrbit D τ₀ K c.out).summable_iff.mpr hsum_all
  have hsum_o : Summable fun r : GammaBar D τ₀ K c.out ⧸ H ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
        ‖G (barSmul D τ₀ hsplit K c.out r.out⁻¹ z)‖ := by
    have hinj : Function.Injective (fun r : GammaBar D τ₀ K c.out ⧸ H ↦ (⟨o, r⟩ :
        Σ o' : ConjOrbit D τ₀ K c.out, GammaBar D τ₀ K c.out ⧸
          MulAction.stabilizer (GammaBar D τ₀ K c.out) o'.out)) := by
      intro r₁ r₂ h; cases h; rfl
    refine ((hsum_sig.comp_injective hinj).congr fun r ↦ ?_)
    · change ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
          ‖heckeWeight D K I a h (c.out⁻¹ * D.diagEmb
              (sigmaOrbitToPlusBar D τ₀ K c.out ⟨o, r⟩).out.1 * c.out) *
            orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ
              (sigmaOrbitToPlusBar D τ₀ K c.out ⟨o, r⟩) z‖ = _
      refine setIntegral_congr_fun
        (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) fun z _ ↦ ?_
      rw [sigmaOrbitToPlusBar_apply, orbitalTerm_barConj_eq D τ₀ hsplit hw_ge hw_par K hZ I a h hRight]
  exact conjOrbitFundDomain_integral_iff D τ₀ hF hindef hsplit 𝒪 hKo hK c.out H hG_cont hsum_o

theorem petersson_trace_eq_tsum_conjOrbit (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) (hZ : ∀ u ∈ centralStab D K, centralSign c_w u = 1)
    {ι : Type*} (I : Finset ι) (a : ι → ℂ) (h : ι → D.QuatAdelic)
    (hRight : ∀ u ∈ K, ∀ x : D.QuatAdelic, heckeWeight D K I a h (x * u) = heckeWeight D K I a h x)
    (hT : ∀ f ∈ IndefQuatForms D τ₀ hsplit w K,
      indefHeckeSum D τ₀ w I a h f ∈ IndefQuatForms D τ₀ hsplit w K) :
    LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K)
        ((indefHeckeSum D τ₀ w I a h).restrict hT) =
      ∑ᶠ c : QuatCurveComponents D τ₀ K,
        ∑' o : ConjOrbit D τ₀ K c.out,
          ∫ z in conjOrbitFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out
              (MulAction.stabilizer (GammaBar D τ₀ K c.out) o.out),
            heckeWeight D K I a h (c.out⁻¹ * D.diagEmb o.out.out.1 * c.out) *
              orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ o.out z := by
  have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
  let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
  rw [petersson_trace_eq_tsum_plusBar D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ I a h hT]
  simp only [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsum_all := orbitalUnfold_summable_norm D τ₀ hF hindef hsplit hk₀ hw_ge hw_par
    𝒪 hKo hK hZ I a h c
  have hsum_int : Summable fun q : PlusBar D τ₀ K ↦
      ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
        heckeWeight D K I a h (c.out⁻¹ * D.diagEmb q.out.1 * c.out) *
          orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ q z :=
    (hsum_all.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ norm_integral_le_integral_norm _).of_norm
  have hsum_sig : Summable fun p : Σ o : ConjOrbit D τ₀ K c.out,
      GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) o.out ↦
        ∫ z in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
          heckeWeight D K I a h (c.out⁻¹ * D.diagEmb
              (plusBarEquivSigmaOrbit D τ₀ K c.out p).out.1 * c.out) *
            orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ
              (plusBarEquivSigmaOrbit D τ₀ K c.out p) z :=
    (plusBarEquivSigmaOrbit D τ₀ K c.out).summable_iff.mpr hsum_int
  have hinj (o : ConjOrbit D τ₀ K c.out) : Function.Injective (fun r :
      GammaBar D τ₀ K c.out ⧸ MulAction.stabilizer (GammaBar D τ₀ K c.out) o.out ↦ (⟨o, r⟩ :
        Σ o' : ConjOrbit D τ₀ K c.out, GammaBar D τ₀ K c.out ⧸
          MulAction.stabilizer (GammaBar D τ₀ K c.out) o'.out)) := by
    intro r₁ r₂ h; cases h; rfl
  rw [← (plusBarEquivSigmaOrbit D τ₀ K c.out).tsum_eq,
    Summable.tsum_sigma' (fun o ↦ hsum_sig.comp_injective (hinj o)) hsum_sig]
  refine tsum_congr fun o ↦ ?_
  rw [(conjOrbit_orbital_integrableOn D τ₀ hF hindef hsplit hk₀ hw_ge hw_par 𝒪 hKo hK hZ I a h
    hRight c o).2]
  refine tsum_congr fun r ↦ ?_
  refine setIntegral_congr_fun
    (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) fun z _ ↦ ?_
  change heckeWeight D K I a h (c.out⁻¹ * D.diagEmb
      (sigmaOrbitToPlusBar D τ₀ K c.out ⟨o, r⟩).out.1 * c.out) *
    orbitalWeightTerm D τ₀ hsplit hw_ge hw_par K hZ
      (sigmaOrbitToPlusBar D τ₀ K c.out ⟨o, r⟩) z = _
  rw [sigmaOrbitToPlusBar_apply, orbitalTerm_barConj_eq D τ₀ hsplit hw_ge hw_par K hZ I a h hRight]

end ConjFundDomain

end Lib.HilbertGalois.Carayol
