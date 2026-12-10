module

public import Lib.HilbertModularForms.Petersson.PGL2Action
import Lib.HilbertModularForms.Petersson.ProperAction
import Mathlib.Tactic.TypeStar

/-!
# Quotient-measure change of variables and index scaling

Re-exports `Petersson.PGL2Action`, `ProperAction`, `FiniteVolume`, and `Integrability`, and proves
double-coset invariance (`integral_quotMeasureAt_congr_doubleCoset`) and finite-index subgroup
scaling (`integral_quotMeasureAt_subgroup_index`) for integrals against `quotMeasureAt`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField
open UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem integral_quotMeasureAt_congr_doubleCoset {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {Φ : HilbertHalfSpace F → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hmeas : ∀ h, Measurable (fun z ↦ Φ z h))
    (hinv : ∀ γ ∈ GL2Plus F, ∀ u ∈ U, ∀ z h, Φ (γ • z) (diagEmb γ * h * u) = Φ z h)
    {g₁ g₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hrel : (doubleCosetSetoid U).r g₁ g₂) :
    ∫ z, Φ z g₂ ∂(quotMeasureAt U g₂) = ∫ z, Φ z g₁ ∂(quotMeasureAt U g₁) := by
  let _ := hopen
  obtain ⟨γ, hγ, u, hu, hg₂⟩ := hrel
  let _ : MeasurableSpace (PGammaAt U g₁) := ⊤
  let _ : MeasurableSpace (PGammaAt U g₂) := ⊤
  have : Countable (PGammaAt U g₁) := countable_PGammaAt U g₁
  have : Countable (PGammaAt U g₂) := countable_PGammaAt U g₂
  have hm1 : MeasurableSMul₂ (PGammaAt U g₁) (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨δ, _, hδ⟩ := q.2
      refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w δ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hδ, pgl2Mk_smul, smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w δ)).measurable.comp (measurable_pi_apply w)⟩
  have hm2 : MeasurableSMul₂ (PGammaAt U g₂) (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨δ, _, hδ⟩ := q.2
      refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w δ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hδ, pgl2Mk_smul, smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w δ)).measurable.comp (measurable_pi_apply w)⟩
  have : SMulInvariantMeasure (PGammaAt U g₁) (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : SMulInvariantMeasure (PGammaAt U g₂) (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (count : Measure (PGammaAt U g₁)) (HilbertHalfSpace F) :=
    hasOrbitCutoff_PGammaAt_of_isCompact hcpt g₁
  have : HasOrbitCutoff (count : Measure (PGammaAt U g₂)) (HilbertHalfSpace F) :=
    hasOrbitCutoff_PGammaAt_of_isCompact hcpt g₂
  have hmem₂ : ∀ q : PGammaAt U g₁, pgl2Mk γ * q.1 * (pgl2Mk γ)⁻¹ ∈ PGammaAt U g₂ := fun q ↦ by
    obtain ⟨δ, ⟨hδ_pos, v, hv, hv_eq⟩, hδq⟩ := q.2
    have hδp : δ ∈ GL2Plus F := hδ_pos
    refine ⟨γ * δ * γ⁻¹, ⟨show γ * δ * γ⁻¹ ∈ GL2Plus F from mul_mem (mul_mem hγ hδp) (inv_mem hγ),
      u⁻¹ * v * u, show u⁻¹ * v * u ∈ U from mul_mem (mul_mem (inv_mem hu) hv) hu, ?_⟩, ?_⟩
    · have hdv : diagEmb δ = g₁ * v * g₁⁻¹ := hv_eq.symm
      change g₂ * (u⁻¹ * v * u) * g₂⁻¹ = diagEmb (γ * δ * γ⁻¹)
      rw [map_mul, map_mul, map_inv, hdv, hg₂]; group
    · simp only [map_mul, map_inv, hδq]
  have hmem₁ : ∀ q : PGammaAt U g₂, (pgl2Mk γ)⁻¹ * q.1 * pgl2Mk γ ∈ PGammaAt U g₁ := fun q ↦ by
    obtain ⟨δ, ⟨hδ_pos, v, hv, hv_eq⟩, hδq⟩ := q.2
    have hδp : δ ∈ GL2Plus F := hδ_pos
    refine ⟨γ⁻¹ * δ * γ, ⟨show γ⁻¹ * δ * γ ∈ GL2Plus F from mul_mem (mul_mem (inv_mem hγ) hδp) hγ,
      u * v * u⁻¹, show u * v * u⁻¹ ∈ U from mul_mem (mul_mem hu hv) (inv_mem hu), ?_⟩, ?_⟩
    · have hdv : diagEmb δ = g₂ * v * g₂⁻¹ := hv_eq.symm
      change g₁ * (u * v * u⁻¹) * g₁⁻¹ = diagEmb (γ⁻¹ * δ * γ)
      rw [map_mul, map_mul, map_inv, hdv, hg₂]; group
    · simp only [map_mul, map_inv, hδq]
  let σe : PGammaAt U g₁ ≃ PGammaAt U g₂ :=
    { toFun := fun q ↦ ⟨pgl2Mk γ * q.1 * (pgl2Mk γ)⁻¹, hmem₂ q⟩
      invFun := fun q ↦ ⟨(pgl2Mk γ)⁻¹ * q.1 * pgl2Mk γ, hmem₁ q⟩
      left_inv := fun q ↦ Subtype.ext (by group)
      right_inv := fun q ↦ Subtype.ext (by group) }
  have hσ : MeasurePreserving σe (count : Measure (PGammaAt U g₁))
      (count : Measure (PGammaAt U g₂)) :=
    ⟨measurable_from_top, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply measurable_from_top hs, Measure.count_apply (measurable_from_top hs),
        Measure.count_apply hs, ← σe.injective.encard_image (σe ⁻¹' s),
        Equiv.image_preimage]⟩
  let T : HilbertHalfSpace F → HilbertHalfSpace F := fun z ↦ γ • z
  have hT : MeasurePreserving T volume volume := by
    simpa only [pgl2Mk_smul] using measurePreserving_smul_PGL2 (pgl2Mk γ)
  have hT_equiv : ∀ (q : PGammaAt U g₁) (z : HilbertHalfSpace F), T (q • z) = σe q • T z :=
    fun q z ↦ by
      change γ • (q.1 • z) = (pgl2Mk γ * q.1 * (pgl2Mk γ)⁻¹) • (γ • z)
      simp only [← pgl2Mk_smul, ← mul_smul, inv_mul_cancel_right]
  have hΦ_inv : ∀ (q : PGammaAt U g₂) (z : HilbertHalfSpace F), Φ (q • z) g₂ = Φ z g₂ :=
    fun q z ↦ by
      obtain ⟨δ, ⟨hδ_pos, v, hv, hv_eq⟩, hδq⟩ := q.2
      have hdv : diagEmb δ * g₂ * v⁻¹ = g₂ := by
        have : diagEmb δ = g₂ * v * g₂⁻¹ := hv_eq.symm
        rw [this]; group
      have hqsmul : q • z = δ • z := by change q.1 • z = _; rw [← hδq, pgl2Mk_smul]
      rw [hqsmul]
      conv_lhs => rw [← hdv]
      exact hinv δ hδ_pos v⁻¹ (inv_mem hv) z g₂
  have hid := MeasureTheory.identDistrib_cutoffMeasure_comp hσ hT hT_equiv (hmeas g₂) hΦ_inv
  have hcomp : ((fun z ↦ Φ z g₂) ∘ T) = (fun z ↦ Φ z g₁) := funext fun z ↦ by
    dsimp [Function.comp_def, T]; rw [hg₂]; exact hinv γ hγ u hu z g₁
  rw [hcomp] at hid
  exact hid.integral_eq.symm

theorem integral_quotMeasureAt_subgroup_index {U₁ U₂ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hle : U₁ ≤ U₂) (hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    {Φ : HilbertHalfSpace F → ℂ} (hmeas : Measurable Φ)
    (hinv : ∀ γ ∈ PGammaAt U₂ g, ∀ z, Φ (γ • z) = Φ z) :
    ∫ z, Φ z ∂(quotMeasureAt U₁ g) =
      (((PGammaAt U₁ g).relIndex (PGammaAt U₂ g) : ℕ) : ℂ) * ∫ z, Φ z ∂(quotMeasureAt U₂ g) := by
  classical
  let Γ₁ := PGammaAt U₁ g
  let Γ₂ := PGammaAt U₂ g
  have hΓle : Γ₁ ≤ Γ₂ := Subgroup.map_mono
    (inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono hle)))
  let ι := Γ₂ ⧸ Γ₁.subgroupOf Γ₂
  have hU_fin : Finite (U₂ ⧸ U₁.subgroupOf U₂) := by
    obtain ⟨S, hS⟩ := hcpt₂.elim_finite_subcover (fun u ↦ (u * ·) '' (U₁ : Set _))
      (fun u ↦ (Homeomorph.mulLeft u).isOpenMap _ hopen₁)
      fun u _ ↦ Set.mem_iUnion.mpr ⟨u, 1, one_mem _, mul_one u⟩
    let S₂ := S.filter (· ∈ U₂)
    refine Finite.of_surjective
      (f := fun u : S₂ ↦ QuotientGroup.mk (⟨u.1, (Finset.mem_filter.mp u.2).2⟩ : U₂)) fun q ↦ ?_
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u₀, hu₀S, k, hk₁, hu₀k⟩ := Set.mem_iUnion₂.mp (hS u.2)
    have hu₀₂ : u₀ ∈ U₂ := by
      rw [show u₀ = u.1 * k⁻¹ from by rw [← hu₀k]; group]
      exact mul_mem u.2 (inv_mem (hle hk₁))
    refine ⟨⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, hu₀₂⟩⟩, (QuotientGroup.eq).mpr ?_⟩
    change (⟨u₀, hu₀₂⟩ : U₂)⁻¹ * u ∈ U₁.subgroupOf U₂
    change u₀⁻¹ * u.1 ∈ U₁
    rw [← hu₀k]; simpa [inv_mul_cancel_left] using hk₁
  have hι_fin : Finite ι := by
    have hex : ∀ q : ι, ∃ γ ∈ GL2Plus F, ∃ u ∈ U₂,
        (MulAut.conj g).toMonoidHom u = diagEmb γ ∧ pgl2Mk γ = q.out.1 := fun q ↦ by
      obtain ⟨γ, ⟨hγ1, u, hu1, hu2⟩, hγ2⟩ := q.out.2
      exact ⟨γ, hγ1, u, hu1, hu2, hγ2⟩
    choose γ_q hγ_q u_q hu_q heq_q hp_q using hex
    refine Finite.of_injective
      (fun q : ι ↦ (QuotientGroup.mk (⟨u_q q, hu_q q⟩ : U₂) : U₂ ⧸ U₁.subgroupOf U₂))
      fun q₁ q₂ hq ↦ ?_
    dsimp only at hq
    have hquot : (⟨u_q q₁, hu_q q₁⟩ : U₂)⁻¹ * ⟨u_q q₂, hu_q q₂⟩ ∈ U₁.subgroupOf U₂ :=
      QuotientGroup.eq.mp hq
    have hu12 : (u_q q₁)⁻¹ * u_q q₂ ∈ U₁ := hquot
    have hγ12 : (γ_q q₁)⁻¹ * γ_q q₂ ∈ GammaAt U₁ g := by
      refine ⟨show (γ_q q₁)⁻¹ * γ_q q₂ ∈ GL2Plus F from mul_mem (inv_mem (hγ_q q₁)) (hγ_q q₂),
        (u_q q₁)⁻¹ * u_q q₂, show (u_q q₁)⁻¹ * u_q q₂ ∈ U₁ from hu12, ?_⟩
      change g * ((u_q q₁)⁻¹ * u_q q₂) * g⁻¹ = diagEmb ((γ_q q₁)⁻¹ * γ_q q₂)
      have he1 : diagEmb (γ_q q₁) = g * u_q q₁ * g⁻¹ := (heq_q q₁).symm
      have he2 : diagEmb (γ_q q₂) = g * u_q q₂ * g⁻¹ := (heq_q q₂).symm
      rw [map_mul, map_inv, he1, he2]; group
    have hp12 : q₁.out⁻¹ * q₂.out ∈ Γ₁.subgroupOf Γ₂ := by
      change (q₁.out.1)⁻¹ * q₂.out.1 ∈ Γ₁
      rw [← hp_q q₁, ← hp_q q₂, ← map_inv, ← map_mul]
      exact ⟨_, hγ12, rfl⟩
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact (QuotientGroup.eq).mpr hp12
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : ((Γ₁.relIndex Γ₂ : ℕ) : ℂ) = (Fintype.card ι : ℂ) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let _ : MeasurableSpace Γ₁ := ⊤
  let _ : MeasurableSpace Γ₂ := ⊤
  have : Countable Γ₁ := countable_PGammaAt U₁ g
  have : Countable Γ₂ := countable_PGammaAt U₂ g
  have hm1 : MeasurableSMul₂ Γ₁ (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨δ, _, hδ⟩ := q.2
      refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w δ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hδ, pgl2Mk_smul, smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w δ)).measurable.comp (measurable_pi_apply w)⟩
  have hm2 : MeasurableSMul₂ Γ₂ (HilbertHalfSpace F) :=
    ⟨measurable_from_prod_countable_right fun q ↦ by
      obtain ⟨δ, _, hδ⟩ := q.2
      refine measurable_pi_iff.mpr fun w ↦ ?_
      have hact : (fun z : HilbertHalfSpace F ↦ (q • z) w) = fun z ↦ toGLReal w δ • z w :=
        funext fun z ↦ by change (q.1 • z) w = _; rw [← hδ, pgl2Mk_smul, smul_apply]
      change Measurable fun z : HilbertHalfSpace F ↦ (q • z) w
      rw [hact]; exact (continuous_const_smul (toGLReal w δ)).measurable.comp (measurable_pi_apply w)⟩
  have : SMulInvariantMeasure Γ₁ (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : SMulInvariantMeasure Γ₂ (HilbertHalfSpace F) volume :=
    ⟨fun q _ hs ↦ (measurePreserving_smul_PGL2 q.1).measure_preimage hs.nullMeasurableSet⟩
  have : HasOrbitCutoff (count : Measure Γ₂) (HilbertHalfSpace F) :=
    hasOrbitCutoff_PGammaAt_of_isCompact hcpt₂ g
  have hβ₂ : @IsOrbitCutoff Γ₂ (HilbertHalfSpace F) ⊤ _ _ (count : Measure Γ₂)
      ((count : Measure Γ₂).orbitCutoff) :=
    Measure.isOrbitCutoff_orbitCutoff (count : Measure Γ₂)
  let β₂ : HilbertHalfSpace F → ENNReal :=
    @Measure.orbitCutoff Γ₂ (HilbertHalfSpace F) ⊤ _ _ (count : Measure Γ₂)
  let β₁ (z : HilbertHalfSpace F) : ENNReal := ∑ q : ι, β₂ ((Quotient.out q : Γ₂) • z)
  have hβ₁ : @IsOrbitCutoff Γ₁ (HilbertHalfSpace F) ⊤ _ _ (count : Measure Γ₁) β₁ := by
    refine isOrbitCutoff_count_iff.mpr ⟨Finset.measurable_sum _ fun q _ ↦
      hβ₂.measurable.comp (measurable_const_smul (Quotient.out q : Γ₂)), fun z ↦ ?_⟩
    let e : ι × Γ₁ ≃ Γ₂ :=
      { toFun := fun p ↦ p.1.out * ⟨p.2.1, hΓle p.2.2⟩
        invFun := fun γ₂ ↦
          let q : ι := QuotientGroup.mk γ₂
          (q, ⟨(q.out⁻¹ * γ₂ : Γ₂).1,
            (QuotientGroup.eq.mp (QuotientGroup.out_eq' q) :
              q.out⁻¹ * γ₂ ∈ Γ₁.subgroupOf Γ₂)⟩)
        left_inv := fun ⟨q, γ₁⟩ ↦ by
          have hmk : QuotientGroup.mk (q.out * ⟨γ₁.1, hΓle γ₁.2⟩) = q := by
            conv_rhs => rw [← QuotientGroup.out_eq' q]
            rw [QuotientGroup.eq]
            change (q.out * ⟨γ₁.1, hΓle γ₁.2⟩)⁻¹ * q.out ∈ Γ₁.subgroupOf Γ₂
            rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
            exact inv_mem γ₁.2
          ext1
          · exact hmk
          · apply Subtype.ext
            change ((QuotientGroup.mk (q.out * ⟨γ₁.1, hΓle γ₁.2⟩)).out⁻¹ *
              (q.out * ⟨γ₁.1, hΓle γ₁.2⟩) : Γ₂).1 = γ₁.1
            rw [hmk]; simp
        right_inv := fun γ₂ ↦ Subtype.ext (by simp) }
    calc ∑' γ₁ : Γ₁, β₁ (γ₁ • z)
        = ∑' γ₁ : Γ₁, ∑ q : ι, β₂ ((q.out * ⟨γ₁.1, hΓle γ₁.2⟩) • z) := by
          refine tsum_congr fun γ₁ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          congr 1; change (q.out : Γ₂).1 • (γ₁.1 • z) = (q.out.1 * γ₁.1) • z; rw [mul_smul]
      _ = ∑' γ₁ : Γ₁, ∑' q : ι, β₂ ((q.out * ⟨γ₁.1, hΓle γ₁.2⟩) • z) :=
          tsum_congr fun γ₁ ↦ (tsum_fintype _).symm
      _ = ∑' q : ι, ∑' γ₁ : Γ₁, β₂ ((q.out * ⟨γ₁.1, hΓle γ₁.2⟩) • z) := tsum_comm
      _ = ∑' p : ι × Γ₁, β₂ (e p • z) :=
          (tsum_prod' (f := fun p : ι × Γ₁ ↦ β₂ (e p • z))).symm
      _ = ∑' γ₂ : Γ₂, β₂ (γ₂ • z) := e.tsum_eq fun γ₂ ↦ β₂ (γ₂ • z)
      _ = 1 := (isOrbitCutoff_count_iff.mp hβ₂).2 z
  have hinv₁ : ∀ (γ₁ : Γ₁) (z : HilbertHalfSpace F), Φ (γ₁ • z) = Φ z := fun γ₁ z ↦
    hinv γ₁.1 (hΓle γ₁.2) z
  have hinv₂ : ∀ (γ₂ : Γ₂) (z : HilbertHalfSpace F), Φ (γ₂ • z) = Φ z := fun γ₂ z ↦
    hinv γ₂.1 γ₂.2 z
  have hI₁ : ∫ z, Φ z ∂(quotMeasureAt U₁ g) = ∫ z, (β₁ z).toReal • Φ z ∂volume :=
    hβ₁.integral_cutoffMeasure hmeas hinv₁
  have hI₂ : ∫ z, Φ z ∂(quotMeasureAt U₂ g) = ∫ z, (β₂ z).toReal • Φ z ∂volume :=
    hβ₂.integral_cutoffMeasure hmeas hinv₂
  have hae_lt : ∀ q : ι, ∀ᵐ z ∂volume, β₂ (q.out • z) ≠ ⊤ := fun q ↦ by
    have hmp := measurePreserving_smul_PGL2 (q.out : Γ₂).1
    have hlt := hmp.quasiMeasurePreserving.ae (hβ₂.ae_lt_top (μ := volume))
    exact hlt.mono fun z hz ↦ hz.ne
  have hae_eq : (fun z ↦ (β₁ z).toReal • Φ z) =ᵐ[volume]
      fun z ↦ ∑ q : ι, (β₂ (q.out • z)).toReal • Φ z := by
    filter_upwards [ae_all_iff.mpr hae_lt] with z hz
    rw [show β₁ z = ∑ q : ι, β₂ (q.out • z) from rfl, ENNReal.toReal_sum fun q _ ↦ hz q,
      Finset.sum_smul]
  rw [hI₁, hI₂, hcard, integral_congr_ae hae_eq]
  let smulEquiv (a : PGL2 F) : HilbertHalfSpace F ≃ᵐ HilbertHalfSpace F :=
    { toFun := fun z ↦ a • z
      invFun := fun z ↦ a⁻¹ • z
      left_inv := inv_smul_smul a
      right_inv := smul_inv_smul a
      measurable_toFun := (measurePreserving_smul_PGL2 a).measurable
      measurable_invFun := (measurePreserving_smul_PGL2 a⁻¹).measurable }
  by_cases hint : Integrable (fun z ↦ (β₂ z).toReal • Φ z) volume
  · have hq_int : ∀ q : ι, Integrable (fun z ↦ (β₂ (q.out • z)).toReal • Φ z) volume := fun q ↦ by
      have hmp := measurePreserving_smul_PGL2 (q.out : Γ₂).1
      have h1 := hmp.integrable_comp_of_integrable hint
      refine h1.congr (ae_of_all _ fun z ↦ ?_)
      change (β₂ (q.out • z)).toReal • Φ (q.out • z) = _
      rw [hinv₂ q.out z]
    have hq_val : ∀ q : ι, ∫ z, (β₂ (q.out • z)).toReal • Φ z ∂volume =
        ∫ z, (β₂ z).toReal • Φ z ∂volume := fun q ↦ by
      have hmp := measurePreserving_smul_PGL2 (q.out : Γ₂).1
      calc ∫ z, (β₂ (q.out • z)).toReal • Φ z ∂volume
          = ∫ z, (β₂ (q.out • z)).toReal • Φ (q.out • z) ∂volume := by simp_rw [hinv₂ q.out]
        _ = ∫ z, (β₂ z).toReal • Φ z ∂volume :=
            hmp.integral_comp (smulEquiv (q.out : Γ₂).1).measurableEmbedding
              (fun z ↦ (β₂ z).toReal • Φ z)
    rw [integral_finsetSum _ fun q _ ↦ hq_int q]
    simp_rw [hq_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hnot : ¬ Integrable (fun z ↦ ∑ q : ι, (β₂ (q.out • z)).toReal • Φ z) volume := by
      intro hint_sum
      have hint_sum' : Integrable (fun z ↦ (β₁ z).toReal • Φ z) volume :=
        hint_sum.congr hae_eq.symm
      let q₀ : ι := QuotientGroup.mk (1 : Γ₂)
      have hmp := measurePreserving_smul_PGL2 (q₀.out : Γ₂).1
      have haesm : AEStronglyMeasurable (fun z ↦ (β₂ (q₀.out • z)).toReal • Φ z) volume :=
        ((hβ₂.measurable.comp (measurable_const_smul (q₀.out : Γ₂))).ennreal_toReal.smul
          hmeas).aestronglyMeasurable
      have hdom : Integrable (fun z ↦ (β₂ (q₀.out • z)).toReal • Φ z) volume := by
        refine hint_sum'.norm.mono' haesm ?_
        filter_upwards [ae_all_iff.mpr hae_lt] with z hz
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_right (ENNReal.toReal_mono ?_ ?_) (norm_nonneg _)
        · exact ENNReal.sum_lt_top.mpr (fun q _ ↦ (hz q).lt_top) |>.ne
        · exact Finset.single_le_sum (f := fun q : ι ↦ β₂ (q.out • z))
            (fun _ _ ↦ zero_le) (Finset.mem_univ q₀)
      have h2 : Integrable (fun z ↦ (β₂ (q₀.out • z)).toReal • Φ (q₀.out • z)) volume :=
        hdom.congr (ae_of_all _ fun z ↦ by dsimp only; rw [hinv₂ q₀.out z])
      exact hint ((hmp.integrable_comp_emb (smulEquiv (q₀.out : Γ₂).1).measurableEmbedding).mp h2)
    rw [integral_undef hnot, integral_undef hint, mul_zero]

end Lib.HilbertModularForms
