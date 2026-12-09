module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasisRefinement
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Normality of Formal `q`-Series Rings `Q_{C, 0}(O)` over a DVR `O`

Proves `IsIntegrallyClosed (FormalQSeries F M O)` and `IsIntegrallyClosed (FormalRingQ0 M U hU O)`
for any DVR `O` using `TauCeti.MvPowerSeries.isRegularLocalRing`, Serre's regularity theorem
`TauCeti.isRegularRing_of_isRegularLocalRing`, `TauCeti.IsRegularRing.isIntegrallyClosed`, and
simplicial cone refinement (`DualPosBasisRefinement`).
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma isDomain_mvPowerSeries_of_dvr (n : ℕ) (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsDomain (MvPowerSeries (Fin n) O) := by
  have : IsRegularLocalRing O := inferInstance
  have : IsRegularLocalRing (MvPowerSeries (Fin n) O) := TauCeti.MvPowerSeries.isRegularLocalRing _
  exact TauCeti.IsRegularLocalRing.isDomain

private lemma isIntegrallyClosed_mvPowerSeries_of_dvr (n : ℕ) (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsIntegrallyClosed (MvPowerSeries (Fin n) O) := by
  have : IsRegularLocalRing O := inferInstance
  have : IsRegularLocalRing (MvPowerSeries (Fin n) O) := TauCeti.MvPowerSeries.isRegularLocalRing _
  have : IsRegularRing (MvPowerSeries (Fin n) O) := TauCeti.isRegularRing_of_isRegularLocalRing
  exact TauCeti.IsRegularRing.isIntegrallyClosed _

private lemma extract_series_of_integral {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {a b : FormalQSeries F M O} (hb : b ≠ 0) {z : FractionRing (FormalQSeries F M O)}
    (hz : IsIntegral (FormalQSeries F M O) z)
    (hzab : algebraMap (FormalQSeries F M O) (FractionRing (FormalQSeries F M O)) b * z =
      algebraMap (FormalQSeries F M O) (FractionRing (FormalQSeries F M O)) a)
    (B : DualPosBasis M) :
    ∃ x : MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) O,
      B.embedSeries b * x = B.embedSeries a ∧
      ∀ α, x α ≠ 0 → B.liftCoord α ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  let g := Fintype.card (InfinitePlace F)
  let R := FormalQSeries F M O
  let S := MvPowerSeries (Fin g) O
  have : IsDomain R := isDomain_formalQSeries
  have : IsDomain S := isDomain_mvPowerSeries_of_dvr g O
  have hIC : IsIntegrallyClosed S := isIntegrallyClosed_mvPowerSeries_of_dvr g O
  let g_emb : R →+* FractionRing S := (algebraMap S (FractionRing S)).comp B.embedSeriesHom
  have hg_inj : Function.Injective g_emb :=
    (IsFractionRing.injective S (FractionRing S)).comp B.embedSeriesHom_injective
  let φ : FractionRing R →+* FractionRing S := IsFractionRing.lift hg_inj
  have hφ_map : ∀ r : R, φ (algebraMap R (FractionRing R) r) = g_emb r :=
    fun r ↦ IsFractionRing.lift_algebraMap hg_inj r
  have hz_int : IsIntegral S (φ z) := by
    obtain ⟨p, hp, hpeval⟩ := hz; refine ⟨p.map B.embedSeriesHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g_emb = φ.comp (algebraMap R (FractionRing R)) :=
      RingHom.ext fun r ↦ (hφ_map r).symm
    change Polynomial.eval₂ g_emb (φ z) p = 0
    rw [hcomp, ← Polynomial.hom_eval₂, hpeval, map_zero]
  obtain ⟨x, hx⟩ := (isIntegrallyClosed_iff (FractionRing S)).mp hIC hz_int
  have hmul : B.embedSeries b * x = B.embedSeries a := by
    apply IsFractionRing.injective S (FractionRing S)
    have h1 := congrArg φ hzab
    rw [map_mul, hφ_map, hφ_map] at h1
    change algebraMap S _ (B.embedSeries b) * φ z = algebraMap S _ (B.embedSeries a) at h1
    rwa [← hx, ← map_mul] at h1
  let x0 : S := fun α ↦ if B.liftCoord α ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then x α else 0
  let x1 : S := fun α ↦ if B.liftCoord α ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then 0 else x α
  have hx_split : x = x0 + x1 := by ext α; change x α = x0 α + x1 α; dsimp [x0, x1]; split_ifs <;> simp
  have hsupp : ∀ (f : R) (α : Fin g →₀ ℕ), B.embedSeries f α ≠ 0 →
      B.liftCoord α ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := fun f α hf ↦ by
    obtain ⟨ν, hν⟩ : ∃ ν : PosSupport M, B.natCoord ν.1 = α := by
      by_contra hn; exact hf (B.embedSeries_of_not f hn)
    rw [← hν, B.liftCoord_natCoord ν.2.1 (B.coord_nonneg_of_posSupport _)]; exact ν.2.1
  have hx1_mul : B.embedSeries b * x1 = 0 := by
    ext α; rw [MvPowerSeries.coeff_zero]
    by_cases hM : B.liftCoord α ∈ (M : FractionalIdeal (𝓞 F)⁰ F)
    · rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      change B.embedSeries b p.1 * x1 p.2 = 0
      by_cases hb0 : B.embedSeries b p.1 = 0; · rw [hb0, zero_mul]
      have hp2 : B.liftCoord p.2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
        have hsum : B.liftCoord p.1 + B.liftCoord p.2 = B.liftCoord α := by
          rw [← map_add, Finset.mem_antidiagonal.mp hp]
        rw [show B.liftCoord p.2 = B.liftCoord α - B.liftCoord p.1 by linear_combination hsum]
        exact Submodule.sub_mem _ hM (hsupp b p.1 hb0)
      simp [x1, hp2]
    · have ha0 : B.embedSeries a α = 0 := by by_contra hne; exact hM (hsupp a α hne)
      have hx0_mul : MvPowerSeries.coeff α (B.embedSeries b * x0) = 0 := by
        rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        change B.embedSeries b p.1 * x0 p.2 = 0
        by_cases hb0 : B.embedSeries b p.1 = 0; · rw [hb0, zero_mul]
        by_cases hx0p : x0 p.2 = 0; · rw [hx0p, mul_zero]
        have hp2 : B.liftCoord p.2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
          by_contra hn; exact hx0p (by simp [x0, hn])
        have hsum : B.liftCoord p.1 + B.liftCoord p.2 = B.liftCoord α := by
          rw [← map_add, Finset.mem_antidiagonal.mp hp]
        exact False.elim <| hM (hsum ▸ Submodule.add_mem _ (hsupp b p.1 hb0) hp2)
      have hadd := congrArg (MvPowerSeries.coeff α) (by rw [← hmul, hx_split, mul_add] :
        B.embedSeries b * x0 + B.embedSeries b * x1 = B.embedSeries a)
      rw [map_add, hx0_mul, zero_add] at hadd; exact hadd.trans ha0
  have hb_ne : B.embedSeries b ≠ 0 := fun h0 ↦
    hb (B.embedSeriesHom_injective (h0.trans (map_zero B.embedSeriesHom).symm))
  have hx1_zero : x1 = 0 := (mul_eq_zero.mp hx1_mul).resolve_left hb_ne
  refine ⟨x, hmul, fun α hα ↦ by
    by_contra hM
    have h1 := congrArg (fun s : S ↦ s α) hx1_zero
    change x1 α = 0 at h1; simp [x1, hM] at h1; exact hα h1⟩

/-- For any DVR `O`, the formal `q`-series ring `FormalQSeries F M O` is integrally closed. -/
theorem isIntegrallyClosed_formalQSeries_of_dvr {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsIntegrallyClosed (FormalQSeries F M O) := by
  classical
  let R := FormalQSeries F M O
  have : IsDomain R := isDomain_formalQSeries
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hzab : algebraMap R (FractionRing R) (b : R) * IsLocalization.mk' (FractionRing R) a b =
      algebraMap R (FractionRing R) a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec (FractionRing R) a b
  obtain ⟨B₀⟩ := exists_dualPosBasis M
  obtain ⟨x₀, hx₀_mul, hx₀_M⟩ := extract_series_of_integral hb0 hz hzab B₀
  have hx₀_pos : ∀ α, x₀ α ≠ 0 →
      B₀.liftCoord α = 0 ∨ NumberField.IsTotallyPositive (B₀.liftCoord α) := fun α₀ hα₀ ↦ by
    by_contra hnot
    have hμ_ne : B₀.liftCoord α₀ ≠ 0 := fun h0 ↦ hnot (Or.inl h0)
    have hμ_not : ¬ NumberField.IsTotallyPositive (B₀.liftCoord α₀) := fun hp ↦ hnot (Or.inr hp)
    obtain ⟨B, hB_ref, j₀, hj₀⟩ := exists_dualPosBasis_refining B₀ hμ_ne hμ_not
    obtain ⟨xB, hxB_mul, hxB_M⟩ := extract_series_of_integral hb0 hz hzab B
    have hc_B₀ : ∀ {μ : F}, (∀ j, 0 ≤ B.coord μ j) → ∀ i, 0 ≤ B₀.coord μ i := fun {μ} hB i ↦ by
      obtain ⟨c, hc_nn, hc_eq⟩ := hB_ref i
      have htr : B₀.coord μ i = ∑ j, c j * B.coord μ j := by
        simp only [DualPosBasis.coord, hc_eq, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
      exact htr ▸ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_nn j) (hB j)
    let x' : MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) O := fun α ↦
      if h : B₀.liftCoord α ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
          ∀ j, 0 ≤ B.coord (B₀.liftCoord α) j then
        xB (B.natCoord (B₀.liftCoord α)) else 0
    have hmul' : B₀.embedSeries (b : R) * x' = B₀.embedSeries a := by
      ext α
      by_cases hcond : B₀.liftCoord α ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
          ∀ j, 0 ≤ B.coord (B₀.liftCoord α) j
      · have hα_eq : α = B₀.natCoord (B₀.liftCoord α) := (B₀.natCoord_liftCoord α).symm
        let ν := B₀.liftCoord α
        let Sub := {μ : F // μ ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧ ∀ j, 0 ≤ B.coord μ j}
        have hP_fin : {p : PosSupport M × Sub | p.1.1 + p.2.1 = ν}.Finite := by
          refine Set.Finite.of_finite_image (f := fun p ↦ (B.natCoord p.1.1, B.natCoord p.2.1)) ?_ ?_
          · refine ((Finset.antidiagonal (B.natCoord ν)).finite_toSet).subset ?_
            rintro _ ⟨⟨p₁, p₂⟩, hp, rfl⟩
            rw [Finset.mem_coe, Finset.mem_antidiagonal, ← B.natCoord_add_of_nonneg p₁.2.1 p₂.2.1
              (B.coord_nonneg_of_posSupport _) p₂.2.2, hp]
          · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hab
            obtain ⟨hab1, hab2⟩ := Prod.mk.inj hab
            exact Prod.ext (Subtype.ext (B.eq_of_coord_eq fun i ↦ by
              rw [← B.natCoord_eq_coord a₁.2.1 (B.coord_nonneg_of_posSupport _) i,
                ← B.natCoord_eq_coord a₂.2.1 (B.coord_nonneg_of_posSupport _) i, hab1]))
              (Subtype.ext (B.eq_of_coord_eq fun i ↦ by
                rw [← B.natCoord_eq_coord b₁.2.1 b₁.2.2 i,
                  ← B.natCoord_eq_coord b₂.2.1 b₂.2.2 i, hab2]))
        have hLHS : MvPowerSeries.coeff α (B₀.embedSeries (b : R) * x') =
            ∑ p ∈ hP_fin.toFinset, (b : R).coeff p.1 * xB (B.natCoord p.2.1) := by
          rw [MvPowerSeries.coeff_mul]
          let ι₀ : PosSupport M × Sub → _ := fun p ↦ (B₀.natCoord p.1.1, B₀.natCoord p.2.1)
          have hsub : hP_fin.toFinset.image ι₀ ⊆ Finset.antidiagonal α := by
            rintro _ hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
            rw [Finset.mem_antidiagonal, ← B₀.natCoord_add_of_nonneg p.1.2.1 p.2.2.1
              (B₀.coord_nonneg_of_posSupport _) (hc_B₀ p.2.2.2), hP_fin.mem_toFinset.mp hp, ← hα_eq]
          rw [← Finset.sum_subset hsub ?_, Finset.sum_image]
          · refine Finset.sum_congr rfl fun p _ ↦ ?_
            change B₀.embedSeries (b : R) (B₀.natCoord p.1.1) * x' (B₀.natCoord p.2.1) = _
            rw [B₀.embedSeries_natCoord]
            have hlift2 : B₀.liftCoord (B₀.natCoord p.2.1) = p.2.1 :=
              B₀.liftCoord_natCoord p.2.2.1 (hc_B₀ p.2.2.2)
            simp [x', hlift2, p.2.2.1, p.2.2.2]
          · intro p₁ _ p₂ _ hp
            obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
            exact Prod.ext (Subtype.ext (B₀.eq_of_coord_eq fun i ↦ by
              rw [← B₀.natCoord_eq_coord p₁.1.2.1 (B₀.coord_nonneg_of_posSupport _) i,
                ← B₀.natCoord_eq_coord p₂.1.2.1 (B₀.coord_nonneg_of_posSupport _) i, hp1]))
              (Subtype.ext (B₀.eq_of_coord_eq fun i ↦ by
                rw [← B₀.natCoord_eq_coord p₁.2.2.1 (hc_B₀ p₁.2.2.2) i,
                  ← B₀.natCoord_eq_coord p₂.2.2.1 (hc_B₀ p₂.2.2.2) i, hp2]))
          · intro p hp hpnot; by_contra hne
            change ¬ B₀.embedSeries (b : R) p.1 * x' p.2 = 0 at hne
            obtain ⟨a₁, ha₁⟩ : ∃ a₁ : PosSupport M, B₀.natCoord a₁.1 = p.1 := by
              by_contra hn; exact hne (by rw [B₀.embedSeries_of_not (b : R) hn, zero_mul])
            have hp2_cond : B₀.liftCoord p.2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
                ∀ j, 0 ≤ B.coord (B₀.liftCoord p.2) j := by
              by_contra hnc; exact hne (by simp [x', hnc])
            have hadd : a₁.1 + B₀.liftCoord p.2 = ν := by
              rw [← B₀.liftCoord_natCoord a₁.2.1 (B₀.coord_nonneg_of_posSupport _), ha₁,
                ← map_add, Finset.mem_antidiagonal.mp hp]
            exact hpnot (Finset.mem_image.mpr ⟨(a₁, ⟨B₀.liftCoord p.2, hp2_cond⟩),
              hP_fin.mem_toFinset.mpr hadd, by simp [ι₀, ha₁, B₀.natCoord_liftCoord]⟩)
        have hRHS : MvPowerSeries.coeff (B.natCoord ν) (B.embedSeries (b : R) * xB) =
            ∑ p ∈ hP_fin.toFinset, (b : R).coeff p.1 * xB (B.natCoord p.2.1) := by
          rw [MvPowerSeries.coeff_mul]
          let ιB : PosSupport M × Sub → _ := fun p ↦ (B.natCoord p.1.1, B.natCoord p.2.1)
          have hsub : hP_fin.toFinset.image ιB ⊆ Finset.antidiagonal (B.natCoord ν) := by
            rintro _ hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
            rw [Finset.mem_antidiagonal, ← B.natCoord_add_of_nonneg p.1.2.1 p.2.2.1
              (B.coord_nonneg_of_posSupport _) p.2.2.2, hP_fin.mem_toFinset.mp hp]
          rw [← Finset.sum_subset hsub ?_, Finset.sum_image]
          · exact Finset.sum_congr rfl fun p _ ↦ by
              change B.embedSeries (b : R) (B.natCoord p.1.1) * xB (B.natCoord p.2.1) = _
              rw [B.embedSeries_natCoord]
          · intro q₁ _ q₂ _ hq
            obtain ⟨hq1, hq2⟩ := Prod.mk.inj hq
            exact Prod.ext (Subtype.ext (B.eq_of_coord_eq fun i ↦ by
              rw [← B.natCoord_eq_coord q₁.1.2.1 (B.coord_nonneg_of_posSupport _) i,
                ← B.natCoord_eq_coord q₂.1.2.1 (B.coord_nonneg_of_posSupport _) i, hq1]))
              (Subtype.ext (B.eq_of_coord_eq fun i ↦ by
                rw [← B.natCoord_eq_coord q₁.2.2.1 q₁.2.2.2 i,
                  ← B.natCoord_eq_coord q₂.2.2.1 q₂.2.2.2 i, hq2]))
          · intro p hp hpnot; by_contra hne
            change ¬ B.embedSeries (b : R) p.1 * xB p.2 = 0 at hne
            obtain ⟨a₁, ha₁⟩ : ∃ a₁ : PosSupport M, B.natCoord a₁.1 = p.1 := by
              by_contra hn; exact hne (by rw [B.embedSeries_of_not (b : R) hn, zero_mul])
            have hxB_ne : xB p.2 ≠ 0 := fun hz' ↦ hne (by simp [hz'])
            have hp2_M := hxB_M p.2 hxB_ne
            have hp2_nn : ∀ j, 0 ≤ B.coord (B.liftCoord p.2) j := fun j ↦ by
              rw [B.coord_liftCoord]; exact Nat.cast_nonneg _
            have hadd : a₁.1 + B.liftCoord p.2 = ν := B.eq_of_coord_eq fun j ↦ by
              rw [← B.natCoord_eq_coord (Submodule.add_mem _ a₁.2.1 hp2_M)
                (fun k ↦ by simpa [DualPosBasis.coord, add_mul, map_add] using add_nonneg (B.coord_nonneg_of_posSupport a₁ k) (hp2_nn k)) j,
                ← B.natCoord_eq_coord hcond.1 hcond.2 j,
                B.natCoord_add_of_nonneg a₁.2.1 hp2_M (B.coord_nonneg_of_posSupport _) hp2_nn,
                ha₁, B.natCoord_liftCoord, Finset.mem_antidiagonal.mp hp]
            exact hpnot (Finset.mem_image.mpr ⟨(a₁, ⟨B.liftCoord p.2, hp2_M, hp2_nn⟩),
              hP_fin.mem_toFinset.mpr hadd, by simp [ιB, ha₁, B.natCoord_liftCoord]⟩)
        have ha_eq : B.embedSeries a (B.natCoord ν) = B₀.embedSeries a α := by
          by_cases hpos : ∃ μ : PosSupport M, μ.1 = ν
          · obtain ⟨μ, hμ⟩ := hpos
            rw [← hμ, B.embedSeries_natCoord, hα_eq, show B₀.natCoord ν = B₀.natCoord μ.1 from by rw [hμ],
              B₀.embedSeries_natCoord]
          · have h1 : ¬ ∃ μ : PosSupport M, B.natCoord μ.1 = B.natCoord ν := fun ⟨μ, hμ⟩ ↦ hpos ⟨μ,
              B.eq_of_coord_eq fun i ↦ by
                rw [← B.natCoord_eq_coord μ.2.1 (B.coord_nonneg_of_posSupport _) i,
                  ← B.natCoord_eq_coord hcond.1 hcond.2 i, hμ]⟩
            have h2 : ¬ ∃ μ : PosSupport M, B₀.natCoord μ.1 = α := fun ⟨μ, hμ⟩ ↦ hpos ⟨μ, by
              rw [← B₀.liftCoord_natCoord μ.2.1 (B₀.coord_nonneg_of_posSupport _), hμ]⟩
            rw [B.embedSeries_of_not a h1, B₀.embedSeries_of_not a h2]
        rw [hLHS, ← hRHS, hxB_mul]; exact ha_eq
      · have ha0 : B₀.embedSeries a α = 0 := by
          by_contra hne
          obtain ⟨μ, hμ⟩ : ∃ μ : PosSupport M, B₀.natCoord μ.1 = α := by
            by_contra hn; exact hne (B₀.embedSeries_of_not a hn)
          have hμ_eq : B₀.liftCoord α = μ.1 := by
            rw [← hμ, B₀.liftCoord_natCoord μ.2.1 (B₀.coord_nonneg_of_posSupport _)]
          exact hcond ⟨hμ_eq ▸ μ.2.1, fun j ↦ hμ_eq ▸ B.coord_nonneg_of_posSupport μ j⟩
        rw [MvPowerSeries.coeff_mul, show MvPowerSeries.coeff α (B₀.embedSeries a) = 0 from ha0]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        change B₀.embedSeries (b : R) p.1 * x' p.2 = 0
        by_cases hb0 : B₀.embedSeries (b : R) p.1 = 0; · rw [hb0, zero_mul]
        by_cases hx'0 : x' p.2 = 0; · rw [hx'0, mul_zero]
        obtain ⟨a₁, ha₁⟩ : ∃ a₁ : PosSupport M, B₀.natCoord a₁.1 = p.1 := by
          by_contra hn; exact hb0 (B₀.embedSeries_of_not (b : R) hn)
        have hp2_cond : B₀.liftCoord p.2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
            ∀ j, 0 ≤ B.coord (B₀.liftCoord p.2) j := by
          by_contra hnc; exact hx'0 (by simp [x', hnc])
        have hsum : B₀.liftCoord α = a₁.1 + B₀.liftCoord p.2 := by
          rw [← Finset.mem_antidiagonal.mp hp, map_add, ← ha₁,
            B₀.liftCoord_natCoord a₁.2.1 (B₀.coord_nonneg_of_posSupport _)]
        exact False.elim <| hcond ⟨hsum ▸ Submodule.add_mem _ a₁.2.1 hp2_cond.1, fun j ↦ by
          rw [hsum]; simpa [DualPosBasis.coord, add_mul, map_add] using
            add_nonneg (B.coord_nonneg_of_posSupport a₁ j) (hp2_cond.2 j)⟩
    have : IsDomain (MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) O) :=
      isDomain_mvPowerSeries_of_dvr _ O
    have hdiff : B₀.embedSeries (b : R) * (x₀ - x') = 0 := by rw [mul_sub, hx₀_mul, hmul', sub_self]
    have hb_ne : B₀.embedSeries (b : R) ≠ 0 := fun h0 ↦
      hb0 (B₀.embedSeriesHom_injective (h0.trans (map_zero B₀.embedSeriesHom).symm))
    have hx_eq : x₀ = x' := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hb_ne)
    have hlt : ¬ (∀ j, 0 ≤ B.coord (B₀.liftCoord α₀) j) := fun h ↦ (not_le_of_gt hj₀) (h j₀)
    have hx'0 : x' α₀ = 0 := by simp [x', hlt]
    exact hα₀ (by rw [hx_eq, hx'0])
  let y : R := ⟨fun ν ↦ x₀ (B₀.natCoord ν.1)⟩
  have hy_emb : B₀.embedSeries y = x₀ := by
    ext α; change B₀.embedSeries y α = x₀ α
    by_cases h : ∃ ν : PosSupport M, B₀.natCoord ν.1 = α
    · rw [← h.choose_spec, B₀.embedSeries_natCoord]
    · rw [B₀.embedSeries_of_not y h]; symm; by_contra hne
      exact h ⟨⟨B₀.liftCoord α, hx₀_M α hne, hx₀_pos α hne⟩, B₀.natCoord_liftCoord α⟩
  have hby : (b : R) * y = a := B₀.embedSeriesHom_injective <| by
    change B₀.embedSeries ((b : R) * y) = B₀.embedSeries a
    rw [show B₀.embedSeries ((b : R) * y) = B₀.embedSeries (b : R) * B₀.embedSeries y from
      B₀.embedSeriesHom.map_mul (b : R) y, hy_emb, hx₀_mul]
  refine ⟨y, ?_⟩
  have hbK : algebraMap R (FractionRing R) (b : R) ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
  apply mul_left_cancel₀ hbK
  rw [← map_mul, hby, hzab]

/-- For any DVR `O`, the cusp invariant ring `Q_{C, 0}(O) = FormalRingQ0 M U hU O` is integrally
closed (normal domain). -/
theorem isIntegrallyClosed_formalRingQ0_of_dvr {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsIntegrallyClosed (FormalRingQ0 M U hU O) := by
  let Q0 := FormalRingQ0 M U hU O
  let QS := FormalQSeries F M O
  have : IsDomain Q0 := isDomain_formalRingQ0
  have : IsDomain QS := isDomain_formalQSeries
  have : IsIntegrallyClosed QS := isIntegrallyClosed_formalQSeries_of_dvr
  rw [isIntegrallyClosed_iff (FractionRing Q0)]
  intro z hz
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Q0⁰ z
  have hb0 : (b : Q0) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hzab : algebraMap Q0 (FractionRing Q0) (b : Q0) * IsLocalization.mk' (FractionRing Q0) a b =
      algebraMap Q0 (FractionRing Q0) a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec (FractionRing Q0) a b
  let g_emb : Q0 →+* FractionRing QS := (algebraMap QS (FractionRing QS)).comp Q0.subtype
  have hg_inj : Function.Injective g_emb :=
    (IsFractionRing.injective QS (FractionRing QS)).comp Subtype.coe_injective
  let ψ : FractionRing Q0 →+* FractionRing QS := IsFractionRing.lift hg_inj
  have hψ_map : ∀ r : Q0, ψ (algebraMap Q0 (FractionRing Q0) r) = g_emb r :=
    fun r ↦ IsFractionRing.lift_algebraMap hg_inj r
  have hz_int : IsIntegral QS (ψ (IsLocalization.mk' (FractionRing Q0) a b)) := by
    obtain ⟨p, hp, hpeval⟩ := hz; refine ⟨p.map Q0.subtype, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g_emb = ψ.comp (algebraMap Q0 (FractionRing Q0)) :=
      RingHom.ext fun r ↦ (hψ_map r).symm
    change Polynomial.eval₂ g_emb (ψ (IsLocalization.mk' (FractionRing Q0) a b)) p = 0
    rw [hcomp, ← Polynomial.hom_eval₂, hpeval, map_zero]
  obtain ⟨x, hx⟩ := (isIntegrallyClosed_iff (FractionRing QS)).mp inferInstance hz_int
  have hmul : (b : Q0).1 * x = a.1 := by
    apply IsFractionRing.injective QS (FractionRing QS)
    have h1 := congrArg ψ hzab
    rw [map_mul, hψ_map, hψ_map] at h1
    change algebraMap QS _ (b : Q0).1 * ψ _ = algebraMap QS _ a.1 at h1
    rwa [← hx, ← map_mul] at h1
  have hx_mem : x ∈ Q0 := fun u ↦ by
    have h1 := congrArg (FormalQSeries.smulUnit u.1 (hU u.2)) hmul
    rw [map_mul, (b : Q0).2 u, a.2 u, ← hmul] at h1
    exact mul_left_cancel₀ (Subtype.coe_injective.ne hb0) h1
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  have hbK : algebraMap Q0 (FractionRing Q0) (b : Q0) ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 (FractionRing Q0))]
  apply mul_left_cancel₀ hbK
  rw [← map_mul, show (b : Q0) * ⟨x, hx_mem⟩ = a from Subtype.ext hmul, hzab]

end Lib.HilbertModularForms.Geometry.Compactification
