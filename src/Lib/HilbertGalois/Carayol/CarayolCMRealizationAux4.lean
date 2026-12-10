module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCentral
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Carayol.CarayolSplitSimilHecke
import Lib.HilbertGalois.Carayol.CarayolSimilUntwist

/-!
# Carayol CM Realization Helpers (Part 4): Split Completions & Auxiliary Place `w₁`

1. `surjective_carayolLocFieldIncl_of_star_ne`: at any `w : New.FinPlace E_d` with `star w ≠ w`,
   `carayolLocFieldIncl d w : LocField (w.below F) →+* LocField w` is surjective (and restricts
   surjectively to `LocInt (w.below F) →+* LocInt w`).
2. `exists_aux_split_place`: constructs `w₁` avoiding any finite set `S_avoid` with `star w₁ ≠ w₁`,
   `w₁.q = (w₁.below F).q`, `D.IsSplitAtFinPlace (w₁.below F)`, `HasSiblingPlace (w₁.below F)`,
   and `chiK d (w₁.below F).q.minFac = 1`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitCompletionAndAuxPlace

omit [IsTotallyReal F] in
private lemma carayolLocFieldIncl_isUniformInducing {d : ℕ} [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) :
    IsUniformInducing (carayolLocFieldIncl d w) := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := carayolLocFieldIncl d w
  obtain ⟨r, hr0, hr⟩ :=
    New.exists_v_locMap_eq_pow (algebraMap F (cmCompositum F d)) (rfl : w.below F = v)
  have hbas_v := Valued.hasBasis_uniformity (New.LocField v) (WithZero (Multiplicative ℤ))
  have hbas_w := (Valued.hasBasis_uniformity (New.LocField w) (WithZero (Multiplicative ℤ))).comap
    (Prod.map ι ι)
  refine ⟨Filter.HasBasis.ext hbas_w hbas_v (fun γ _ ↦ ?_) (fun δ _ ↦ ?_)⟩
  · have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
    obtain ⟨g₀, hg₀⟩ := WithZero.ne_zero_iff_exists.mp hγ_ne
    let k : ℤ := g₀.toAdd
    let n : ℤ := min (-1) (k - 1)
    let pv : New.LocField v := (New.uniformizer v).val ^ (-n)
    have hv_pv : Valued.v pv = WithZero.exp n := by
      rw [map_zpow₀, New.v_uniformizer]
      change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ (-n) =
        WithZero.coe (Multiplicative.ofAdd n)
      rw [← WithZero.coe_zpow, ← ofAdd_zsmul]; simp
    have hres_ne : Valued.v.restrict pv ≠ 0 := by
      intro h0
      have hlt : Valued.v (0 : New.LocField v) < Valued.v pv := by
        rw [map_zero, hv_pv, pos_iff_ne_zero]; exact WithZero.coe_ne_zero
      have hlt' := Valued.v.restrict_lt_iff.mpr hlt
      rw [h0, map_zero] at hlt'
      exact lt_irrefl 0 hlt'
    refine ⟨Units.mk0 (Valued.v.restrict pv) hres_ne, trivial, fun p hp ↦ ?_⟩
    have hp' : Valued.v (p.1 - p.2) < WithZero.exp n := by
      rw [← Valuation.map_sub_swap]
      have h1 : Valued.v.restrict (p.2 - p.1) < Valued.v.restrict pv := hp
      exact (Valued.v.restrict_lt_iff.mp h1).trans_eq hv_pv
    change Valued.v.restrict (ι p.2 - ι p.1) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, ← hg₀, Valuation.map_sub_swap, ← map_sub]
    change Valued.v (New.locMap (algebraMap F (cmCompositum F d)) rfl (p.1 - p.2)) < WithZero.exp k
    rw [hr]
    have hn_le : (WithZero.exp n : WithZero (Multiplicative ℤ)) ≤ 1 := by
      change WithZero.exp n ≤ WithZero.exp 0
      exact WithZero.exp_le_exp.mpr (min_le_left _ _ |>.trans (by omega))
    have hpow : Valued.v (p.1 - p.2) ^ r < (WithZero.exp n : WithZero (Multiplicative ℤ)) ^ r :=
      pow_lt_pow_left₀ hp' zero_le hr0
    refine hpow.trans_le ((pow_le_of_le_one zero_le hn_le hr0).trans ?_)
    exact WithZero.exp_le_exp.mpr ((min_le_right _ _).trans (by omega))
  · have hδ_ne : MonoidWithZeroHom.ValueGroup₀.embedding δ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr δ.ne_zero
    obtain ⟨g₀, hg₀⟩ := WithZero.ne_zero_iff_exists.mp hδ_ne
    let m : ℤ := g₀.toAdd
    let pw : New.LocField w := (New.uniformizer w).val ^ (-(r : ℤ) * m)
    have hpw_v : Valued.v pw = (WithZero.exp m) ^ r := by
      rw [map_zpow₀, New.v_uniformizer]
      change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ (-(r : ℤ) * m) =
        (WithZero.coe (Multiplicative.ofAdd m)) ^ r
      rw [← WithZero.coe_zpow, ← WithZero.coe_pow, ← ofAdd_zsmul, ← ofAdd_nsmul]
      simp [mul_comm]
    have hres_ne : Valued.v.restrict pw ≠ 0 := by
      intro h0
      have hlt : Valued.v (0 : New.LocField w) < Valued.v pw := by
        rw [map_zero, hpw_v, pos_iff_ne_zero]; exact pow_ne_zero r WithZero.coe_ne_zero
      have hlt' := Valued.v.restrict_lt_iff.mpr hlt
      rw [h0, map_zero] at hlt'
      exact lt_irrefl 0 hlt'
    refine ⟨Units.mk0 (Valued.v.restrict pw) hres_ne, trivial, fun p hp ↦ ?_⟩
    have hp' : Valued.v (ι p.1 - ι p.2) < (WithZero.exp m) ^ r := by
      rw [← Valuation.map_sub_swap]
      have h1 : Valued.v.restrict (ι p.2 - ι p.1) < Valued.v.restrict pw := hp
      exact (Valued.v.restrict_lt_iff.mp h1).trans_eq hpw_v
    change Valued.v.restrict (p.2 - p.1) < δ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, ← hg₀, Valuation.map_sub_swap]
    rw [← map_sub] at hp'
    change Valued.v (New.locMap (algebraMap F (cmCompositum F d)) rfl (p.1 - p.2)) <
      (WithZero.exp m) ^ r at hp'
    rw [hr] at hp'
    exact (pow_lt_pow_iff_left₀ zero_le zero_le hr0).mp hp'

/-- At any split place `w` (`star w ≠ w`), `carayolLocFieldIncl d w` is surjective and restricts
surjectively to `New.LocInt (w.below F) →+* New.LocInt w`. -/
theorem surjective_carayolLocFieldIncl_of_star_ne {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {w : New.FinPlace (cmCompositum F d)} (hstar : star w ≠ w) :
    Function.Surjective (carayolLocFieldIncl d w) ∧
      ∀ c ∈ New.LocInt w, ∃ c₀ ∈ New.LocInt (w.below F),
        carayolLocFieldIncl d w c₀ = c := by
  let E := cmCompositum F d
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := carayolLocFieldIncl d w
  let A : New.ClosurePlace := New.placeOver w
  have hwA : New.IsPlaceOver A w := New.FinPlace.isPlaceOver_placeOver (K := E) w
  have hvA : New.IsPlaceOver A v := fun x ↦ by
    change A.valuation (algebraMap F New.Ω x) < 1 ↔ x ∈ (w.below F).asIdeal
    rw [New.FinPlace.mem_comap, IsScalarTower.algebraMap_apply F E New.Ω]
    exact hwA (algebraMap (𝓞 F) (𝓞 E) x)
  obtain ⟨p, hp_fact, h_alg, j, ⟨h_emb⟩⟩ :=
    hvA.exists_isCompletionEmb (Γ := Gal(New.Ω / F))
  let α : E := sqrtNegDGen F d
  have hα_sq : α ^ 2 = -(d : E) := sqrtNegDGen_sq F d
  have hstar_α : star α = -α := cmCompositum_star_sqrtNegDGen d
  have hfix : ∀ g ∈ New.decompGroup Gal(New.Ω / F) A,
      g (algebraMap E New.Ω α) = algebraMap E New.Ω α := by
    intro g hg
    have hsq : g (algebraMap E New.Ω α) ^ 2 = algebraMap E New.Ω α ^ 2 := by
      rw [← map_pow, ← map_pow, hα_sq, map_neg, map_natCast, map_neg, map_natCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact hpos
    · exfalso
      let f₁ : E →ₐ[F] New.Ω :=
        { toRingHom := g.toRingHom.comp (algebraMap E New.Ω)
          commutes' := fun x ↦ by
            change g (algebraMap E New.Ω (algebraMap F E x)) = algebraMap F New.Ω x
            rw [← IsScalarTower.algebraMap_apply F E New.Ω]
            exact g.commutes x }
      let f₂ : E →ₐ[F] New.Ω :=
        { toRingHom := (algebraMap E New.Ω).comp (starRingAut : E ≃+* E).toRingHom
          commutes' := fun x ↦ by
            change algebraMap E New.Ω (star (algebraMap F E x)) = algebraMap F New.Ω x
            rw [cmCompositum_star_algebraMap, ← IsScalarTower.algebraMap_apply] }
      have hf_eq : ∀ x : E, f₁ x = f₂ x := by
        intro x
        rcases x with ⟨z₀, hx_sub⟩
        induction hx_sub using IntermediateField.adjoin_induction with
        | mem z hz =>
          have hzx : (⟨z, IntermediateField.subset_adjoin F {sqrtNegDOmega d} hz⟩ : E) = α :=
            Subtype.ext (Set.mem_singleton_iff.mp hz)
          change f₁ ⟨z, IntermediateField.subset_adjoin F {sqrtNegDOmega d} hz⟩ =
            f₂ ⟨z, IntermediateField.subset_adjoin F {sqrtNegDOmega d} hz⟩
          rw [hzx]
          change g (algebraMap E New.Ω α) = algebraMap E New.Ω (star α)
          rw [hneg, hstar_α, map_neg]
        | algebraMap c =>
          have hc : (⟨algebraMap F New.Ω c, (IntermediateField.algebraMap_mem _ c)⟩ : E) =
              algebraMap F E c := rfl
          rw [hc, f₁.commutes, f₂.commutes]
        | add a b ha hb iha ihb =>
          exact (f₁.map_add ⟨a, ha⟩ ⟨b, hb⟩).trans
            ((congrArg₂ (· + ·) iha ihb).trans (f₂.map_add ⟨a, ha⟩ ⟨b, hb⟩).symm)
        | mul a b ha hb iha ihb =>
          exact (f₁.map_mul ⟨a, ha⟩ ⟨b, hb⟩).trans
            ((congrArg₂ (· * ·) iha ihb).trans (f₂.map_mul ⟨a, ha⟩ ⟨b, hb⟩).symm)
        | inv a ha iha =>
          exact (map_inv₀ f₁ ⟨a, ha⟩).trans
            ((congrArg (·⁻¹) iha).trans (map_inv₀ f₂ ⟨a, ha⟩).symm)
      have hw_eq : w = star w := by
        apply IsDedekindDomain.HeightOneSpectrum.ext; ext x
        have hmem_inv (z : New.Ω) (hz : z ≠ 0) : A.valuation z < 1 ↔ z⁻¹ ∉ A := by
          have hmul : A.valuation z * A.valuation z⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hz, map_one]
          rw [← A.valuation_le_one_iff]
          constructor
          · intro hlt hinv
            have h1 : A.valuation z * A.valuation z⁻¹ < 1 := by
              calc A.valuation z * A.valuation z⁻¹
                  ≤ A.valuation z * 1 := mul_le_mul_of_nonneg_left hinv zero_le
                _ = A.valuation z := mul_one _
                _ < 1 := hlt
            rw [hmul] at h1; exact lt_irrefl _ h1
          · intro hninv
            rcases lt_or_ge (A.valuation z) 1 with hlt | hge
            · exact hlt
            · exfalso; apply hninv
              by_contra hnle
              have hlt' : 1 < A.valuation z⁻¹ := lt_of_not_ge hnle
              have h1 : 1 < A.valuation z * A.valuation z⁻¹ := by
                calc (1 : _) < A.valuation z⁻¹ := hlt'
                  _ = 1 * A.valuation z⁻¹ := (one_mul _).symm
                  _ ≤ A.valuation z * A.valuation z⁻¹ := mul_le_mul_of_nonneg_right hge zero_le
              rw [hmul] at h1; exact lt_irrefl _ h1
        have h1 : x ∈ w.asIdeal ↔ A.valuation (algebraMap E New.Ω x.1) < 1 := (hwA x).symm
        have h2 : A.valuation (algebraMap E New.Ω x.1) < 1 ↔
            A.valuation (g (algebraMap E New.Ω x.1)) < 1 := by
          by_cases hx0 : x = 0
          · rw [show algebraMap E New.Ω x.1 = algebraMap (𝓞 E) New.Ω x from rfl,
              hx0, map_zero, map_zero, map_zero]
            exact Iff.rfl
          · have hxE : (x : E) ≠ 0 := Subtype.coe_ne_coe.mpr hx0
            have hz0 : algebraMap E New.Ω x.1 ≠ 0 := (map_ne_zero _).mpr hxE
            have hgz0 : g (algebraMap E New.Ω x.1) ≠ 0 := (map_ne_zero g).mpr hz0
            rw [hmem_inv _ hz0, hmem_inv _ hgz0]
            have hinv_g : (g (algebraMap E New.Ω x.1))⁻¹ = g • (algebraMap E New.Ω x.1)⁻¹ :=
              (map_inv₀ g _).symm
            rw [hinv_g]
            exact not_iff_not.mpr ((New.mem_decompGroup_iff.mp hg) (algebraMap E New.Ω x.1)⁻¹).symm
        have h3 : g (algebraMap E New.Ω x.1) = algebraMap E New.Ω (star x).1 := hf_eq x.1
        rw [h1, h2, h3]
        exact (hwA (star x)).trans (New.mem_star_place (w := w)).symm
      exact hstar hw_eq.symm
  have hinv : ∀ g : New.decompGroup Gal(New.Ω / F) A,
      g • j (algebraMap E New.Ω α) = j (algebraMap E New.Ω α) := by
    intro g
    rw [← h_emb.equivariant g]
    exact congrArg j (hfix g.1 g.2)
  obtain ⟨y₀, hy₀⟩ := h_emb.isInvariant.isInvariant (j (algebraMap E New.Ω α)) hinv
  have hy₀_sq : y₀ ^ 2 = algebraMap F (New.LocField v) (-d) := by
    apply (algebraMap (New.LocField v) (PadicAlgCl p)).injective
    rw [map_pow, hy₀, ← map_pow j, ← map_pow (algebraMap E New.Ω), hα_sq]
    simp
  have hι_sq : ι y₀ ^ 2 = algebraMap E (New.LocField w) α ^ 2 := by
    rw [← map_pow, hy₀_sq, ← map_pow, hα_sq]
    simp
  have hα_range : algebraMap E (New.LocField w) α ∈ ι.range := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hι_sq with hpos | hneg
    · exact ⟨y₀, hpos⟩
    · exact ⟨-y₀, by rw [map_neg, hneg, neg_neg]⟩
  have hE_range : ∀ x : E, algebraMap E (New.LocField w) x ∈ ι.range := by
    intro x
    rcases x with ⟨z₀, hx_sub⟩
    induction hx_sub using IntermediateField.adjoin_induction with
    | mem z hz =>
      have hzx : (⟨z, IntermediateField.subset_adjoin F {sqrtNegDOmega d} hz⟩ : E) = α :=
        Subtype.ext (Set.mem_singleton_iff.mp hz)
      change algebraMap E (New.LocField w)
        (⟨z, IntermediateField.subset_adjoin F {sqrtNegDOmega d} hz⟩ : E) ∈ ι.range
      rw [hzx]; exact hα_range
    | algebraMap c =>
      have hc : (⟨algebraMap F New.Ω c, (IntermediateField.algebraMap_mem _ c)⟩ : E) =
          algebraMap F E c := rfl
      rw [hc]
      exact ⟨algebraMap F (New.LocField v) c, carayolLocFieldIncl_algebraMap d w c⟩
    | add a b ha hb iha ihb =>
      rw [show (⟨a + b, IntermediateField.add_mem _ ha hb⟩ : E) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl,
        map_add]
      exact ι.range.add_mem iha ihb
    | mul a b ha hb iha ihb =>
      rw [show (⟨a * b, IntermediateField.mul_mem _ ha hb⟩ : E) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
        map_mul]
      exact ι.range.mul_mem iha ihb
    | inv a ha iha =>
      obtain ⟨y, hy⟩ := iha
      refine ⟨y⁻¹, ?_⟩
      change ι y⁻¹ = algebraMap E (New.LocField w) ((⟨a, ha⟩ : E)⁻¹)
      rw [map_inv₀, map_inv₀, hy]
  have hclosed : IsClosed (ι.range : Set (New.LocField w)) :=
    (carayolLocFieldIncl_isUniformInducing w).isComplete_range.isClosed
  have hdense : DenseRange (algebraMap E (New.LocField w)) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 E) (K := E) (v := w)
  have hsurj : Function.Surjective ι := by
    intro c
    have hc : c ∈ closure (Set.range (algebraMap E (New.LocField w))) := hdense c
    exact Set.mem_range.mp (hclosed.closure_subset_iff.mpr
      (fun z hz ↦ by obtain ⟨x, rfl⟩ := hz; exact hE_range x) hc)
  refine ⟨hsurj, fun c hc ↦ ?_⟩
  obtain ⟨c₀, rfl⟩ := hsurj c
  obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : w.below F = v)
  refine ⟨c₀, New.mem_LocInt.mpr ?_, rfl⟩
  exact (pow_le_one_iff_of_nonneg zero_le hr0).mp <| by
    rw [← hr]; exact New.mem_LocInt.mp hc

/-- Chooses an auxiliary split place `w₁ : New.FinPlace E_d` avoiding any finite set `S_avoid`
(and `2, d, ℓ`), with `star w₁ ≠ w₁`, `w₁.q = (w₁.below F).q`, `D.IsSplitAtFinPlace (w₁.below F)`,
`HasSiblingPlace (w₁.below F)`, and `chiK d (w₁.below F).q.minFac = 1`. -/
theorem exists_aux_split_place {ℓ d : ℕ} [New.ThePrime ℓ] [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hdeg : 2 ≤ Module.finrank ℚ F)
    {D : QuatAlg F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    (S_avoid : Finset (New.FinPlace F)) :
    ∃ w₁ : New.FinPlace (cmCompositum F d),
      w₁.below F ∉ S_avoid ∧ (ℓ : 𝓞 F) ∉ (w₁.below F).asIdeal ∧
      D.IsSplitAtFinPlace (w₁.below F) ∧ HasSiblingPlace (w₁.below F) ∧
      star w₁ ≠ w₁ ∧ w₁.q = (w₁.below F).q ∧ New.chiK d (w₁.below F).q.minFac = 1 := by
  let E := cmCompositum F d
  have hdense := New.dense_of_mostFrobenii (E := E)
    (p := fun g ↦ ∃ y : New.FrobeniusDatum E, y.frob = g ∧
      y.place.below F ∉ S_avoid ∧ (ℓ : 𝓞 F) ∉ (y.place.below F).asIdeal ∧
      D.IsSplitAtFinPlace (y.place.below F) ∧ HasSiblingPlace (y.place.below F) ∧
      star y.place ≠ y.place ∧ y.place.q = (y.place.below F).q ∧
      New.chiK d (y.place.below F).q.minFac = 1)
    (by filter_upwards [carayol_cmSplit_mostFrobenii (ℓ := ℓ) (d := d) hdeg hram S_avoid] with y hy
        exact ⟨y, rfl, hy⟩)
  obtain ⟨_, y, _, hy⟩ := hdense.nonempty
  exact ⟨y.place, hy⟩

lemma carayolStarHalfPlaces_star_disjoint {d p : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) (hchi : New.chiK d p = 1)
    {wE : New.FinPlace (cmCompositum F d)} (hwE_p : (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal) :
    ∃ b : ℤ,
      ((p : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))) ∧
      IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) ∧
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) ∈ wE.asIdeal ∧
      star wE ∈ carayolStarHalfPlaces (F := F) (d := d) p b ∧
      ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b,
        star w' ∉ carayolStarHalfPlaces (F := F) (d := d) p b := by
  let E := cmCompositum F d
  obtain ⟨b, hdvd, hcop, hmem⟩ := exists_carayol_split_root_at_place (F := F) hp hchi hwE_p
  refine ⟨b, hdvd, hcop, hmem, ⟨?_, ?_⟩, fun w' hw' hstar ↦ ?_⟩
  · simpa [New.mem_star_place] using hwE_p
  · have hmem' : star (carayolHalfInt F d - (b : 𝓞 E)) ∈ (star wE).asIdeal := by
      simpa [New.mem_star_place] using hmem
    simpa [map_sub, map_intCast] using hmem'
  · have hβ_mem : carayolHalfInt F d - (b : 𝓞 E) ∈ w'.asIdeal := by
      have h1 : star (star (carayolHalfInt F d) - (b : 𝓞 E)) ∈ w'.asIdeal := by
        simpa [New.mem_star_place] using hstar.2
      simpa [map_sub, map_intCast, star_star] using h1
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (1 : 𝓞 E) ∈ w'.asIdeal := by
      rw [← huv]
      exact w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left u hβ_mem)
        (w'.asIdeal.mul_mem_left v hw'.2)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

end SplitCompletionAndAuxPlace

end Lib.HilbertGalois.Carayol
