module

public import Lib.AlgebraicGeometry.Degeneration.DVRNormedField
public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import TauCeti.RingTheory.Affinoid.Basic
import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeCompact
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Affinoid.NoetherNormalization
import TauCeti.RingTheory.Affinoid.SupSeminorm
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-!
# Discreteness of Period Lattice via Affinoid Noether Normalization

Proves `finite_spectralNorm_range_of_finrank_le`, `exists_norm_pow_eq_half_zpow_of_finrank_le`,
`exists_common_finite_ext`, `moduleFinite_of_norm_coord_injective`, and
`exists_delta_of_finite_norm_coords`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open IsLocalRing MvPowerSeries

section ValueGroupPigeonhole

/-- For any `D : ℕ` and `0 < a ≤ b`, only finitely many `t ∈ [a, b]` satisfy `t ^ n = (1/2)^k`
for some `1 ≤ n ≤ D` and `k : ℤ`. -/
theorem finite_spectralNorm_range_of_finrank_le (D : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    {t : ℝ | a ≤ t ∧ t ≤ b ∧
      ∃ (n : ℕ) (k : ℤ), 1 ≤ n ∧ n ≤ D ∧ t ^ n = (1 / 2 : ℝ) ^ k}.Finite := by
  let a₀ : ℝ := min 1 a; let b₀ : ℝ := max 1 b
  have ha₀ : 0 < a₀ := lt_min zero_lt_one ha
  obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one (pow_pos ha₀ D) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨K₁, hK₁⟩ :=
    exists_pow_lt_of_lt_one (inv_pos.mpr (pow_pos (lt_max_of_lt_left zero_lt_one : 0 < b₀) D))
      (by norm_num : (1 / 2 : ℝ) < 1)
  let S : Finset ℝ := ((Finset.Icc 1 D) ×ˢ (Finset.Icc (-(K₁ : ℤ)) (K₂ : ℤ))).image
    fun p : ℕ × ℤ ↦ ((1 / 2 : ℝ) ^ p.2) ^ (1 / (p.1 : ℝ))
  refine S.finite_toSet.subset fun t ⟨ht_a, ht_b, n, k, hn1, hnD, hpow⟩ ↦ ?_
  have ht_pos : 0 < t := ha.trans_le ht_a
  have hlo : a₀ ^ D ≤ (1 / 2 : ℝ) ^ k := hpow ▸
    (pow_le_pow_of_le_one ha₀.le (min_le_left _ _) hnD).trans
      ((pow_le_pow_left₀ ha₀.le (min_le_right _ _) n).trans (pow_le_pow_left₀ ha.le ht_a n))
  have hhi : (1 / 2 : ℝ) ^ k ≤ b₀ ^ D := hpow ▸
    (pow_le_pow_left₀ ht_pos.le ht_b n).trans
      ((pow_le_pow_left₀ (ha.le.trans hab) (le_max_right _ _) n).trans
        (pow_le_pow_right₀ (le_max_left _ _) hnD))
  have hk_hi : k ≤ (K₂ : ℤ) := by
    by_contra! hlt
    have hk_lt : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ (K₂ : ℤ) :=
      zpow_lt_zpow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
    rw [zpow_natCast] at hk_lt; linarith [hlo, hK₂]
  have hk_lo : -(K₁ : ℤ) ≤ k := by
    by_contra! hlt
    have hK₁_lt : (1 / 2 : ℝ) ^ (-(K₁ : ℤ)) < (1 / 2 : ℝ) ^ k :=
      zpow_lt_zpow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
    rw [zpow_neg, zpow_natCast] at hK₁_lt
    have hb_lt : b₀ ^ D < ((1 / 2 : ℝ) ^ K₁)⁻¹ :=
      (lt_inv_comm₀ (pow_pos (lt_max_of_lt_left zero_lt_one) D) (by positivity)).mpr hK₁
    linarith [hhi]
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(n, k),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnD⟩, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩⟩, ?_⟩)
  rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- Every nonzero element `x` in a finite extension `F / DVRFrac V E` of degree `≤ D` (with
`spectralNorm.normedField`) satisfies `‖x‖ ^ n = (1/2) ^ k` for some `1 ≤ n ≤ D` and `k : ℤ`. -/
theorem exists_norm_pow_eq_half_zpow_of_finrank_le {V E F : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E]
    [Field F] [Algebra (DVRFrac V E) F] [Module.Finite (DVRFrac V E) F]
    {D : ℕ} (hFD : Module.finrank (DVRFrac V E) F ≤ D) {x : F} (hx : x ≠ 0) :
    let : NormedField F := spectralNorm.normedField (DVRFrac V E) F
    ∃ (n : ℕ) (k : ℤ), 1 ≤ n ∧ n ≤ D ∧ ‖x‖ ^ n = (1 / 2 : ℝ) ^ k := by
  let : NormedField F := spectralNorm.normedField (DVRFrac V E) F
  let : NormedAlgebra (DVRFrac V E) F := spectralNorm.normedAlgebra (DVRFrac V E) F
  have halg : IsAlgebraic (DVRFrac V E) x := Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨k, hk⟩ := exists_norm_eq_half_zpow_dvrFrac
    (Units.mk0 _ (minpoly.coeff_zero_ne_zero halg.isIntegral hx))
  refine ⟨(minpoly (DVRFrac V E) x).natDegree, k, minpoly.natDegree_pos halg.isIntegral,
    (minpoly.natDegree_le x).trans hFD, ?_⟩
  rw [NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero (DVRFrac V E) halg]; exact hk

end ValueGroupPigeonhole

section CommonExtension

/-- Any two finite field extensions `F₁, F₂` of `K` embed into a common finite field extension
`F / K`. -/
theorem exists_common_finite_ext (K : Type*) [Field K] (F₁ F₂ : Type)
    [Field F₁] [Field F₂] [Algebra K F₁] [Algebra K F₂]
    [Module.Finite K F₁] [Module.Finite K F₂] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Module.Finite K F),
      Nonempty ((F₁ →ₐ[K] F) × (F₂ →ₐ[K] F)) := by
  classical
  have : Nontrivial (TensorProduct K F₁ F₂) := inferInstance
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct K F₁ F₂)
  let F : Type := (TensorProduct K F₁ F₂) ⧸ M; let : Field F := Ideal.Quotient.field M
  have : Module.Finite K F :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K M).toLinearMap Ideal.Quotient.mk_surjective
  exact ⟨F, inferInstance, inferInstance, inferInstance,
    ⟨((Ideal.Quotient.mkₐ K M).comp Algebra.TensorProduct.includeLeft,
      (Ideal.Quotient.mkₐ K M).comp Algebra.TensorProduct.includeRight)⟩⟩

end CommonExtension

section AffinoidDiscreteness

private theorem ker_isMaximal_of_algHom_field {K A F : Type*} [Field K] [CommRing A] [Algebra K A]
    [Field F] [Algebra K F] [Module.Finite K F] (ψ : A →ₐ[K] F) :
    (RingHom.ker ψ.toRingHom).IsMaximal := by
  let m := RingHom.ker ψ.toRingHom
  have : IsDomain (A ⧸ m) := (Ideal.Quotient.isDomain_iff_prime m).mpr (RingHom.ker_isPrime _)
  let q : A ⧸ m →ₐ[K] F :=
    { toRingHom := RingHom.kerLift ψ.toRingHom
      commutes' c := (by
        rw [RingHom.toFun_eq_coe, ← Ideal.Quotient.mk_algebraMap, RingHom.kerLift_mk,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ.commutes]) }
  have : Module.Finite K (A ⧸ m) :=
    Module.Finite.of_injective q.toLinearMap (RingHom.kerLift_injective ψ.toRingHom)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mpr (IsField.of_isDomain_of_finite K _)

/-- Pointwise evaluation of a polyannulus coordinate `X_i` into a finite field extension `F / K`
lies in `[r.ρ i, r.R i]`. -/
theorem norm_polyannulus_coord_mem_Icc {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r : PolyannulusRadii g}
    (hAr : TauCeti.IsAffinoidAlgebra K (Polyannulus K g r))
    {F : Type*} [Field F] [Algebra K F] [Module.Finite K F]
    (ψ : Polyannulus K g r →ₐ[K] F) (i : Fin g) :
    let : NormedField F := spectralNorm.normedField K F
    r.ρ i ≤ ‖ψ (Polyannulus.monomial r (Pi.single i 1) 1)‖ ∧
      ‖ψ (Polyannulus.monomial r (Pi.single i 1) 1)‖ ≤ r.R i := by
  let : NormedField F := spectralNorm.normedField K F
  let : NormedAlgebra K F := spectralNorm.normedAlgebra K F
  let x : MaximalSpectrum (Polyannulus K g r) :=
    ⟨RingHom.ker ψ.toRingHom, ker_isMaximal_of_algHom_field ψ⟩
  have hbound (f : Polyannulus K g r) : ‖ψ f‖ ≤ ‖f‖ := by
    rw [TauCeti.norm_eq_spectralNorm K (Algebra.IsAlgebraic.isAlgebraic _),
      ← TauCeti.pointNorm_eq_spectralNorm (x := x) le_rfl f]
    exact hAr.pointNorm_le_norm x f
  let xi : Polyannulus K g r := Polyannulus.monomial r (Pi.single i 1) 1
  let xi_inv : Polyannulus K g r := Polyannulus.monomial r (Pi.single i (-1)) 1
  have hw_single (z : ℤ) :
      polyannulusWeight r.ρ r.R (Pi.single i z) = (if 0 ≤ z then r.R i else r.ρ i) ^ z :=
    (Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans (by simp)
  have hmul : xi * xi_inv = 1 := by
    dsimp [xi, xi_inv]; rw [Polyannulus.monomial_mul, mul_one, ← Polyannulus.monomial_zero_one]
    congr 1; ext j; by_cases hj : j = i <;> simp [hj]
  have hxi_ne : ψ xi ≠ 0 := fun h0 ↦ by have := congrArg ψ hmul; simp [h0] at this
  have hinv_eq : ψ xi_inv = (ψ xi)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one])
  have hhi : ‖ψ xi‖ ≤ r.R i := by
    simpa [xi, Polyannulus.norm_monomial, hw_single 1] using hbound xi
  have hlo_inv : (‖ψ xi‖)⁻¹ ≤ (r.ρ i)⁻¹ := by
    simpa [xi_inv, hinv_eq, norm_inv, Polyannulus.norm_monomial, hw_single (-1)] using hbound xi_inv
  exact ⟨(inv_le_inv₀ (norm_pos_iff.mpr hxi_ne) (r.pos i)).mp hlo_inv, hhi⟩

/-- Any finite-dimensional commutative `K`-algebra has finite maximal spectrum. -/
theorem finite_maximalSpectrum_of_moduleFinite (K B : Type*) [Field K] [CommRing B]
    [Algebra K B] [Module.Finite K B] : Finite (MaximalSpectrum B) := by
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  have := (IsArtinianRing.setOfPred_isMaximal_finite B).to_subtype
  exact Finite.of_injective (fun x : MaximalSpectrum B ↦ (⟨x.asIdeal, x.isMaximal⟩ :
    {I : Ideal B // I.IsMaximal})) fun _ _ h ↦ MaximalSpectrum.ext (congrArg Subtype.val h)

private lemma finite_tate_fin_zero (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Module.Finite K (IsRestricted.subring (R := K) (fun _ : Fin 0 ↦ 1)) := by
  refine Module.Finite.of_surjective (Algebra.linearMap K _) fun f ↦
    ⟨constantCoeff f.1, Subtype.ext <| MvPowerSeries.ext fun t ↦ ?_⟩
  rw [Subsingleton.elim t 0]; simp [coe_algebraMap_isRestrictedSubring, coeff_C]

private lemma mkₐ_comp_of_comap_eq_ker {K T B : Type*} [Field K] [CommRing T] [CommRing B]
    [Algebra K T] [Algebra K B] (ψ : T →ₐ[K] B) (ev : T →ₐ[K] K) (m : Ideal B)
    (hm : m.comap ψ = RingHom.ker ev.toRingHom) (c : T) :
    Ideal.Quotient.mkₐ K m (ψ c) = algebraMap K (B ⧸ m) (ev c) := by
  rw [← sub_eq_zero]
  change Ideal.Quotient.mk m (ψ c) - Ideal.Quotient.mk m (algebraMap K B (ev c)) = 0
  rw [← map_sub, ← ψ.commutes (ev c), ← map_sub]
  refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
  change c - algebraMap K T (ev c) ∈ m.comap ψ
  rw [hm, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AlgHom.commutes]; simp

private lemma finrank_quotient_le_of_finite_comap {K T B : Type*} [Field K] [CommRing T]
    [CommRing B] [Algebra K T] [Algebra K B] (ψ : T →ₐ[K] B)
    (ev : T →ₐ[K] K) (m : Ideal B) [m.IsMaximal]
    (hm : m.comap ψ = RingHom.ker ev.toRingHom) (S : Finset B)
    (hS : @Submodule.span T B _ _ ψ.toRingHom.toAlgebra.toModule (S : Set B) = ⊤) :
    Module.finrank K (B ⧸ m) ≤ S.card := by
  classical
  let : Algebra T B := ψ.toRingHom.toAlgebra
  let : Field (B ⧸ m) := Ideal.Quotient.field m
  let q : B →ₐ[K] B ⧸ m := Ideal.Quotient.mkₐ K m
  have hspan : Submodule.span K (S.image q : Set (B ⧸ m)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K m y
    refine Submodule.span_induction (p := fun z _ ↦ q z ∈ Submodule.span K (S.image q : Set _))
      (fun s hs ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem q hs)))
      (by simp) (fun x y _ _ hx hy ↦ by simpa [map_add] using Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ ?_) (hS ▸ Submodule.mem_top : b ∈ Submodule.span T (S : Set B))
    have hsmul : q (c • x) = (ev c) • q x := by
      change q (ψ c * x) = _
      rw [map_mul, mkₐ_comp_of_comap_eq_ker ψ ev m hm c, Algebra.smul_def]
    rw [hsmul]
    exact Submodule.smul_mem _ _ hx
  have hle : Module.finrank K (B ⧸ m) ≤ (S.image q : Set (B ⧸ m)).toFinset.card := by
    rw [← finrank_top K (B ⧸ m), ← hspan]
    exact finrank_span_le_card _
  exact hle.trans (by simpa using Finset.card_image_le)

/-- **Main finiteness theorem**: if a `K`-affinoid algebra `B` (`K = DVRFrac V E`) receives
`φ : Polyannulus K g r →ₐ[K] B` such that the norm tuple of `φ(X_i)` separates `K`-algebra maps
`B →ₐ[K] F` into all finite extensions `F / K`, then `Module.Finite K B` and
`Finite (MaximalSpectrum B)`. -/
theorem moduleFinite_of_norm_coord_injective {V E : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E]
    {g : ℕ} {r : PolyannulusRadii g}
    (hAr : TauCeti.IsAffinoidAlgebra (DVRFrac V E) (Polyannulus (DVRFrac V E) g r))
    (B : Type) [CommRing B] [Algebra (DVRFrac V E) B]
    (hB : TauCeti.IsAffinoidAlgebra (DVRFrac V E) B)
    (φ : Polyannulus (DVRFrac V E) g r →ₐ[DVRFrac V E] B)
    (h_inj : ∀ (F : Type) [Field F] [Algebra (DVRFrac V E) F] [Module.Finite (DVRFrac V E) F],
      let : NormedField F := spectralNorm.normedField (DVRFrac V E) F
      ∀ (p₁ p₂ : B →ₐ[DVRFrac V E] F),
        (∀ i : Fin g, ‖p₁ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖ =
          ‖p₂ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖) → p₁ = p₂) :
    Module.Finite (DVRFrac V E) B ∧ Finite (MaximalSpectrum B) := by
  classical
  let K := DVRFrac V E
  suffices hfin : Module.Finite K B from ⟨hfin, finite_maximalSpectrum_of_moduleFinite K B⟩
  cases subsingleton_or_nontrivial B with
  | inl _ => exact ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩
  | inr _ =>
    obtain ⟨d, ψ, hψ_inj, hψ_fin⟩ := hB.exists_finite_injective
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · let : Algebra (IsRestricted.subring (R := K) (fun _ : Fin 0 ↦ 1)) B :=
        ψ.toRingHom.toAlgebra
      have : IsScalarTower K (IsRestricted.subring (R := K) (fun _ : Fin 0 ↦ 1)) B :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
      have : Module.Finite K (IsRestricted.subring (R := K) (fun _ : Fin 0 ↦ 1)) :=
        finite_tate_fin_zero K
      have : Module.Finite (IsRestricted.subring (R := K) (fun _ : Fin 0 ↦ 1)) B := hψ_fin
      exact Module.Finite.trans (IsRestricted.subring (R := K) (fun _ : Fin 0 ↦ 1)) B
    · exfalso
      let T := IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)
      let : Algebra T B := ψ.toRingHom.toAlgebra
      have : Module.Finite T B := hψ_fin
      have hψ_int : ψ.toRingHom.IsIntegral := (Algebra.IsIntegral.of_finite T B).isIntegral
      obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := T) (M := B)
      let D : ℕ := S.card + 1
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
      let π : K := algebraMap V K ϖ
      have hπ : ‖π‖ = (1 / 2 : ℝ) := norm_uniformizer_eq hϖ
      let a : ℕ → K := fun n ↦ π ^ n
      have ha_le : ∀ n, ‖a n‖ ≤ 1 := fun n ↦ by
        rw [norm_pow, hπ]; exact pow_le_one₀ (by norm_num) (by norm_num)
      let ev : ℕ → T →ₐ[K] K := fun n ↦
        { toRingHom := restrictedEval₂ (RingHom.id K)
            (fun j : Fin d ↦ if j = ⟨0, hd⟩ then a n else 0) (fun _ ↦ le_rfl)
            fun j ↦ by split_ifs; exacts [ha_le n, by simp]
          commutes' c := restrictedEval₂_algebraMap _ _ _ _ c }
      have hm_max : ∀ n, (RingHom.ker (ev n).toRingHom).IsMaximal := fun n ↦
        RingHom.ker_isMaximal_of_surjective (ev n).toRingHom fun c ↦
          ⟨algebraMap K T c, (ev n).commutes c⟩
      have hsurj := hB.maximalSpectrumComap_surjective ψ hψ_int hψ_inj
      choose M hM using fun n ↦ hsurj ⟨RingHom.ker (ev n).toRingHom, hm_max n⟩
      have hM_comap : ∀ n, (M n).asIdeal.comap ψ = RingHom.ker (ev n).toRingHom := fun n ↦ by
        simpa [TauCeti.IsAffinoidAlgebra.maximalSpectrumComap_asIdeal] using
          congrArg MaximalSpectrum.asIdeal (hM n)
      have hdeg : ∀ n, let : Field (B ⧸ (M n).asIdeal) := Ideal.Quotient.field (M n).asIdeal;
          Module.finrank K (B ⧸ (M n).asIdeal) ≤ D := fun n ↦
        (finrank_quotient_le_of_finite_comap ψ (ev n) (M n).asIdeal
          (hM_comap n) S hS).trans (Nat.le_succ _)
      let Tvals (i : Fin g) : Set ℝ := {t : ℝ | r.ρ i ≤ t ∧ t ≤ r.R i ∧
        ∃ (n : ℕ) (k : ℤ), 1 ≤ n ∧ n ≤ D ∧ t ^ n = (1 / 2 : ℝ) ^ k}
      have : Finite (∀ i : Fin g, Tvals i) :=
        let _ (i : Fin g) := (finite_spectralNorm_range_of_finrank_le D (r.pos i) (r.le i)).to_subtype
        Pi.finite
      let coordNorms (n : ℕ) (i : Fin g) : ℝ :=
        let : Field (B ⧸ (M n).asIdeal) := Ideal.Quotient.field _
        have : Module.Finite K (B ⧸ (M n).asIdeal) := hB.finite_quotient_of_isMaximal _
        let : NormedField (B ⧸ (M n).asIdeal) := spectralNorm.normedField K _
        ‖Ideal.Quotient.mkₐ K (M n).asIdeal (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖
      have hmem (n : ℕ) (i : Fin g) : coordNorms n i ∈ Tvals i := by
        let : Field (B ⧸ (M n).asIdeal) := Ideal.Quotient.field _
        have : Module.Finite K (B ⧸ (M n).asIdeal) := hB.finite_quotient_of_isMaximal _
        let : NormedField (B ⧸ (M n).asIdeal) := spectralNorm.normedField K _
        have hIcc := norm_polyannulus_coord_mem_Icc hAr ((Ideal.Quotient.mkₐ K (M n).asIdeal).comp φ) i
        have hne0 : Ideal.Quotient.mkₐ K (M n).asIdeal
            (φ (Polyannulus.monomial r (Pi.single i 1) 1)) ≠ 0 := by
          rw [← norm_pos_iff]; exact (r.pos i).trans_le hIcc.1
        exact ⟨hIcc.1, hIcc.2, exists_norm_pow_eq_half_zpow_of_finrank_le (hdeg n) hne0⟩
      obtain ⟨n₁, n₂, hne, heq⟩ :=
        Finite.exists_ne_map_eq_of_infinite fun n i ↦ (⟨coordNorms n i, hmem n i⟩ : Tvals i)
      let F₁ := B ⧸ (M n₁).asIdeal; let F₂ := B ⧸ (M n₂).asIdeal
      let : Field F₁ := Ideal.Quotient.field _; let : Field F₂ := Ideal.Quotient.field _
      have : Module.Finite K F₁ := hB.finite_quotient_of_isMaximal _
      have : Module.Finite K F₂ := hB.finite_quotient_of_isMaximal _
      obtain ⟨F, _, _, _, ⟨ι₁, ι₂⟩⟩ := exists_common_finite_ext K F₁ F₂
      let : NormedField F₁ := spectralNorm.normedField K F₁; let : NormedField F₂ := spectralNorm.normedField K F₂
      let : NormedField F := spectralNorm.normedField K F
      let : NormedAlgebra K F₁ := spectralNorm.normedAlgebra K F₁; let : NormedAlgebra K F₂ := spectralNorm.normedAlgebra K F₂
      let : NormedAlgebra K F := spectralNorm.normedAlgebra K F
      let p₁ : B →ₐ[K] F := ι₁.comp (Ideal.Quotient.mkₐ K (M n₁).asIdeal)
      let p₂ : B →ₐ[K] F := ι₂.comp (Ideal.Quotient.mkₐ K (M n₂).asIdeal)
      have hp_eq : p₁ = p₂ := h_inj F p₁ p₂ fun i ↦ by
        rw [show ‖p₁ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖ = coordNorms n₁ i from
            ι₁.isometry.norm_map_of_map_zero (map_zero _) _,
          show ‖p₂ (φ (Polyannulus.monomial r (Pi.single i 1) 1))‖ = coordNorms n₂ i from
            ι₂.isometry.norm_map_of_map_zero (map_zero _) _]
        exact congrArg Subtype.val (congrFun heq i)
      let X₀ : T := ⟨MvPowerSeries.X ⟨0, hd⟩, isRestricted_X _ _⟩
      have hevX (n : ℕ) : ev n X₀ = a n := by
        change restrictedEval₂ _ _ _ _ ⟨MvPowerSeries.X ⟨0, hd⟩, isRestricted_X _ _⟩ = a n
        rw [restrictedEval₂_X]; simp
      have ha_eq : algebraMap K F (a n₁) = algebraMap K F (a n₂) := by
        have h := congrArg (fun p : B →ₐ[K] F ↦ p (ψ X₀)) hp_eq
        dsimp [p₁, p₂] at h
        rwa [mkₐ_comp_of_comap_eq_ker ψ (ev n₁) (M n₁).asIdeal (hM_comap n₁) X₀,
          mkₐ_comp_of_comap_eq_ker ψ (ev n₂) (M n₂).asIdeal (hM_comap n₂) X₀,
          hevX n₁, hevX n₂, AlgHom.commutes, AlgHom.commutes] at h
      have hnorm_eq : (1 / 2 : ℝ) ^ n₁ = (1 / 2 : ℝ) ^ n₂ := by
        simpa [a, norm_pow, hπ] using congrArg norm ((algebraMap K F).injective ha_eq)
      exact hne ((pow_right_strictAnti₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).injective hnorm_eq)

end AffinoidDiscreteness

section DeltaIsolation

/-- Given finitely many `K`-algebras `B α` (`α : Fin M`), each with finite maximal spectrum, and
`φ α : Polyannulus K g r →ₐ[K] B α`, there exists `δ' ∈ (0, 1)` such that any coordinate
evaluation in `[δ', δ'⁻¹]` into any finite extension `F / K` actually has norm `1`. -/
theorem exists_delta_of_finite_norm_coords {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g M : ℕ} {r : PolyannulusRadii g}
    (B : Fin M → Type*) [∀ α, CommRing (B α)] [∀ α, Algebra K (B α)]
    [∀ α, Finite (MaximalSpectrum (B α))]
    (φ : ∀ α, Polyannulus K g r →ₐ[K] B α) :
    ∃ δ' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (α : Fin M) (F : Type*) [Field F] [Algebra K F] [Module.Finite K F],
        let : NormedField F := spectralNorm.normedField K F
        ∀ (p : B α →ₐ[K] F),
          (∀ i : Fin g, δ' ≤ ‖p (φ α (Polyannulus.monomial r (Pi.single i 1) 1))‖ ∧
            ‖p (φ α (Polyannulus.monomial r (Pi.single i 1) 1))‖ ≤ δ'⁻¹) →
          ∀ i : Fin g, ‖p (φ α (Polyannulus.monomial r (Pi.single i 1) 1))‖ = 1 := by
  classical
  have := fun α ↦ Fintype.ofFinite (MaximalSpectrum (B α))
  let bad : Finset ℝ := ((Finset.univ.biUnion fun α : Fin M ↦
    Finset.univ.biUnion fun x : MaximalSpectrum (B α) ↦ Finset.univ.image fun i : Fin g ↦
      TauCeti.pointNorm K x (φ α (Polyannulus.monomial r (Pi.single i 1) 1))).filter
    fun t ↦ 0 < t ∧ t ≠ 1).image fun t ↦ min t t⁻¹
  have hδ : ∃ δ' ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ bad, s < δ' := by
    by_cases hne : bad.Nonempty
    · obtain ⟨t, ht, hst⟩ := Finset.mem_image.mp (Finset.max'_mem bad hne)
      obtain ⟨_, ht0, ht1⟩ := Finset.mem_filter.mp ht
      have hs₀_pos : 0 < bad.max' hne := hst ▸ lt_min ht0 (inv_pos.mpr ht0)
      have hs₀_lt : bad.max' hne < 1 := hst ▸ by
        rcases lt_or_gt_of_ne ht1 with h | h
        · exact (min_le_left _ _).trans_lt h
        · exact (min_le_right _ _).trans_lt (inv_lt_one_of_one_lt₀ h)
      exact ⟨(bad.max' hne + 1) / 2, ⟨by linarith, by linarith⟩,
        fun s hs ↦ (Finset.le_max' bad s hs).trans_lt (by linarith)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s hs ↦ by simp [hne] at hs⟩
  obtain ⟨δ', ⟨hδ0, hδ1⟩, hδ_gt⟩ := hδ
  refine ⟨δ', ⟨hδ0, hδ1⟩, fun α F _ _ _ p hp i ↦ ?_⟩
  let : NormedField F := spectralNorm.normedField K F
  let : NormedAlgebra K F := spectralNorm.normedAlgebra K F
  let m := RingHom.ker p.toRingHom
  have hm : m.IsMaximal := ker_isMaximal_of_algHom_field p
  let X_i : Polyannulus K g r := Polyannulus.monomial r (Pi.single i 1) 1
  have ht_eq : ‖p (φ α X_i)‖ = TauCeti.pointNorm K ⟨m, hm⟩ (φ α X_i) := by
    rw [TauCeti.norm_eq_spectralNorm K (Algebra.IsAlgebraic.isAlgebraic _),
      TauCeti.pointNorm_eq_spectralNorm (x := ⟨m, hm⟩) le_rfl (φ α X_i)]
  have ht_pos : 0 < ‖p (φ α X_i)‖ := norm_pos_iff.mpr
    ((Polyannulus.isUnit_monomial r (Pi.single i 1) one_ne_zero).map (p.comp (φ α)).toRingHom).ne_zero
  by_contra ht1
  have hs_lt := hδ_gt _ <| Finset.mem_image.mpr ⟨‖p (φ α X_i)‖, Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ht_eq.symm⟩⟩⟩, ht_pos, ht1⟩, rfl⟩
  rcases lt_or_gt_of_ne ht1 with h | h
  · rw [min_eq_left (h.le.trans ((one_le_inv₀ ht_pos).mpr h.le))] at hs_lt
    linarith [(hp i).1]
  · rw [min_eq_right ((inv_le_one_of_one_le₀ h.le).trans h.le)] at hs_lt
    linarith [(hp i).2, (inv_lt_comm₀ ht_pos hδ0).mp hs_lt]

end DeltaIsolation

end Lib.AlgebraicGeometry.Degeneration
