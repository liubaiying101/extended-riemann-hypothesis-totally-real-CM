module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicLaurent
public import TauCeti.Analysis.Normed.Ring.UnitBall
import Mathlib.Tactic.Lemma

/-!
# Contractive Unit-Ball Reduction Modulo `ϖ^(n+1)`

Provides `vToOF` (`V →+* Subring.unitClosedBall F`) and the comparison lemmas
`qP_unitTorusInt_mod_eq` and `laurentAwayBall_mod_eq` modulo `ϖ^(n+1)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti Filter
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section UnitBallMod

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field E] [Algebra V E] [IsFractionRing V E]
  {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F]

def vToOF : V →+* Subring.unitClosedBall F where
  toFun v := ⟨algebraMap (DVRFrac V E) F (algebraMap V (DVRFrac V E) v), by
    rw [Subring.mem_unitClosedBall, norm_algebraMap']; exact norm_algebraMap_le_one v⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

lemma norm_vToOF_ϖ {ϖ : V} (hϖ : Irreducible ϖ) :
    ‖((vToOF (V := V) (E := E) (F := F) ϖ : Subring.unitClosedBall F) : F)‖ = 1 / 2 := by
  change ‖algebraMap (DVRFrac V E) F (algebraMap V (DVRFrac V E) ϖ)‖ = 1 / 2
  rw [norm_algebraMap', norm_uniformizer_eq hϖ]

lemma vToOF_ϖ_mem_maximalIdeal {ϖ : V} (hϖ : Irreducible ϖ) :
    vToOF (V := V) (E := E) (F := F) ϖ ∈ IsLocalRing.maximalIdeal (Subring.unitClosedBall F) := by
  rw [TauCeti.maximalIdeal_unitClosedBall, TauCeti.mem_unitBallIdeal, norm_vToOF_ϖ hϖ]; norm_num

lemma mem_span_vToOF_pow_of_norm_le {ϖ : V} (hϖ : Irreducible ϖ) (n : ℕ) (y : Subring.unitClosedBall F)
    (hy : ‖(y : F)‖ ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    y ∈ Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set (Subring.unitClosedBall F)) := by
  let πF : F := ((vToOF (V := V) (E := E) (F := F) ϖ : Subring.unitClosedBall F) : F)
  have hπF : ‖πF‖ = 1 / 2 := norm_vToOF_ϖ hϖ
  have hπF_ne : πF ≠ 0 := norm_ne_zero_iff.mp (by rw [hπF]; norm_num)
  have hdiv : ‖(y : F) / πF ^ (n + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, hπF]; exact div_le_one_of_le₀ hy (by positivity)
  refine Ideal.mem_span_singleton'.mpr ⟨⟨(y : F) / πF ^ (n + 1), Subring.mem_unitClosedBall.mpr hdiv⟩,
    Subtype.ext (div_mul_cancel₀ (y : F) (pow_ne_zero (n + 1) hπF_ne))⟩

lemma vToOF_pow_sep {ϖ : V} (hϖ : Irreducible ϖ) (y : Subring.unitClosedBall F)
    (hy : ∀ n : ℕ, y ∈ Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} :
      Set (Subring.unitClosedBall F))) : y = 0 := by
  refine Subtype.ext (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hy n)
  have hle : ‖(y : F)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [← hr, Subring.coe_mul, Subring.coe_pow]
    calc ‖(r : F) * ((vToOF ϖ : Subring.unitClosedBall F) : F) ^ (n + 1)‖
        ≤ ‖(r : F)‖ * ‖((vToOF ϖ : Subring.unitClosedBall F) : F)‖ ^ (n + 1) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ (n + 1)) (norm_nonneg _))
      _ ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [norm_vToOF_ϖ hϖ]; exact mul_le_mul_of_nonneg_right (Subring.mem_unitClosedBall.mp r.2) (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := one_mul _
  exact hle.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)).trans (by linarith))

end UnitBallMod

section ContractiveModTrunc

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ} {ϖ : V} (hϖ : Irreducible ϖ)
  {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra (DVRFrac V E) F]

def unitOFOfPolyHom
    (qP : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] F)
    (hqP : ∀ u : UnitTorusInt V E g, ‖qP u.1‖ ≤ 1) (m : Fin g → ℤ) :
    (Subring.unitClosedBall F)ˣ :=
  let u1 : UnitTorusInt V E g :=
    ⟨Polyannulus.monomial (PolyannulusRadii.unit g) m 1, by
      change ‖Polyannulus.monomial (PolyannulusRadii.unit g) m 1‖ ≤ 1
      rw [Polyannulus.norm_monomial, norm_one]
      change 1 * polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) m ≤ 1
      rw [polyannulusWeight_one, mul_one]⟩
  let u2 : UnitTorusInt V E g :=
    ⟨Polyannulus.monomial (PolyannulusRadii.unit g) (-m) 1, by
      change ‖Polyannulus.monomial (PolyannulusRadii.unit g) (-m) 1‖ ≤ 1
      rw [Polyannulus.norm_monomial, norm_one]
      change 1 * polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) (-m) ≤ 1
      rw [polyannulusWeight_one, mul_one]⟩
  have hmul : qP u1.1 * qP u2.1 = 1 := by
    rw [← map_mul, show u1.1 * u2.1 = 1 from by
      simp [u1, u2, Polyannulus.monomial_mul, Polyannulus.monomial_zero_one], map_one]
  ⟨⟨qP u1.1, Subring.mem_unitClosedBall.mpr (hqP u1)⟩,
   ⟨qP u2.1, Subring.mem_unitClosedBall.mpr (hqP u2)⟩,
   Subtype.ext hmul, Subtype.ext (by rw [mul_comm]; exact hmul)⟩

def truncEvalRingHom (n : ℕ)
    (qP : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] F)
    (hqP : ∀ u : UnitTorusInt V E g, ‖qP u.1‖ ≤ 1) :
    MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)) →+*
      (Subring.unitClosedBall F ⧸
        Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set (Subring.unitClosedBall F))) :=
  let O := Subring.unitClosedBall F
  let In : Ideal O := Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set O)
  let qk := Ideal.Quotient.mk In
  let τ : TruncRing ϖ n →+* O ⧸ In :=
    Ideal.Quotient.lift (Ideal.span ({ϖ ^ (n + 1)} : Set V)) (qk.comp (vToOF (V := V) (E := E) (F := F)))
      (fun a ha ↦ by
        rw [Ideal.mem_span_singleton] at ha; obtain ⟨r, rfl⟩ := ha
        change qk (vToOF (ϖ ^ (n + 1) * r)) = 0
        rw [map_mul, map_pow, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul])
  let evalCharHom : Multiplicative (Fin g →₀ ℤ) →* (O ⧸ In)ˣ :=
    { toFun := fun m ↦ Units.map qk.toMonoidHom (unitOFOfPolyHom qP hqP (torusIndexEquiv g m))
      map_one' := Units.ext (by
        have h1 : (unitOFOfPolyHom qP hqP (torusIndexEquiv g 1) : O) = 1 := Subtype.ext (by
          change qP (Polyannulus.monomial _ 0 1) = 1; simp [Polyannulus.monomial_zero_one])
        change qk (unitOFOfPolyHom qP hqP (torusIndexEquiv g 1) : O) = 1; rw [h1, map_one])
      map_mul' := fun m₁ m₂ ↦ Units.ext (by
        change qk _ = qk _ * qk _; rw [← map_mul]; congr 1; apply Subtype.ext
        change qP (Polyannulus.monomial _ (torusIndexEquiv g m₁ + torusIndexEquiv g m₂) 1) =
          qP (Polyannulus.monomial _ (torusIndexEquiv g m₁) 1) * qP (Polyannulus.monomial _ (torusIndexEquiv g m₂) 1)
        rw [← map_mul, Polyannulus.monomial_mul, mul_one]) }
  MonoidAlgebra.liftNCRingHom τ ((Units.coeHom (O ⧸ In)).comp evalCharHom)
    (fun _ _ ↦ Commute.all _ _)

lemma qP_unitTorusInt_mod_eq (n : ℕ)
    (qP : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) →ₐ[DVRFrac V E] F)
    (hqP : ∀ u : UnitTorusInt V E g, ‖qP u.1‖ ≤ 1)
    (u : UnitTorusInt V E g) :
    Ideal.Quotient.mk
      (Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set (Subring.unitClosedBall F)))
      ⟨qP u.1, Subring.mem_unitClosedBall.mpr (hqP u)⟩ =
      truncEvalRingHom (ϖ := ϖ) n qP hqP (unitTorusIntToTrunc hϖ n u) := by
  classical
  let O := Subring.unitClosedBall F
  let In : Ideal O := Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set O)
  let qk := Ideal.Quotient.mk In
  let S : Finset (Fin g → ℤ) :=
    (eventually_cofinite.mp <| Metric.tendsto_nhds.mp u.1.tendsto_zero ((1 / 2 : ℝ) ^ (n + 1))
      (by positivity)).toFinset
  have hcoe_mem (k : Fin g → ℤ) : u.1.coeff k ∈ Set.range (algebraMap V (DVRFrac V E)) :=
    (norm_le_one_iff_mem_range (u.1.coeff k)).mp (by
      have hu := (Polyannulus.norm_coeff_mul_weight_le u.1 k).trans u.2
      change ‖u.1.coeff k‖ * polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) k ≤ 1 at hu
      rwa [polyannulusWeight_one, mul_one] at hu)
  choose v_of hv_of using hcoe_mem
  let umon (k : Fin g → ℤ) : UnitTorusInt V E g :=
    ⟨Polyannulus.monomial (PolyannulusRadii.unit g) k (algebraMap V (DVRFrac V E) (v_of k)), by
      change ‖Polyannulus.monomial (PolyannulusRadii.unit g) k _‖ ≤ 1; rw [Polyannulus.norm_monomial]
      change _ * polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) k ≤ 1
      rw [polyannulusWeight_one, mul_one]; exact norm_algebraMap_le_one _⟩
  let u_main : UnitTorusInt V E g := ∑ k ∈ S, umon k
  let u_tail : UnitTorusInt V E g := u - u_main
  have hcoe_sum : u_main.1 = ∑ j ∈ S, (umon j).1 := by
    dsimp [u_main]; induction S using Finset.induction_on with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have htail_norm : ‖u_tail.1‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    refine Polyannulus.norm_le_iff.mpr fun k ↦ ?_
    change ‖u_tail.1.coeff k‖ * polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) k ≤ (1 / 2 : ℝ) ^ (n + 1)
    rw [polyannulusWeight_one, mul_one]
    have hsum_coeff : u_main.1.coeff k = if k ∈ S then u.1.coeff k else 0 := by
      have hc : (∑ j ∈ S, (umon j).1).coeff k = ∑ j ∈ S, (umon j).1.coeff k := by
        induction S using Finset.induction_on with | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polyannulus.add_coeff, ih]
      rw [hcoe_sum, hc]; by_cases hk : k ∈ S
      · rw [ite_eq_left hk, Finset.sum_eq_single_of_mem k hk]
        · simp [umon, Polyannulus.monomial_coeff, hv_of]
        · intro j _ hjk; simp [umon, Polyannulus.monomial_coeff, hjk.symm]
      · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun j hj ↦ by
          have hjk : k ≠ j := fun e ↦ hk (e ▸ hj); simp [umon, Polyannulus.monomial_coeff, hjk]
    change ‖u.1.coeff k - u_main.1.coeff k‖ ≤ (1 / 2 : ℝ) ^ (n + 1); rw [hsum_coeff]; split_ifs with hk
    · simp
    · rw [sub_zero]
      have hlt : ‖u.1.coeff k‖ * polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R k < (1 / 2 : ℝ) ^ (n + 1) := by
        by_contra! hge
        have hpw : polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R k = 1 :=
          polyannulusWeight_one k
        exact hk ((Set.Finite.mem_toFinset _).mpr (by simpa [Real.dist_eq, hpw] using hge))
      change ‖u.1.coeff k‖ * polyannulusWeight (fun _ : Fin g ↦ (1 : ℝ)) (fun _ ↦ 1) k < _ at hlt
      rw [polyannulusWeight_one, mul_one] at hlt; exact hlt.le
  have htrunc_eq : unitTorusIntToTrunc hϖ n u = unitTorusIntToTrunc hϖ n u_main := by
    rw [← sub_eq_zero, ← map_sub]; exact (unitTorusIntToTrunc_eq_zero_iff hϖ n u_tail).mpr htail_norm
  have hπ_ne : algebraMap V (DVRFrac V E) ϖ ≠ 0 := by rw [← norm_ne_zero_iff, norm_uniformizer_eq hϖ]; norm_num
  let u_tail' : UnitTorusInt V E g :=
    ⟨(algebraMap V (DVRFrac V E) ϖ) ^ (-((n + 1 : ℕ) : ℤ)) • u_tail.1, by
      change ‖(algebraMap V (DVRFrac V E) ϖ) ^ (-((n + 1 : ℕ) : ℤ)) • u_tail.1‖ ≤ 1
      rw [norm_smul, norm_zpow, norm_uniformizer_eq hϖ, zpow_neg, zpow_natCast]
      exact (mul_le_mul_of_nonneg_left htail_norm (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))⟩
  have hu_tail_fac : u_tail = (algebraMap V (UnitTorusInt V E g) (ϖ ^ (n + 1))) * u_tail' := by
    apply Subtype.ext
    change u_tail.1 = algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (ϖ ^ (n + 1)) * u_tail'.1
    rw [IsScalarTower.algebraMap_apply V (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)), ← Algebra.smul_def]
    dsimp [u_tail']; rw [smul_smul, map_pow, ← zpow_natCast (algebraMap V (DVRFrac V E) ϖ) (n + 1), ← zpow_add₀ hπ_ne,
      show (((n + 1 : ℕ) : ℤ) + -(↑n + 1 : ℤ)) = 0 from by push_cast; ring, zpow_zero, one_smul]
  have htail_mod : qk ⟨qP u_tail.1, Subring.mem_unitClosedBall.mpr (hqP u_tail)⟩ = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton'.mpr ⟨⟨qP u_tail'.1, Subring.mem_unitClosedBall.mpr (hqP u_tail')⟩, Subtype.ext ?_⟩
    have hfac := congrArg (fun z : UnitTorusInt V E g ↦ qP z.1) hu_tail_fac
    change qP u_tail.1 = qP (algebraMap V (Polyannulus _ g _) (ϖ ^ (n + 1)) * u_tail'.1) at hfac
    rw [IsScalarTower.algebraMap_apply V (DVRFrac V E) (Polyannulus _ g _), map_mul, AlgHom.commutes] at hfac
    rw [Subring.coe_mul, Subring.coe_pow]; change qP u_tail'.1 * ((vToOF ϖ : O) : F) ^ (n + 1) = qP u_tail.1
    rw [mul_comm, show ((vToOF ϖ : O) : F) ^ (n + 1) =
      algebraMap (DVRFrac V E) F (algebraMap V (DVRFrac V E) (ϖ ^ (n + 1))) from by rw [map_pow, map_pow]; rfl, ← hfac]
  have hdiff_mod : qk ⟨qP u.1, Subring.mem_unitClosedBall.mpr (hqP u)⟩ = qk ⟨qP u_main.1, Subring.mem_unitClosedBall.mpr (hqP u_main)⟩ := by
    rw [← sub_eq_zero, ← map_sub]; convert htail_mod using 2; ext; simp [u_tail, map_sub]
  rw [hdiff_mod, htrunc_eq]
  have hl_sum : (⟨qP u_main.1, Subring.mem_unitClosedBall.mpr (hqP u_main)⟩ : O) = ∑ k ∈ S, ⟨qP (umon k).1, Subring.mem_unitClosedBall.mpr (hqP (umon k))⟩ := by
    apply Subtype.ext
    have h2 : ((∑ k ∈ S, (⟨qP (umon k).1, Subring.mem_unitClosedBall.mpr (hqP (umon k))⟩ : O) : O) : F) = ∑ k ∈ S, qP (umon k).1 := by
      induction S using Finset.induction_on with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    change qP u_main.1 = _
    rw [hcoe_sum, map_sum, h2]
  rw [hl_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have humon_trunc : unitTorusIntToTrunc hϖ n (umon k) =
      MonoidAlgebra.single ((torusIndexEquiv g).symm k) (Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) (v_of k)) := by
    ext m; rw [unitTorusIntToTrunc_coeff, MonoidAlgebra.coeff_single]
    have hc : UnitTorusInt.intCoeff (umon k) (torusIndexEquiv g m) = if (torusIndexEquiv g).symm k = m then v_of k else 0 := by
      rw [UnitTorusInt.intCoeff_eq_iff]
      change (Polyannulus.monomial (PolyannulusRadii.unit g) k (algebraMap V _ (v_of k))).coeff (torusIndexEquiv g m) = _
      rw [Polyannulus.monomial_coeff]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((torusIndexEquiv g).symm_apply_eq.mpr h1.symm) h2
      · exact absurd ((torusIndexEquiv g).symm_apply_eq.mp h2).symm h1
      · simp
    rw [hc, Finsupp.single_apply]; split_ifs <;> simp
  rw [humon_trunc]; dsimp [truncEvalRingHom, MonoidAlgebra.liftNCRingHom]; rw [MonoidAlgebra.liftNC_single]
  apply congrArg qk; apply Subtype.ext
  have hm : Polyannulus.monomial (PolyannulusRadii.unit g) k (algebraMap V (DVRFrac V E) (v_of k)) =
      algebraMap (DVRFrac V E) _ (algebraMap V (DVRFrac V E) (v_of k)) *
        Polyannulus.monomial (PolyannulusRadii.unit g) k 1 := by
    rw [Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul, zero_add, mul_one]
  change qP (Polyannulus.monomial (PolyannulusRadii.unit g) k (algebraMap V (DVRFrac V E) (v_of k))) =
    algebraMap (DVRFrac V E) F (algebraMap V (DVRFrac V E) (v_of k)) *
      qP (Polyannulus.monomial (PolyannulusRadii.unit g) (torusIndexEquiv g ((torusIndexEquiv g).symm k)) 1)
  rw [Equiv.apply_symm_apply, hm, map_mul, AlgHom.commutes]

omit [IsUltrametricDist F] in
lemma norm_qP_le_one_aux {h : UnitTorusInt V E g}
    (q : LaurentAway h →ₐ[DVRFrac V E] F) (hq : ∀ z : LaurentAwayBall h, ‖q z.1‖ ≤ 1)
    (u : UnitTorusInt V E g) :
    ‖q (IsScalarTower.toAlgHom (DVRFrac V E)
      (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway h) u.1)‖ ≤ 1 :=
  hq ⟨algebraMap _ _ u.1, (Ideal.Quotient.norm_mk_le_norm _ _).trans
    (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by
      change ‖(_root_.MvPowerSeries.C u.1).coeff t‖ * _ ≤ _
      rw [_root_.MvPowerSeries.coeff_C]; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
      split_ifs; exact u.2; simp)⟩

lemma laurentAwayBall_mod_eq (n : ℕ) (h : UnitTorusInt V E g)
    (q : LaurentAway h →ₐ[DVRFrac V E] F) (hq : ∀ z : LaurentAwayBall h, ‖q z.1‖ ≤ 1)
    (hunit : IsUnit (truncEvalRingHom (V := V) (E := E) (F := F) (ϖ := ϖ) n
      (q.comp (IsScalarTower.toAlgHom (DVRFrac V E) _ _))
      (norm_qP_le_one_aux q hq) (unitTorusIntToTrunc hϖ n h)))
    (z : LaurentAwayBall h) :
    Ideal.Quotient.mk
      (Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set (Subring.unitClosedBall F)))
      ⟨q z.1, Subring.mem_unitClosedBall.mpr (hq z)⟩ =
      IsLocalization.Away.lift (unitTorusIntToTrunc hϖ n h) hunit (laurentAwayBallToTrunc hϖ n h z) := by
  classical
  let O := Subring.unitClosedBall F
  let In : Ideal O := Ideal.span ({(vToOF (V := V) (E := E) (F := F) ϖ) ^ (n + 1)} : Set O)
  let qk := Ideal.Quotient.mk In
  let qP := q.comp (IsScalarTower.toAlgHom (DVRFrac V E)
    (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway h))
  have hqP : ∀ u : UnitTorusInt V E g, ‖qP u.1‖ ≤ 1 := norm_qP_le_one_aux q hq
  obtain ⟨Ft, hFz, hF1⟩ := exists_tateBall_lift z
  have hz_eq : z = ⟨Ideal.Quotient.mk _ Ft, (Ideal.Quotient.norm_mk_le_norm _ _).trans hF1⟩ :=
    Subtype.ext hFz.symm
  rw [hz_eq, laurentAwayBallToTrunc_mk hϖ n h Ft hF1]
  let S := tateFinSupp n Ft
  let X0 : TateSub V E g := ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩
  let c (k : ℕ) : UnitTorusInt V E g :=
    ⟨Ft.1.coeff (Finsupp.single 0 k), (mvCoeff_norm_le Ft (Finsupp.single 0 k)).trans hF1⟩
  let F_main : TateSub V E g := ∑ k ∈ S, algebraMap _ (TateSub V E g) (c k).1 * X0 ^ k
  let F_tail : TateSub V E g := Ft - F_main
  have htail_norm : ‖F_tail‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    refine _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_
    rw [show t = Finsupp.single 0 (t 0) from Finsupp.ext fun i ↦ by fin_cases i; simp]
    simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    have hcoeff : F_main.1.coeff (Finsupp.single 0 (t 0)) =
        if t 0 ∈ S then Ft.1.coeff (Finsupp.single 0 (t 0)) else 0 := by
      have hcoe : (F_main : _root_.MvPowerSeries (Fin 1) _) =
          ∑ j ∈ S, _root_.MvPowerSeries.C (c j).1 * (_root_.MvPowerSeries.X 0) ^ j := by
        dsimp [F_main]; push_cast; rfl
      rw [hcoe, map_sum]; simp_rw [_root_.MvPowerSeries.coeff_C_mul, _root_.MvPowerSeries.coeff_X_pow]
      by_cases ht : t 0 ∈ S
      · rw [ite_eq_left ht, Finset.sum_eq_single_of_mem (t 0) ht]
        · simp [c]
        · intro j _ hjt; simp [hjt.symm]
      · rw [ite_eq_right ht]; exact Finset.sum_eq_zero fun j hj ↦ by
          have hne : t 0 ≠ j := fun e ↦ ht (e ▸ hj); simp [hne]
    change ‖Ft.1.coeff (Finsupp.single 0 (t 0)) - F_main.1.coeff (Finsupp.single 0 (t 0))‖ ≤ _
    rw [hcoeff]; split_ifs with ht
    · simp
    · rw [sub_zero]; exact (not_le.mp fun hge ↦ ht ((tateFinSupp_mem_iff n Ft (t 0)).mp hge)).le
  let mkL := Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1)
  have hπ_ne : algebraMap V (DVRFrac V E) ϖ ≠ 0 := by rw [← norm_ne_zero_iff, norm_uniformizer_eq hϖ]; norm_num
  let w_tail' : LaurentAwayBall h :=
    ⟨(algebraMap V (DVRFrac V E) ϖ) ^ (-((n + 1 : ℕ) : ℤ)) • mkL F_tail, by
      change ‖(algebraMap V (DVRFrac V E) ϖ) ^ (-((n + 1 : ℕ) : ℤ)) • mkL F_tail‖ ≤ 1
      rw [norm_smul, norm_zpow, norm_uniformizer_eq hϖ, zpow_neg, zpow_natCast]
      have hmk_le : ‖mkL F_tail‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := (Ideal.Quotient.norm_mk_le_norm _ _).trans htail_norm
      exact (mul_le_mul_of_nonneg_left hmk_le (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))⟩
  have htail_fac : mkL F_tail = algebraMap V (LaurentAway h) (ϖ ^ (n + 1)) * w_tail'.1 := by
    change mkL F_tail = algebraMap (DVRFrac V E) (LaurentAway h) (algebraMap V (DVRFrac V E) (ϖ ^ (n + 1))) * _
    rw [← Algebra.smul_def, map_pow, smul_smul, ← zpow_natCast _ (n + 1), ← zpow_add₀ hπ_ne,
      add_neg_cancel, zpow_zero, one_smul]
  have htail_mod : qk ⟨q (mkL F_tail), Subring.mem_unitClosedBall.mpr
      (hq ⟨mkL F_tail, (Ideal.Quotient.norm_mk_le_norm _ _).trans
        (htail_norm.trans (pow_le_one₀ (by norm_num) (by norm_num)))⟩)⟩ = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton'.mpr ⟨⟨q w_tail'.1, Subring.mem_unitClosedBall.mpr (hq w_tail')⟩,
      Subtype.ext ?_⟩
    have hf := congrArg q htail_fac
    rw [map_mul, show q (algebraMap V (LaurentAway h) (ϖ ^ (n + 1))) =
        algebraMap (DVRFrac V E) F (algebraMap V (DVRFrac V E) (ϖ ^ (n + 1))) from AlgHom.commutes _ _] at hf
    rw [Subring.coe_mul, Subring.coe_pow]
    change q w_tail'.1 * ((vToOF ϖ : O) : F) ^ (n + 1) = q (mkL F_tail)
    rw [mul_comm, show ((vToOF ϖ : O) : F) ^ (n + 1) =
      algebraMap (DVRFrac V E) F (algebraMap V (DVRFrac V E) (ϖ ^ (n + 1))) from by rw [map_pow, map_pow]; rfl, ← hf]
  have hFmain1 : ‖mkL F_main‖ ≤ 1 := by
    refine (Ideal.Quotient.norm_mk_le_norm _ _).trans ?_
    rw [show F_main = Ft - F_tail by simp [F_tail], sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hF1 (by simpa using htail_norm.trans (pow_le_one₀ (by norm_num) (by norm_num))))
  have hmain_eq : qk ⟨q (mkL Ft), Subring.mem_unitClosedBall.mpr (hq ⟨mkL Ft, (Ideal.Quotient.norm_mk_le_norm _ _).trans hF1⟩)⟩ =
      qk ⟨q (mkL F_main), Subring.mem_unitClosedBall.mpr (hq ⟨mkL F_main, hFmain1⟩)⟩ := by
    rw [← sub_eq_zero, ← map_sub]; convert htail_mod using 2; ext
    change q (mkL Ft) - q (mkL F_main) = q (mkL F_tail); rw [← map_sub, ← map_sub]
  rw [hmain_eq]
  have hX0_norm : ‖mkL X0‖ ≤ 1 := (Ideal.Quotient.norm_mk_le_norm _ _).trans
    (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by
      change ‖(_root_.MvPowerSeries.X (0 : Fin 1)).coeff t‖ * _ ≤ _
      rw [_root_.MvPowerSeries.coeff_X]; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
      split_ifs <;> simp)
  have hX0_inv : qk ⟨q (mkL X0), Subring.mem_unitClosedBall.mpr (hq ⟨mkL X0, hX0_norm⟩)⟩ =
      IsLocalization.Away.lift (unitTorusIntToTrunc hϖ n h) hunit
        (IsLocalization.Away.invSelf (S := Localization.Away (unitTorusIntToTrunc hϖ n h))
          (unitTorusIntToTrunc hϖ n h)) := by
    have hm1 : mkL (algebraMap _ (TateSub V E g) h.1) * mkL X0 = 1 :=
      TauCeti.LaurentFraction.algebraMap_mul_mk_X_natAdd (f := Fin.elim0) (g := fun _ : Fin 1 ↦ h.1) 0
    have hm2 : qk ⟨qP h.1, Subring.mem_unitClosedBall.mpr (hqP h)⟩ *
        qk ⟨q (mkL X0), Subring.mem_unitClosedBall.mpr (hq ⟨mkL X0, hX0_norm⟩)⟩ = 1 := by
      rw [← map_mul, ← map_one qk]; apply congrArg qk; apply Subtype.ext
      change q (algebraMap _ (LaurentAway h) h.1) * q (mkL X0) = 1
      rw [← map_mul]; exact (congrArg q hm1).trans (map_one q)
    have hl := IsLocalization.Away.lift_eq (S := Localization.Away (unitTorusIntToTrunc hϖ n h))
      (unitTorusIntToTrunc hϖ n h) hunit (unitTorusIntToTrunc hϖ n h)
    rw [← qP_unitTorusInt_mod_eq hϖ n qP hqP h] at hl
    have hu_in := IsLocalization.Away.mul_invSelf (S := Localization.Away (unitTorusIntToTrunc hϖ n h))
      (unitTorusIntToTrunc hϖ n h)
    have hmul3 := congrArg (IsLocalization.Away.lift (unitTorusIntToTrunc hϖ n h) hunit) hu_in
    rw [map_mul, map_one, hl] at hmul3
    exact (IsUnit.of_mul_eq_one _ hm2).mul_left_cancel (hm2.trans hmul3.symm)
  have hterm_norm (k : ℕ) : ‖qP (c k).1 * q (mkL X0) ^ k‖ ≤ 1 :=
    (norm_mul_le _ _).trans <|
      (mul_le_mul (hqP (c k))
        ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (hq ⟨mkL X0, hX0_norm⟩)))
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hl_sum : (⟨q (mkL F_main), Subring.mem_unitClosedBall.mpr (hq ⟨mkL F_main, hFmain1⟩)⟩ : O) =
      ∑ k ∈ S, ⟨qP (c k).1 * q (mkL X0) ^ k, Subring.mem_unitClosedBall.mpr (hterm_norm k)⟩ := by
    apply Subtype.ext
    change q (mkL (∑ k ∈ S, algebraMap _ (TateSub V E g) (c k).1 * X0 ^ k)) =
      ((∑ k ∈ S, (⟨qP (c k).1 * q (mkL X0) ^ k, Subring.mem_unitClosedBall.mpr (hterm_norm k)⟩ : O) : O) : F)
    rw [map_sum, map_sum, ← Subring.coe_subtype, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, map_mul, map_pow]; rfl
  rw [hl_sum, map_sum]; dsimp only [tateToTrunc]; rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : qk ⟨qP (c k).1 * q (mkL X0) ^ k, Subring.mem_unitClosedBall.mpr (hterm_norm k)⟩ =
      qk ⟨qP (c k).1, Subring.mem_unitClosedBall.mpr (hqP (c k))⟩ *
        qk ⟨q (mkL X0), Subring.mem_unitClosedBall.mpr (hq ⟨mkL X0, hX0_norm⟩)⟩ ^ k := by
    rw [← map_pow qk, ← map_mul qk]; apply congrArg qk; apply Subtype.ext; simp
  rw [hterm, map_mul, map_pow, IsLocalization.Away.lift_eq, ← hX0_inv]
  exact congrArg (· * qk ⟨q (mkL X0), Subring.mem_unitClosedBall.mpr (hq ⟨mkL X0, hX0_norm⟩)⟩ ^ k)
    (qP_unitTorusInt_mod_eq hϖ n qP hqP (c k))

end ContractiveModTrunc

end Lib.AlgebraicGeometry.Degeneration
