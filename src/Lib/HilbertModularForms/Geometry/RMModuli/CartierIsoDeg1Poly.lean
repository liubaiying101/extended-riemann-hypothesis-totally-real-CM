module

public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1Map
public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1PolyAux

/-!
# Degree-1 Cartier Isomorphism for Multivariate Polynomial Rings

Proves bijectivity of `invCartier1` for `MvPolynomial (Fin g) R` over ANY `𝔽_p`-ring `R`
(including `p = 2` and singular `R`) via the explicit Cartier projection and closed-form potential.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential TensorProduct TauCeti TauCeti.DeRham MvPolynomial
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

section MvPolynomialCartier

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (g : ℕ)

/-- Bijectivity of `invCartier1` for polynomial rings `R[X₁, ..., X_g]` over ANY `𝔽_p`-ring `R`
(including `p = 2` and singular `R`). -/
theorem bijective_invCartier1_mvPolynomial :
    Function.Bijective (invCartier1 R (MvPolynomial (Fin g) R) p hR) := by
  classical
  have hp : p.Prime := Fact.out
  let eForm1 :=
    (exteriorPower.oneEquiv (MvPolynomial (Fin g) R) Ω[MvPolynomial (Fin g) R ⁄ R]).trans
      (mvPolyKaehlerEquiv g R)
  let C : DeRhamH1 R (MvPolynomial (Fin g) R) →ₗ[R] (Fin g → MvPolynomial (Fin g) R) :=
    Submodule.liftQ ((deRhamBoundaries1 R (MvPolynomial (Fin g) R)).submoduleOf
        (deRhamCycles1 R (MvPolynomial (Fin g) R)))
      ((cartierProj R p g).comp ((eForm1.toLinearMap.restrictScalars R).comp
        (deRhamCycles1 R (MvPolynomial (Fin g) R)).subtype))
      (fun ω ⟨η, hη⟩ ↦ by
        dsimp only [Submodule.coe_subtype] at hη
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.restrictScalars_apply, ← hη]
        have h0 : eForm1 (TauCeti.DeRham.d R (MvPolynomial (Fin g) R) 0 η) =
            fun i ↦ MvPolynomial.pderiv i (exteriorPower.zeroEquiv _ _ η) := by
          set q := exteriorPower.zeroEquiv (MvPolynomial (Fin g) R) Ω[MvPolynomial (Fin g) R ⁄ R] η
          have hη' : η = (exteriorPower.zeroEquiv (MvPolynomial (Fin g) R)
            Ω[MvPolynomial (Fin g) R ⁄ R]).symm q := (LinearEquiv.symm_apply_apply _ _).symm
          rw [hη']; funext i
          simp [eForm1, TauCeti.DeRham.oneEquiv_d_zeroEquiv_symm, mvPolyKaehlerEquiv,
            Derivation.liftKaehlerDifferential_comp_D]
        change cartierProj R p g (eForm1 (TauCeti.DeRham.d R (MvPolynomial (Fin g) R) 0 η)) = 0
        rw [h0]; exact cartierProj_pderiv R p hR g _)
  let Φ := frobTwistMvPolyCoordMap R p hR g
  have hΦ_bij : Function.Bijective Φ := bijective_frobTwistMvPolyCoordMap R p hR g
  let imgForm (f : Fin g → MvPolynomial (Fin g) R) : Forms R (MvPolynomial (Fin g) R) 1 :=
    ∑ i : Fin g, (MvPolynomial.expand p (f i)) •
      cartierElemForm R (MvPolynomial (Fin g) R) p (MvPolynomial.X i)
  have himg_coord (f : Fin g → MvPolynomial (Fin g) R) (j : Fin g) :
      eForm1 (imgForm f) j = MvPolynomial.expand p (f j) * MvPolynomial.X j ^ (p - 1) := by
    simp only [imgForm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 (i : Fin g) :
        eForm1 (cartierElemForm R (MvPolynomial (Fin g) R) p (MvPolynomial.X i)) j =
          if j = i then MvPolynomial.X i ^ (p - 1) else 0 := by
      simp [eForm1, cartierElemForm, mvPolyKaehlerEquiv, Derivation.liftKaehlerDifferential_comp_D,
        MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
    simp_rw [h1, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have himg_cycles (f : Fin g → MvPolynomial (Fin g) R) :
      imgForm f ∈ deRhamCycles1 R (MvPolynomial (Fin g) R) :=
    Submodule.sum_mem _ fun i _ ↦ by
      rw [← relFrobHom_frobTwistMvPolyRingEquiv_symm R p hR g (f i)]
      exact relFrobHom_smul_mem_cycles1 R _ p hR _ (cartierElemForm_mem_cycles1 _ _ _ _)
  have hinv_Φ (f : Fin g → MvPolynomial (Fin g) R) :
      invCartier1 R (MvPolynomial (Fin g) R) p hR (Φ f) =
        deRhamH1Mk R (MvPolynomial (Fin g) R) ⟨imgForm f, himg_cycles f⟩ := by
    simp only [Φ, frobTwistMvPolyCoordMap, map_sum, invCartier1_smul_D,
      relFrobHom_frobTwistMvPolyRingEquiv_symm]
    rw [← map_sum]; congr 1; apply Subtype.ext; simp [imgForm]
  have hexp_sum (q : MvPolynomial (Fin g) R) :
      MvPolynomial.expand p q = ∑ d ∈ q.support, MvPolynomial.monomial (p • d) (q.coeff d) := by
    conv_lhs => rw [q.as_sum]; rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [MvPolynomial.expand_monomial]
  have hC_left :
      Function.LeftInverse C (invCartier1 R (MvPolynomial (Fin g) R) p hR ∘ Φ) := fun f ↦ by
    change C (invCartier1 R (MvPolynomial (Fin g) R) p hR (Φ f)) = f
    rw [hinv_Φ]; funext j; refine MvPolynomial.ext _ _ fun α ↦ ?_
    change (cartierProjCoord R p g j (eForm1 (imgForm f) j)).coeff α = (f j).coeff α
    rw [coeff_cartierProjCoord, himg_coord, mul_comm, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul', add_comm (p • α)]
    simp only [le_self_add, ite_true, add_tsub_cancel_left, one_mul]
    rw [hexp_sum (f j), MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
    have hinj (d : Fin g →₀ ℕ) : p • d = p • α ↔ d = α :=
      ⟨fun h ↦ Finsupp.ext fun k ↦ Nat.eq_of_mul_eq_mul_left hp.pos
        (by simpa [Finsupp.smul_apply] using DFunLike.congr_fun h k), fun h ↦ h ▸ rfl⟩
    simp_rw [hinj]
    rw [Finset.sum_ite_eq']
    split_ifs with hα
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hα).symm
  have hC_right :
      Function.RightInverse C (invCartier1 R (MvPolynomial (Fin g) R) p hR ∘ Φ) := fun z ↦ by
    induction z using Submodule.Quotient.induction_on with
    | _ ω =>
      change invCartier1 R (MvPolynomial (Fin g) R) p hR (Φ (C (deRhamH1Mk R _ ω))) =
        deRhamH1Mk R _ ω
      set f := eForm1 ω.1
      have hC_eq : C (deRhamH1Mk R _ ω) = cartierProj R p g f := rfl
      rw [hC_eq, hinv_Φ]; symm
      rw [← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      let Sfin : Finset (Fin g →₀ ℕ) :=
        Finset.univ.biUnion fun k : Fin g ↦ (f k).support.image (· + Finsupp.single k 1)
      let hcoeff : (Fin g →₀ ℕ) → R := fun γ ↦
        if hall : ∀ k : Fin g, p ∣ γ k then 0
        else
          have hne : (Finset.univ.filter fun k : Fin g ↦ ¬ p ∣ γ k).Nonempty := by
            push Not at hall; obtain ⟨k, hk⟩ := hall
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
          let k₀ := (Finset.univ.filter fun k : Fin g ↦ ¬ p ∣ γ k).min' hne
          have hk₀ : ¬ p ∣ γ k₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          ((invUnitModP R p hR (γ k₀) hk₀).choose : R) * (f k₀).coeff (γ - Finsupp.single k₀ 1)
      let h : MvPolynomial (Fin g) R := ∑ γ ∈ Sfin, MvPolynomial.monomial γ (hcoeff γ)
      have hh_coeff (γ : Fin g →₀ ℕ) : h.coeff γ = hcoeff γ := by
        rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]; rw [Finset.sum_ite_eq']
        split_ifs with hγ
        · rfl
        · symm; by_contra hne0
          apply hγ
          simp only [hcoeff] at hne0; split_ifs at hne0 with hall
          · exact absurd rfl hne0
          · have hne : (Finset.univ.filter fun k : Fin g ↦ ¬ p ∣ γ k).Nonempty := by
              push Not at hall; obtain ⟨k, hk⟩ := hall
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
            let k₀ := (Finset.univ.filter fun k : Fin g ↦ ¬ p ∣ γ k).min' hne
            have hk₀ : ¬ p ∣ γ k₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
            have hpos : 1 ≤ γ k₀ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk₀ (h0 ▸ dvd_zero p)
            refine Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_univ k₀, Finset.mem_image.mpr
              ⟨γ - Finsupp.single k₀ 1, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne0),
                ?_⟩⟩
            ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hj <;> [subst hj; skip] <;> omega
      refine ⟨(exteriorPower.zeroEquiv (MvPolynomial (Fin g) R)
        Ω[MvPolynomial (Fin g) R ⁄ R]).symm h, ?_⟩
      apply eForm1.injective
      have hd_h : eForm1 (TauCeti.DeRham.d R _ 0 ((exteriorPower.zeroEquiv _ _).symm h)) =
          fun i ↦ MvPolynomial.pderiv i h := by
        funext i
        simp [eForm1, TauCeti.DeRham.oneEquiv_d_zeroEquiv_symm, mvPolyKaehlerEquiv,
          Derivation.liftKaehlerDifferential_comp_D]
      rw [hd_h, map_sub, map_sub]; funext i; rw [Pi.sub_apply, Submodule.coe_subtype, himg_coord]
      refine MvPolynomial.ext _ _ fun β ↦ ?_
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      set γ : Fin g →₀ ℕ := β + Finsupp.single i 1
      have hγi : γ i = β i + 1 := by simp [γ]
      have himg_beta :
          (MvPolynomial.expand p (cartierProj R p g f i) * MvPolynomial.X i ^ (p - 1)).coeff β =
          if ∀ k : Fin g, p ∣ γ k then (f i).coeff β else 0 := by
        have hexp2 : MvPolynomial.expand p (cartierProj R p g f i) * MvPolynomial.X i ^ (p - 1) =
            ∑ d ∈ (cartierProj R p g f i).support,
              MvPolynomial.monomial (p • d + Finsupp.single i (p - 1))
                ((cartierProj R p g f i).coeff d) := by
          rw [hexp_sum (cartierProj R p g f i), Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hexp2, MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
        split_ifs with hall
        · let α : Fin g →₀ ℕ := β.mapRange (· / p) (Nat.zero_div p)
          have hβ_eq : p • α + Finsupp.single i (p - 1) = β := by
            ext k
            simp only [α, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.mapRange_apply, Finsupp.single_apply]
            have hk := hall k; simp only [γ, Finsupp.add_apply, Finsupp.single_apply] at hk
            split_ifs with hki
            · subst hki; simp only [ite_true] at hk; obtain ⟨m, hm⟩ := hk
              have hm1 : 1 ≤ m := by by_contra h0; push Not at h0; interval_cases m; omega
              have hβi : β i = p * (m - 1) + (p - 1) := by
                have := hp.one_le
                have hpm : p ≤ p * m := Nat.le_mul_of_pos_right p hm1
                rw [Nat.mul_sub_left_distrib, mul_one]; omega
              have hdiv : β i / p = m - 1 := by
                rw [hβi, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos),
                  add_zero]
              rw [hdiv]; exact hβi.symm
            · simp only [hki, ite_false, add_zero] at hk
              rw [add_zero, Nat.mul_div_cancel' hk]
          have huniq (d : Fin g →₀ ℕ) : p • d + Finsupp.single i (p - 1) = β ↔ d = α := by
            rw [← hβ_eq, add_left_inj]
            exact ⟨fun h ↦ Finsupp.ext fun k ↦ Nat.eq_of_mul_eq_mul_left hp.pos
              (by simpa [Finsupp.smul_apply] using DFunLike.congr_fun h k), fun h ↦ h ▸ rfl⟩
          simp_rw [huniq]
          rw [Finset.sum_ite_eq']
          split_ifs with hα
          · change (cartierProjCoord R p g i (f i)).coeff α = _
            rw [coeff_cartierProjCoord, hβ_eq]
          · have h0 := MvPolynomial.notMem_support_iff.mp hα
            change (cartierProjCoord R p g i (f i)).coeff α = 0 at h0
            rw [coeff_cartierProjCoord, hβ_eq] at h0; exact h0.symm
        · refine Finset.sum_eq_zero fun d _ ↦ ite_eq_right_iff.mpr fun hd ↦ (hall fun k ↦ ?_).elim
          have hγk : γ k = (p • d + Finsupp.single i (p - 1)) k + (Finsupp.single i 1) k := by
            rw [hd]; rfl
          rw [hγk]
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
          split_ifs
          · exact ⟨d k + 1, by rw [mul_add, mul_one, add_assoc, Nat.sub_add_cancel hp.one_le]⟩
          · exact ⟨d k, by omega⟩
      rw [himg_beta, hh_coeff, mul_comm]; simp only [hcoeff]
      split_ifs with hall
      · rw [mul_zero, sub_self]
      · rw [sub_zero]
        have hne : (Finset.univ.filter fun k : Fin g ↦ ¬ p ∣ γ k).Nonempty := by
          push Not at hall; obtain ⟨k, hk⟩ := hall
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        set k₀ := (Finset.univ.filter fun k : Fin g ↦ ¬ p ∣ γ k).min' hne
        have hk₀ : ¬ p ∣ γ k₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        set u := (invUnitModP R p hR (γ k₀) hk₀).choose
        have hu : (u : R) * (γ k₀ : R) = 1 := (invUnitModP R p hR (γ k₀) hk₀).choose_spec
        change ((β i : R) + 1) * ((u : R) * (f k₀).coeff (γ - Finsupp.single k₀ 1)) = (f i).coeff β
        by_cases hik : i = k₀
        · rw [← hik] at hu ⊢
          rw [show γ - Finsupp.single i 1 = β by simp [γ], ← Nat.cast_succ, Nat.succ_eq_add_one,
            ← hγi, ← mul_assoc, mul_comm ((γ i : ℕ) : R), hu, one_mul]
        · have hposk₀ : 1 ≤ γ k₀ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk₀ (h0 ▸ dvd_zero p)
          let δ : Fin g →₀ ℕ := β - Finsupp.single k₀ 1
          have hβk₀ : 1 ≤ β k₀ := by
            have : γ k₀ = β k₀ := by simp [γ, Ne.symm hik]
            omega
          have hδ_k₀ : δ + Finsupp.single k₀ 1 = β := by
            ext j; simp only [δ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hj <;> [subst hj; skip] <;> omega
          have hδ_i : δ + Finsupp.single i 1 = γ - Finsupp.single k₀ 1 := by
            ext j; simp only [δ, γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with h1 h2
            · subst h1; exact absurd h2 hik
            · omega
            · omega
            · omega
          have hcl := congrArg (fun q : MvPolynomial (Fin g) R ↦ q.coeff δ)
            (closed_pderiv_comm R g ω.1 ω.2 i k₀)
          rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, hδ_i, hδ_k₀] at hcl
          have hδi : δ i + 1 = β i + 1 := by simp [δ, hik]
          have hδk₀ : δ k₀ + 1 = γ k₀ := by
            have : γ k₀ = β k₀ := by simp [γ, Ne.symm hik]
            simp only [δ, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          have hcl' : ((β i : R) + 1) * (f k₀).coeff (γ - Finsupp.single k₀ 1) =
              (γ k₀ : R) * (f i).coeff β := by
            have h1 : ((δ i : R) + 1) = ((β i : R) + 1) := by
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, hδi, Nat.cast_add, Nat.cast_one]
            have h2 : ((δ k₀ : R) + 1) = (γ k₀ : R) := by
              rw [← Nat.cast_succ, Nat.succ_eq_add_one, hδk₀]
            rw [mul_comm, h1, mul_comm ((f i).coeff β), h2] at hcl
            exact hcl
          calc ((β i : R) + 1) * ((u : R) * (f k₀).coeff (γ - Finsupp.single k₀ 1))
            _ = (u : R) * (((β i : R) + 1) * (f k₀).coeff (γ - Finsupp.single k₀ 1)) := by ring
            _ = (u : R) * ((γ k₀ : R) * (f i).coeff β) := by rw [hcl']
            _ = ((u : R) * (γ k₀ : R)) * (f i).coeff β := by ring
            _ = (f i).coeff β := by rw [hu, one_mul]
  exact (Function.Bijective.of_comp_iff _ hΦ_bij).mp ⟨hC_left.injective, hC_right.surjective⟩

/-- Degree-1 Cartier isomorphism for polynomial rings `R[X₁, ..., X_g]` as a `LinearEquiv`
over `FrobBase.toRingEquiv : FrobBase R p hR ≃+* R`. -/
def invCartier1MvPolynomialEquiv :
    Ω[FrobTwist R (MvPolynomial (Fin g) R) p hR ⁄ FrobBase R p hR]
      ≃ₛₗ[(FrobBase.toRingEquiv (hR := hR)).toRingHom]
      DeRhamH1 R (MvPolynomial (Fin g) R) :=
  LinearEquiv.ofBijective (invCartier1 R (MvPolynomial (Fin g) R) p hR)
    (bijective_invCartier1_mvPolynomial R p hR g)

end MvPolynomialCartier

end Lib.HilbertModularForms.Geometry.RMModuli
