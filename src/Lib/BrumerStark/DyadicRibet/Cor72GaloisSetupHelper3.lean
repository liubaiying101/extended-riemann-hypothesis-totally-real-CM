module

public import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper1
import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper2
import Lib.ClassField.Global.Chebotarev

/-!
# Helper part 3 for `Cor72GaloisSetup`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72GaloisSetupHelper

section HypothesisVerification

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- Global trace and determinant congruences mod `I` for `G.ρ` via Chebotarev density (`BS2` L531). -/
theorem dyadicGalois_trace_det_congr (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] (G : DyadicGaloisRepDatum E) :
    (∀ g : Gal(New.Ω/F), ∃ t : E.Hecke,
      algebraMap E.Hecke (FractionRing E.Hecke) t =
          Matrix.trace (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) ∧
        t - (((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) +
            ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke)) ∈ dyadicEisensteinIdeal E) ∧
    (∀ g : Gal(New.Ω/F), ∃ d : E.Hecke,
      algebraMap E.Hecke (FractionRing E.Hecke) d =
          (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)).det ∧
        d - ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) *
            ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) ∈ dyadicEisensteinIdeal E) := by
  have hmain : ∀ g : Gal(New.Ω/F),
      (∃ t : E.Hecke, algebraMap E.Hecke (FractionRing E.Hecke) t =
          Matrix.trace (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) ∧
        t - (((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) +
            ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke)) ∈ dyadicEisensteinIdeal E) ∧
      (∃ d : E.Hecke, algebraMap E.Hecke (FractionRing E.Hecke) d =
          (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)).det ∧
        d - ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) *
            ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) ∈ dyadicEisensteinIdeal E) := by
    intro g
    obtain ⟨M, hM⟩ := exists_two_pow_mem_dyadicEisensteinIdeal E
    obtain ⟨N, hlat, -⟩ := exists_two_pow_clear_lattice E G Empty.elim
    let n := 3 * N + M
    let W₁ : Set Gal(New.Ω/F) := (fun h : Gal(New.Ω/F) ↦ g⁻¹ * h) ⁻¹'
      {x | ∃ y ∈ G.lattice, (G.ρ x : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 =
        (2 : E.Hecke) ^ n • y}
    have : NeZero (2 ^ M) := ⟨pow_ne_zero M two_ne_zero⟩
    let W₂ : Set Gal(New.Ω/F) := (fun h : Gal(New.Ω/F) ↦ g⁻¹ * h) ⁻¹'
      ((New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (2 ^ M)).ker : Set Gal(New.Ω/F))
    let b := Module.finBasis F H
    let W₃ : Set Gal(New.Ω/F) := ⋂ i, (fun h : Gal(New.Ω/F) ↦ g⁻¹ * h) ⁻¹'
      (MulAction.stabilizer Gal(New.Ω/F) (algebraMap H New.Ω (b i)) : Set Gal(New.Ω/F))
    have hW_open : IsOpen (W₁ ∩ (W₂ ∩ W₃)) :=
      ((G.continuous n).preimage (continuous_const.mul continuous_id)).inter <|
      ((Fact.out : IsOpen ((New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (2 ^ M)).ker :
          Set Gal(New.Ω/F))).preimage (continuous_const.mul continuous_id)).inter <|
      isOpen_iInter_of_finite fun i ↦
        ((inferInstance : New.IsProGalois Gal(New.Ω/F) F New.Ω).isOpen_stabilizer _).preimage
          (continuous_const.mul continuous_id)
    have hW_ne : (W₁ ∩ (W₂ ∩ W₃)).Nonempty :=
      ⟨g, ⟨0, G.lattice.zero_mem, by simp⟩, by simp [W₂], Set.mem_iInter.mpr fun _ ↦ by simp⟩
    let S : Set (New.FinPlace F) := (D.S : Set (New.FinPlace F)) ∪ (D.T : Set (New.FinPlace F))
    obtain ⟨v, hvS, -, A, hA, τ, hτW, hτ_frob, -⟩ :=
      New.chebotarev hW_open hW_ne (D.S.finite_toSet.union D.T.finite_toSet)
    have hv_S : v ∉ D.S := fun h ↦ hvS (Or.inl h)
    have hv_T : v ∉ D.T := fun h ↦ hvS (Or.inr h)
    have hv2 : (2 : 𝓞 F) ∉ v.asIdeal := fun h ↦ hv_S (D.hS_all v h)
    obtain ⟨y, hy_lat, hy_eq⟩ := hτW.1
    obtain ⟨Z₁, hZ₁⟩ := hlat _ (G.ρ_mem_lattice g)
    obtain ⟨Z₂, hZ₂⟩ := hlat y hy_lat
    let Z : Matrix (Fin 2) (Fin 2) E.Hecke := Z₁ * Z₂
    have hdiff : (G.ρ τ : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) -
        (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
        (2 : E.Hecke) ^ (N + M) • Z.map (algebraMap E.Hecke (FractionRing E.Hecke)) := by
      have hmul : (G.ρ τ : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) -
          (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
          (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) *
            ((G.ρ (g⁻¹ * τ) : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1) := by
        rw [mul_sub, mul_one, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
      rw [hmul, hy_eq, show n = N + M + N + N by dsimp [n]; omega, pow_add, pow_add,
        ← smul_smul, ← smul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        ← smul_mul_assoc, ← mul_smul_comm, hZ₁, hZ₂, ← Matrix.map_mul]
    have hτ_eq : (G.ρ τ : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
        (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) +
          (2 : E.Hecke) ^ (N + M) • Z.map (algebraMap E.Hecke (FractionRing E.Hecke)) := by
      rw [← hdiff]; abel
    let t : E.Hecke := E.T v - (2 : E.Hecke) ^ (N + M) * Z.trace
    have ht_eq : algebraMap E.Hecke (FractionRing E.Hecke) t =
        Matrix.trace (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) := by
      have htrτ := G.frob_trace v hv_S hv_T A hA τ hτ_frob
      have htr_diff : Matrix.trace (G.ρ τ : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) -
          Matrix.trace (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
          algebraMap E.Hecke (FractionRing E.Hecke) ((2 : E.Hecke) ^ (N + M) * Z.trace) := by
        rw [← Matrix.trace_sub, hdiff, Matrix.trace_smul, Algebra.smul_def, map_mul]
        congr 1; simp [Matrix.trace_fin_two]
      rw [htrτ] at htr_diff
      simp only [t, map_sub, ← htr_diff]; ring
    let w : E.Hecke := Z₁ 0 0 * Z 1 1 + Z 0 0 * Z₁ 1 1 - Z₁ 0 1 * Z 1 0 - Z 0 1 * Z₁ 1 0 +
      (2 : E.Hecke) ^ (2 * N + M) * Z.det
    let dτ : E.Hecke :=
      algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
        (diamondChar F H (dyadicHiRingOver F H E.O₀ D.τ) v) *
      (Ideal.absNorm v.asIdeal : E.Hecke) ^ (E.k - 1)
    let d : E.Hecke := dτ - (2 : E.Hecke) ^ M * w
    have hd_eq : algebraMap E.Hecke (FractionRing E.Hecke) d =
        (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)).det := by
      have hdetτ := G.frob_det v hv_S hv_T A hA τ hτ_frob
      have hdet_diff : (G.ρ τ : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)).det -
          (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)).det =
          algebraMap E.Hecke (FractionRing E.Hecke) ((2 : E.Hecke) ^ M * w) := by
        have hB00 := congrFun (congrFun hZ₁ 0) 0
        have hB01 := congrFun (congrFun hZ₁ 0) 1
        have hB10 := congrFun (congrFun hZ₁ 1) 0
        have hB11 := congrFun (congrFun hZ₁ 1) 1
        simp only [Matrix.smul_apply, Matrix.map_apply, Algebra.smul_def, map_pow, map_ofNat]
          at hB00 hB01 hB10 hB11
        rw [hτ_eq, Matrix.det_fin_two, Matrix.det_fin_two]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]
        simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat, map_add, map_sub, w,
          Matrix.det_fin_two, pow_add, two_mul]
        linear_combination (algebraMap E.Hecke (FractionRing E.Hecke) (Z 1 1) *
            (2 : FractionRing E.Hecke) ^ M) * hB00 +
          (algebraMap E.Hecke (FractionRing E.Hecke) (Z 0 0) *
            (2 : FractionRing E.Hecke) ^ M) * hB11 -
          (algebraMap E.Hecke (FractionRing E.Hecke) (Z 1 0) *
            (2 : FractionRing E.Hecke) ^ M) * hB01 -
          (algebraMap E.Hecke (FractionRing E.Hecke) (Z 0 1) *
            (2 : FractionRing E.Hecke) ^ M) * hB10
      rw [hdetτ] at hdet_diff
      simp only [d, map_sub, ← hdet_diff]; ring
    have heps_sub : ((dyadicCycChar E τ : E.Heckeˣ) : E.Hecke) -
        ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) ∈ dyadicEisensteinIdeal E := by
      have hker : g⁻¹ * τ ∈ (New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (2 ^ M)).ker :=
        hτW.2.1
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker
      have hmod : PadicInt.toZModPow M (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω 2 τ : ℤ_[2]) =
          PadicInt.toZModPow M (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω 2 g : ℤ_[2]) := by
        simpa [New.cyclotomicCharMod_prime_pow_eq] using
          (congrArg (fun u : (ZMod (2 ^ M))ˣ ↦ (u : ZMod (2 ^ M))) hker).symm
      have hcongr : ((New.cyclotomicChar New.Ω 2 τ : ℤ_[2]ˣ) : ℤ_[2]) ^ (E.k - 1) -
          ((New.cyclotomicChar New.Ω 2 g : ℤ_[2]ˣ) : ℤ_[2]) ^ (E.k - 1) ∈
          Ideal.span {((2 : ℕ) : ℤ_[2]) ^ M} := by
        rw [← PadicInt.ker_toZModPow M, RingHom.mem_ker, map_sub, map_pow, map_pow, hmod, sub_self]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hcongr
      have hsub : ((dyadicCycChar E τ : E.Heckeˣ) : E.Hecke) -
          ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) =
          (2 : E.Hecke) ^ M * padicIntToHecke E c := by
        have h1 := congrArg (padicIntToHecke E) hc
        rw [map_mul, map_pow, map_natCast, Nat.cast_ofNat] at h1
        simpa [dyadicCycChar] using h1
      rw [hsub]; exact Ideal.mul_mem_right _ _ hM
    have hres_eq : AlgEquiv.restrictNormalHom H τ = AlgEquiv.restrictNormalHom H g := by
      have hker : AlgEquiv.restrictNormalHom H (g⁻¹ * τ) = 1 := by
        ext x; apply (algebraMap H New.Ω).injective
        change (algebraMap H New.Ω) ((AlgEquiv.restrictNormal (g⁻¹ * τ) H) x) = algebraMap H New.Ω x
        rw [AlgEquiv.restrictNormal_commutes, ← b.linearCombination_repr x,
          Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (g⁻¹ * τ) (algebraMap H New.Ω (b i)) = algebraMap H New.Ω (b i) :=
          Set.mem_iInter.mp hτW.2.2 i
        rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply F H New.Ω,
          AlgEquiv.commutes, hi]
      rw [map_mul, map_inv, inv_mul_eq_one] at hker; exact hker.symm
    have hpsi_eq : ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke) =
        ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) := by
      simp [dyadicTautChar, hres_eq]
    have hpsi_frob : ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke) =
        algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
          (diamondChar F H (dyadicHiRingOver F H E.O₀ D.τ) v) := by
      have hfrob := restrictNormalHom_eq_galFrob_of_isFrob (D.hS_ram v hv_S) hA hτ_frob
      simp [dyadicTautChar, groupRingToHecke, diamondChar, hfrob]
    have hcyc_frob : ((dyadicCycChar E τ : E.Heckeˣ) : E.Hecke) =
        (Ideal.absNorm v.asIdeal : E.Hecke) ^ (E.k - 1) := by
      have hcyc := hτ_frob.cyclotomicChar_eq 2 (hA.valuation_natCast_eq_one_iff.mpr hv2)
      simp [dyadicCycChar, hcyc]
    have hTv_sub : E.T v - (1 + ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke)) ∈
        dyadicEisensteinIdeal E := by
      change E.φ (E.T v - (1 + ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke))) = 0
      have h1 := E.φ_T v hv_S hv_T
      have h2 : E.φ ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke) =
          Ideal.Quotient.mk (Ideal.span {E.x})
            (diamondChar F H (dyadicHiRingOver F H E.O₀ D.τ) v) := by
        rw [hpsi_frob, AlgHom.commutes]; rfl
      have h3 : E.φ (E.T v - (1 + ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke))) =
          E.φ (E.T v) - (1 + E.φ ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke)) :=
        (map_sub E.φ _ _).trans (congrArg (E.φ (E.T v) - ·)
          ((map_add E.φ _ _).trans (congrArg (· + _) (map_one E.φ))))
      rw [h3, h1, h2, RingHom.map_add, RingHom.map_one]
      abel
    have ht_sub_Tv : t - E.T v ∈ dyadicEisensteinIdeal E := by
      rw [show t - E.T v = (2 : E.Hecke) ^ M * -((2 : E.Hecke) ^ N * Z.trace) by
        dsimp [t]; ring]
      exact Ideal.mul_mem_right _ _ hM
    have ht_mem : t - (((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) +
        ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke)) ∈ dyadicEisensteinIdeal E := by
      have heq : t - (((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) +
          ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke)) =
          (t - E.T v) + (E.T v - (1 + ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke))) -
            (((dyadicCycChar E τ : E.Heckeˣ) : E.Hecke) - 1) +
            (((dyadicCycChar E τ : E.Heckeˣ) : E.Hecke) -
              ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke)) := by
        rw [hpsi_eq]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ ht_sub_Tv hTv_sub)
        (dyadicCycChar_sub_one_mem E τ)) heps_sub
    have hd_mem : d - ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) *
        ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) ∈ dyadicEisensteinIdeal E := by
      have hdτ_eq : dτ = ((dyadicCycChar E τ : E.Heckeˣ) : E.Hecke) *
          ((dyadicTautChar E τ : E.Heckeˣ) : E.Hecke) := by
        rw [hpsi_frob, hcyc_frob, mul_comm]
      have heq : d - ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) *
          ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) =
          (2 : E.Hecke) ^ M * (-w) +
            (((dyadicCycChar E τ : E.Heckeˣ) : E.Hecke) -
              ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke)) *
              ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) := by
        have hd_sub : d - dτ = (2 : E.Hecke) ^ M * (-w) := by dsimp [d]; ring
        rw [← hd_sub, hdτ_eq, hpsi_eq]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hM) (Ideal.mul_mem_right _ _ heps_sub)
    exact ⟨⟨t, ht_eq, ht_mem⟩, ⟨d, hd_eq, hd_mem⟩⟩
  exact ⟨fun g ↦ (hmain g).1, fun g ↦ (hmain g).2⟩

end HypothesisVerification

end Cor72GaloisSetupHelper

end Lib.BrumerStark.DyadicRibet
