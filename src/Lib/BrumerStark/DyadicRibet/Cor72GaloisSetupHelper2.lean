module

public import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper1
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 2 for `Cor72GaloisSetup`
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

lemma dyadicCycChar_sub_one_mem (E : DyadicCongruenceDatum F H D Θ_sharp) [Algebra F New.Ω]
    (g : Gal(New.Ω/F)) :
    ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - 1 ∈ dyadicEisensteinIdeal E := by
  have hcong := E.k_cong (New.cyclotomicChar New.Ω 2 g)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hcong
  have htow : padicIntToHecke E (((New.cyclotomicChar New.Ω 2 g : ℤ_[2]ˣ) : ℤ_[2]) ^ (E.k - 1) - 1) =
      algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
        (algebraMap ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ)
          (((New.cyclotomicChar New.Ω 2 g : ℤ_[2]ˣ) : ℤ_[2]) ^ (E.k - 1) - 1)) := by
    rw [padicIntToHecke, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply E.O₀ (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke,
      IsScalarTower.algebraMap_apply ℤ_[2] E.O₀ (dyadicHiRingOver F H E.O₀ D.τ)]
  change E.φ (((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - 1) = 0
  have hval : ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - 1 =
      padicIntToHecke E (((New.cyclotomicChar New.Ω 2 g : ℤ_[2]ˣ) : ℤ_[2]) ^ (E.k - 1) - 1) := by
    simp [dyadicCycChar]
  rw [hval, htow, hc, AlgHom.commutes]
  have hx0 : Ideal.Quotient.mk (Ideal.span {E.x}) E.x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change Ideal.Quotient.mk (Ideal.span {E.x}) (E.x * c) = 0
  rw [map_mul, hx0, zero_mul]

/-- Residual indistinguishability `χ ≡ ψ (mod 𝔪_𝕋)` (`BS2` L531: `G` is a `2`-group and
`char(𝕋/𝔪) = 2`). -/
theorem dyadicHecke_res_indistinguishable (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] :
    ∀ g : Gal(New.Ω/F),
      ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) ∈
        IsLocalRing.maximalIdeal E.Hecke := by
  have hImax : dyadicEisensteinIdeal E ≤ IsLocalRing.maximalIdeal E.Hecke :=
    IsLocalRing.le_maximalIdeal (dyadicEisensteinIdeal_ne_top E)
  obtain ⟨M, hM⟩ := exists_two_pow_mem_dyadicEisensteinIdeal E
  have h2res : IsLocalRing.residue E.Hecke (2 : E.Hecke) = 0 := by
    have hMres : IsLocalRing.residue E.Hecke ((2 : E.Hecke) ^ M) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (hImax hM)
    rw [map_pow] at hMres; exact eq_zero_of_pow_eq_zero hMres
  intro g
  have hcyc : ((dyadicCycChar E g : E.Heckeˣ) : E.Hecke) - 1 ∈ IsLocalRing.maximalIdeal E.Hecke :=
    hImax (dyadicCycChar_sub_one_mem E g)
  have hpsi : ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) - 1 ∈ IsLocalRing.maximalIdeal E.Hecke := by
    obtain ⟨k, hk⟩ := D.hG_two (AlgEquiv.restrictNormalHom H g)
    have hpow : (dyadicTautChar E g) ^ 2 ^ k = 1 := by
      ext1; simp only [Units.val_pow_eq_pow_val, Units.val_one]
      change (groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ))) ^ 2 ^ k = 1
      rw [← map_pow, MonoidAlgebra.single_pow, one_pow, hk, ← MonoidAlgebra.one_def, map_one]
    have hres_pow : (IsLocalRing.residue E.Hecke ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke) - 1) ^ 2 ^ k = 0 := by
      have hpow_res : (IsLocalRing.residue E.Hecke ((dyadicTautChar E g : E.Heckeˣ) : E.Hecke)) ^ 2 ^ k = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
      have hsub : ∀ n : ℕ, ∀ z : IsLocalRing.ResidueField E.Hecke,
          (z - 1) ^ 2 ^ n = z ^ 2 ^ n - 1 := fun n ↦ by
        induction n with
        | zero => intro z; simp
        | succ n ih =>
          intro z
          rw [pow_succ, pow_mul, ih, sq]
          have h2 : (2 : IsLocalRing.ResidueField E.Hecke) = 0 := by
            rw [← map_ofNat (IsLocalRing.residue E.Hecke) 2]; exact h2res
          linear_combination -z ^ 2 ^ n * h2 + h2
      rw [hsub k, hpow_res, sub_self]
    exact (IsLocalRing.residue_eq_zero_iff _).mp (by
      rw [map_sub, map_one]; exact eq_zero_of_pow_eq_zero hres_pow)
  convert (IsLocalRing.maximalIdeal E.Hecke).sub_mem hcyc hpsi using 1
  ring

lemma restrictNormalHom_eq_galFrob_of_isFrob
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {v : HeightOneSpectrum (𝓞 F)} (hram : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {A : ValuationSubring New.Ω} (hA : New.IsPlaceOver A v)
    {τ : Gal(New.Ω/F)} (hτ : New.IsFrob A (Ideal.absNorm v.asIdeal) τ) :
    AlgEquiv.restrictNormalHom H τ = galFrob F H v := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  obtain ⟨u, hu, hu_below⟩ := hA.exists_above (L := H)
  let Q : Ideal (𝓞 H) := u.asIdeal
  have hQ_lo : Q.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu_below.symm⟩
  have hunr : Algebra.IsUnramifiedAt (𝓞 F) Q := hram Q inferInstance hQ_lo
  have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm v.asIdeal := by
    rw [← hQ_lo.over, Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  refine NumberField.isArithFrobAt_eq_of_isUnramifiedAt (fun x ↦ ?_)
    (TauCeti.ClassFieldTheory.ideleClassArtinMap_isArithFrobAt H v Q)
  rw [MulSemiringAction.toAlgHom_apply, hcard]
  have hlt := hτ.valuation_sub_pow_lt_one
    (A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A x⟩)
  have hsmul : τ • algebraMap H New.Ω (x : H) =
      algebraMap H New.Ω ((AlgEquiv.restrictNormalHom H τ • x : 𝓞 H) : H) :=
    (AlgEquiv.restrictNormal_commutes τ H (x : H)).symm
  rw [show τ • algebraMap H New.Ω (x : H) -
        (algebraMap H New.Ω (x : H)) ^ Ideal.absNorm v.asIdeal =
      algebraMap H New.Ω (((AlgEquiv.restrictNormalHom H τ • x -
        x ^ Ideal.absNorm v.asIdeal : 𝓞 H) : H)) by
    rw [hsmul]; simp [map_sub, map_pow]] at hlt
  exact (hu _).mp hlt

lemma exists_two_pow_clear_lattice (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] (G : DyadicGaloisRepDatum E) {ι : Type*} [Finite ι]
    (extra : ι → Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) :
    ∃ N : ℕ,
      (∀ y ∈ G.lattice, ∃ Z : Matrix (Fin 2) (Fin 2) E.Hecke,
        (2 : E.Hecke) ^ N • y = Z.map (algebraMap E.Hecke (FractionRing E.Hecke))) ∧
      (∀ k : ι, ∃ Z : Matrix (Fin 2) (Fin 2) E.Hecke,
        (2 : E.Hecke) ^ N • extra k = Z.map (algebraMap E.Hecke (FractionRing E.Hecke))) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := G.lattice_fg
  let B : (s ⊕ ι) → Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke) :=
    Sum.elim (fun x ↦ x.1) extra
  choose p hp using fun q : (s ⊕ ι) × Fin 2 × Fin 2 ↦
    IsLocalization.surj (nonZeroDivisors E.Hecke) (B q.1 q.2.1 q.2.2)
  let d : E.Hecke := ∏ q : (s ⊕ ι) × Fin 2 × Fin 2, (p q).2.1
  have hd : d ∈ nonZeroDivisors E.Hecke := Submonoid.prod_mem _ fun q _ ↦ (p q).2.2
  obtain ⟨N, hN⟩ := exists_two_pow_mem_span_hecke E hd
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hN
  have hclear (r : s ⊕ ι) : ∃ Z : Matrix (Fin 2) (Fin 2) E.Hecke,
      (2 : E.Hecke) ^ N • B r = Z.map (algebraMap E.Hecke (FractionRing E.Hecke)) := by
    refine ⟨Matrix.of fun i j ↦
      (p (r, i, j)).1 * (∏ q ∈ Finset.univ.erase (r, i, j), (p q).2.1) * c, ?_⟩
    ext i j
    have hprod : d = (p (r, i, j)).2.1 * ∏ q ∈ Finset.univ.erase (r, i, j), (p q).2.1 :=
      (Finset.mul_prod_erase Finset.univ (fun q ↦ (p q).2.1) (Finset.mem_univ (r, i, j))).symm
    simp only [Matrix.smul_apply, Algebra.smul_def, Matrix.map_apply, Matrix.of_apply]
    calc algebraMap E.Hecke (FractionRing E.Hecke) ((2 : E.Hecke) ^ N) * B r i j
        = algebraMap E.Hecke (FractionRing E.Hecke) (∏ q ∈ Finset.univ.erase (r, i, j), (p q).2.1) *
            algebraMap E.Hecke (FractionRing E.Hecke) c *
            (B r i j * algebraMap E.Hecke (FractionRing E.Hecke) (p (r, i, j)).2.1) := by
              rw [hc, hprod]; simp only [map_mul]; ring
      _ = _ := by rw [hp (r, i, j)]; simp only [map_mul]; ring
  refine ⟨N, fun y hy ↦ ?_, fun k ↦ hclear (Sum.inr k)⟩
  rw [← hs] at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hclear (Sum.inl ⟨x, hx⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Zx, hZx⟩ := hx
    obtain ⟨Zy, hZy⟩ := hy
    exact ⟨Zx + Zy, by rw [smul_add, hZx, hZy]; ext i j; simp⟩
  | smul a x _ hx =>
    obtain ⟨Zx, hZx⟩ := hx
    exact ⟨a • Zx, by
      rw [smul_comm, hZx]; ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply]
      rw [Algebra.smul_def, smul_eq_mul, map_mul]⟩

end HypothesisVerification

end Cor72GaloisSetupHelper

end Lib.BrumerStark.DyadicRibet
