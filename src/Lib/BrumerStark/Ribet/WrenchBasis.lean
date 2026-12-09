module

public import Lib.BrumerStark.Ribet.TraceCongruence
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
import Lib.BrumerStark.Ribet.DeterminantBound
import Lib.BrumerStark.Ribet.FiniteIndexIrreducible
import Lib.BrumerStark.Ribet.GlueEigensystems
import Lib.BrumerStark.Ribet.RingBridge
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Ribet's Wrench, Hensel Diagonalization, and Diagonal Congruences (DK §9.1–§9.3)

Constructs the global/local basis data `WrenchData E G` of Dasgupta–Kakde (2023), §9.1–§9.2:

* `exists_wrench_element` (DK Prop. 9.3): chooses `τ ∈ Gal(New.Ω/F)` restricting to `cmConjAut F H`
  such that for every `f ∈ Mbar` and `v ∣ ℓ`, the `ℓ`-ordinary line `V_{v,f}` is not stabilized by
  `ρ_f(τ)` (using `G.wrench` and B. H. Neumann's lemma
  `exists_mem_coset_not_mem_iUnion_of_infiniteIndex` from `FiniteIndexIrreducible`);
* `exists_wrenchData` (DK §9.2): Hensel-diagonalizes `ρProd(τ)` over the complete local ring `𝕋_𝔐`
  to `diag(λ₁, λ₂)` (`λ₁ ≡ 1, λ₂ ≡ -1 mod 𝔪`), producing `ρDiag = Q⁻¹ ρProd Q` and local
  change-of-basis matrices `M_loc v hv = [[A_v, B_v], [C_v, D_v]]` with `A_v, C_v ∈ Kˣ`
  (DK eq. (111));
* `diag_mem_Tsub_and_congr_I` (DK eqs. (118)–(120)): `a(σ), d(σ) ∈ 𝕋_𝔐` with
  `a(σ) ≡ ε_cyc^{k-1}(σ)` and `d(σ) ≡ ψ(σ) (mod I_sub)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.Ribet

section Wrench

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m}
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]

/-- The bundled global/local basis data of DK §9.1–§9.2 (Dasgupta–Kakde (2023), `L3722–3749`):
an element `τ ∈ Gal(New.Ω/F)` restricting to `cmConjAut F H`, Hensel eigenvalues
`λ₁, λ₂ ∈ 𝕋_𝔐`, a global basis `Q ∈ GL₂(K)` diagonalizing `ρProd(τ)`, and local change-of-basis
matrices `M_loc v hv ∈ GL₂(K)` for every `v ∣ ℓ` whose `(0, 0)` and `(1, 0)` entries are units
in `K = TotalFrac G` (DK eq. (111)). -/
structure WrenchData (E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m)
    (G : OrdinaryHilbertGaloisRepDatum E) where
  τ : Gal(New.Ω/F)
  τ_restrict_H : AlgEquiv.restrictNormalHom H τ = cmConjAut F H
  lam1 : E.Tsub
  lam2 : E.Tsub
  lam1_res : IsLocalRing.residue E.Tsub lam1 = 1
  lam2_res : IsLocalRing.residue E.Tsub lam2 = -1
  Q : GL (Fin 2) (TotalFrac G)
  conj_τ :
    (((Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
      (ρProd G τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
      (Q : Matrix (Fin 2) (Fin 2) (TotalFrac G))) =
      Matrix.diagonal ![TotalFrac.ofTsubHom G lam1, TotalFrac.ofTsubHom G lam2]
  M_loc : ∀ (v : HeightOneSpectrum (𝓞 F)), (ℓ : 𝓞 F) ∈ v.asIdeal → GL (Fin 2) (TotalFrac G)
  M_loc_ordinary : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (f : G.Mbar),
    IsOrdinaryBasisAt (G.ρ f) (New.placeOver v) (Ideal.absNorm v.asIdeal)
      (G.eig f (E.U v)) (TotalFrac.evalGL f (Q * M_loc v hv))
  A_isUnit : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal),
    IsUnit ((M_loc v hv : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 0)
  C_isUnit : ∀ (v : HeightOneSpectrum (𝓞 F)) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal),
    IsUnit ((M_loc v hv : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 0)

namespace WrenchData

variable {G : OrdinaryHilbertGaloisRepDatum E} (W : WrenchData E G)

/-- The globally conjugated representation `σ ↦ Q⁻¹ ρProd(σ) Q : Gal(New.Ω/F) →* GL₂(K)`. -/
def ρDiag : Gal(New.Ω/F) →* GL (Fin 2) (TotalFrac G) :=
  (MulAut.conj W.Q⁻¹).toMonoidHom.comp (ρProd G)

lemma ρDiag_apply (σ : Gal(New.Ω/F)) :
    (W.ρDiag σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) =
      (((W.Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
        (ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
        (W.Q : Matrix (Fin 2) (Fin 2) (TotalFrac G))) := by
  simp [ρDiag, mul_assoc]

/-- The `(0, 0)` matrix entry `a(σ)` of `ρDiag(σ)` (DK Dasgupta–Kakde (2023)). -/
def a (σ : Gal(New.Ω/F)) : TotalFrac G :=
  (W.ρDiag σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 0

/-- The `(0, 1)` matrix entry `b(σ)` of `ρDiag(σ)` (DK Dasgupta–Kakde (2023)). -/
def b (σ : Gal(New.Ω/F)) : TotalFrac G :=
  (W.ρDiag σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 1

/-- The `(1, 0)` matrix entry `c(σ)` of `ρDiag(σ)` (DK Dasgupta–Kakde (2023)). -/
def c (σ : Gal(New.Ω/F)) : TotalFrac G :=
  (W.ρDiag σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 0

/-- The `(1, 1)` matrix entry `d(σ)` of `ρDiag(σ)` (DK Dasgupta–Kakde (2023)). -/
def d (σ : Gal(New.Ω/F)) : TotalFrac G :=
  (W.ρDiag σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 1

/-- The quotient `A_v / C_v ∈ Kˣ` for a prime `v ∣ ℓ` (DK (116)). -/
def A_over_C (v : HeightOneSpectrum (𝓞 F)) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) : TotalFrac G :=
  (W.M_loc v hv : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 0 *
    (((W.C_isUnit v hv).unit⁻¹ : (TotalFrac G)ˣ) : TotalFrac G)

/-- `A_v / C_v` is a unit in `TotalFrac G`. -/
theorem A_over_C_isUnit (v : HeightOneSpectrum (𝓞 F)) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) :
    IsUnit (W.A_over_C v hv) :=
  (W.A_isUnit v hv).mul (Units.isUnit _)

/-- Multiplicativity formula `b(σ σ') = a(σ) b(σ') + b(σ) d(σ')` (DK Dasgupta–Kakde (2023)). -/
theorem b_mul (σ σ' : Gal(New.Ω/F)) :
    W.b (σ * σ') = W.a σ * W.b σ' + W.b σ * W.d σ' := by
  simp only [a, b, d, map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- `b(τ) = 0` since `ρDiag(τ)` is diagonal (DK Dasgupta–Kakde (2023)). -/
theorem b_tau_eq_zero : W.b W.τ = 0 := by
  rw [b, W.ρDiag_apply, W.conj_τ]
  simp

/-- `a(τ) = λ₁` and `d(τ) = λ₂` in `TotalFrac G`. -/
theorem diag_tau :
    W.a W.τ = TotalFrac.ofTsubHom G W.lam1 ∧
      W.d W.τ = TotalFrac.ofTsubHom G W.lam2 := by
  constructor
  · rw [a, W.ρDiag_apply, W.conj_τ]; simp
  · rw [d, W.ρDiag_apply, W.conj_τ]; simp

end WrenchData

private lemma exists_complexConj_restrict_H :
    ∃ c : Gal(New.Ω/F), New.IsComplexConj c ∧ AlgEquiv.restrictNormalHom H c = cmConjAut F H := by
  let j : New.Ω →+* ℂ := (IsAlgClosed.lift : New.Ω →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := New.exists_apply_smul_eq_of_comp_algebraMap_eq Gal(New.Ω/F) j (star j) <|
    RingHom.ext fun x ↦ (RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal (j.comp (algebraMap F New.Ω))) x).symm
  refine ⟨c, ⟨j, hc⟩, AlgEquiv.ext fun x ↦ (algebraMap H New.Ω).injective (j.injective ?_)⟩
  have hc' : j (c (algebraMap H New.Ω x)) = star (j (algebraMap H New.Ω x)) := hc _
  change j (algebraMap H New.Ω (c.restrictNormal H x)) = _; rw [AlgEquiv.restrictNormal_commutes, hc']
  exact (NumberField.IsCMField.complexEmbedding_complexConj H (j.comp (algebraMap H New.Ω)) x).symm

omit [NumberField F] [IsTotallyReal F] in
private lemma not_finiteIndex_stabilizer_of_isIrreducibleOnOpenSubgroups
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    (ρ : Gal(New.Ω/F) →* GL (Fin 2) O')
    (hirr : IsIrreducibleOnOpenSubgroups ρ) (hcont : IsAdicContinuousRep ρ)
    (M : GL (Fin 2) (FractionRing O')) :
    ¬ (subspaceStabilizer ((Matrix.GeneralLinearGroup.map (algebraMap O' (FractionRing O'))).comp ρ)
        (Submodule.span (FractionRing O')
          {fun i : Fin 2 ↦ (M : Matrix (Fin 2) (Fin 2) (FractionRing O')) i 0})).FiniteIndex := by
  classical
  let K' := FractionRing O'; let ρK := (Matrix.GeneralLinearGroup.map (algebraMap O' K')).comp ρ; let v : Fin 2 → K' := fun i ↦ (M : Matrix (Fin 2) (Fin 2) K') i 0
  have hv0 : v ≠ 0 := fun h0 ↦ by simpa [v, congrFun h0 0, congrFun h0 1, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun M.inv_mul 0) 0
  let Stab := subspaceStabilizer ρK (Submodule.span K' {v}); intro hfin
  let s0 := IsLocalization.sec (nonZeroDivisors O') (v 0); let s1 := IsLocalization.sec (nonZeroDivisors O') (v 1); let d : O' := (s0.2 : O') * (s1.2 : O')
  have hdK : algebraMap O' K' d ≠ 0 := fun h ↦ mul_ne_zero (nonZeroDivisors.ne_zero s0.2.2) (nonZeroDivisors.ne_zero s1.2.2) (IsFractionRing.injective O' K' (h.trans (map_zero _).symm))
  let w : Fin 2 → O' := fun i ↦ if i = 0 then s0.1 * (s1.2 : O') else s1.1 * (s0.2 : O')
  have hw (i : Fin 2) : algebraMap O' K' (w i) = algebraMap O' K' d * v i := by
    fin_cases i <;> [change algebraMap O' K' (s0.1 * (s1.2 : O')) = algebraMap O' K' ((s0.2 : O') * (s1.2 : O')) * v 0;
      change algebraMap O' K' (s1.1 * (s0.2 : O')) = algebraMap O' K' ((s0.2 : O') * (s1.2 : O')) * v 1] <;> · rw [map_mul, map_mul, ← IsLocalization.sec_spec (nonZeroDivisors O')]; ring
  let δ (g : Gal(New.Ω/F)) : O' := w 0 * ((ρ g : Matrix (Fin 2) (Fin 2) O') *ᵥ w) 1 - w 1 * ((ρ g : Matrix (Fin 2) (Fin 2) O') *ᵥ w) 0
  have hδ_iff (g : Gal(New.Ω/F)) : g ∈ Stab ↔ δ g = 0 := by
    let u := (ρK g : Matrix (Fin 2) (Fin 2) K') *ᵥ v
    have hmulv (i : Fin 2) : algebraMap O' K' (((ρ g : Matrix (Fin 2) (Fin 2) O') *ᵥ w) i) = algebraMap O' K' d * u i := by
      have hm (a b : Fin 2) : ((ρK g : Matrix (Fin 2) (Fin 2) K') a b) = algebraMap O' K' ((ρ g : Matrix (Fin 2) (Fin 2) O') a b) := rfl
      simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, hw, hm]; ring
    have hδK : algebraMap O' K' (δ g) = (algebraMap O' K' d) ^ 2 * (v 0 * u 1 - v 1 * u 0) := by simp only [δ, map_sub, map_mul, hw, hmulv]; ring
    rw [show δ g = 0 ↔ v 0 * u 1 - v 1 * u 0 = 0 from ⟨fun h ↦ (mul_eq_zero.mp (by rw [← hδK, h, map_zero])).resolve_left (pow_ne_zero 2 hdK), fun h ↦ IsFractionRing.injective O' K' (by rw [hδK, h, mul_zero, map_zero])⟩]
    refine ⟨fun hg ↦ ?_, fun h x hx ↦ ?_⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hg v (Submodule.subset_span rfl)); have hu0 : u 0 = c * v 0 := (congrFun hc 0).symm; have hu1 : u 1 = c * v 1 := (congrFun hc 1).symm; rw [hu0, hu1]; ring
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [Matrix.mulVec_smul]; refine Submodule.smul_mem _ c (Submodule.mem_span_singleton.mpr ?_)
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 ↦ hv0 (funext fun j ↦ by fin_cases j <;> assumption); refine ⟨u 1 / v 1, funext fun i ↦ ?_⟩; fin_cases i
        · change u 1 / v 1 * v 0 = u 0; rw [h0, mul_zero]; exact ((mul_eq_zero.mp (show v 1 * u 0 = 0 by linear_combination -h + h0 * u 1)).resolve_left h1).symm
        · change u 1 / v 1 * v 1 = u 1; exact div_mul_cancel₀ _ h1
      · refine ⟨u 0 / v 0, funext fun i ↦ ?_⟩; fin_cases i
        · change u 0 / v 0 * v 0 = u 0; exact div_mul_cancel₀ _ h0
        · change u 0 / v 0 * v 1 = u 1; rw [div_mul_eq_mul_div, show u 0 * v 1 = v 0 * u 1 by linear_combination -h, mul_div_cancel_left₀ _ h0]
  have hclosed : IsClosed (Stab : Set Gal(New.Ω/F)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro g hg
    obtain ⟨n, hn⟩ : ∃ n : ℕ, δ g ∉ IsLocalRing.maximalIdeal O' ^ n := by
      by_contra! h; have hbot := Ideal.mem_iInf.mpr h; rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal O') Ideal.IsPrime.ne_top', Ideal.mem_bot] at hbot; exact hg ((hδ_iff g).mpr hbot)
    refine ⟨(fun h : Gal(New.Ω/F) ↦ g⁻¹ * h) ⁻¹' {h | ∀ i j : Fin 2, (ρ h : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈ IsLocalRing.maximalIdeal O' ^ n},
      fun h hh hmem ↦ ?_, (hcont n).preimage (continuous_const_mul g⁻¹), fun i j ↦ by simp⟩
    let q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n)
    have hm (i j : Fin 2) : q ((ρ h : Matrix (Fin 2) (Fin 2) O') i j) = q ((ρ g : Matrix (Fin 2) (Fin 2) O') i j) := by
      apply Ideal.Quotient.eq.mpr; rw [show ρ h = ρ g * ρ (g⁻¹ * h) by rw [← map_mul, mul_inv_cancel_left], Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      have hmul1 : (ρ g : Matrix (Fin 2) (Fin 2) O') i 0 * (1 : Matrix (Fin 2) (Fin 2) O') 0 j + (ρ g : Matrix (Fin 2) (Fin 2) O') i 1 * (1 : Matrix (Fin 2) (Fin 2) O') 1 j = (ρ g : Matrix (Fin 2) (Fin 2) O') i j := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Matrix.mul_one (ρ g : Matrix (Fin 2) (Fin 2) O')) i) j
      convert Ideal.add_mem _ (Ideal.mul_mem_left _ ((ρ g : Matrix (Fin 2) (Fin 2) O') i 0) (hh 0 j)) (Ideal.mul_mem_left _ ((ρ g : Matrix (Fin 2) (Fin 2) O') i 1) (hh 1 j)) using 1; rw [← hmul1]; ring
    have hq : q (δ h) = q (δ g) := by simp only [δ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_sub, map_add, map_mul, hm]
    rw [(hδ_iff h).mp hmem, map_zero] at hq; exact hn (Ideal.Quotient.eq_zero_iff_mem.mp hq.symm)
  have hopen : IsOpen (Stab : Set Gal(New.Ω/F)) := by
    have : Finite (Gal(New.Ω/F) ⧸ Stab) := Subgroup.finite_quotient_of_finiteIndex
    rw [← isClosed_compl_iff, show (Stab : Set Gal(New.Ω/F))ᶜ = ⋃ (q : {q : Gal(New.Ω/F) ⧸ Stab // q ≠ QuotientGroup.mk 1}), (fun x : Gal(New.Ω/F) ↦ q.1.out⁻¹ * x) ⁻¹' (Stab : Set Gal(New.Ω/F)) from by
      ext x; simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_preimage, Subtype.exists]
      refine ⟨fun hx ↦ ⟨QuotientGroup.mk x, fun h1 ↦ hx (by simpa [QuotientGroup.eq] using h1), QuotientGroup.eq.mp (Quotient.out_eq _)⟩, fun ⟨q, hq, hmem⟩ hx ↦ hq ?_⟩
      have heq : QuotientGroup.mk q.out = QuotientGroup.mk x := QuotientGroup.eq.mpr hmem; have hqout : QuotientGroup.mk (s := Stab) q.out = q := Quotient.out_eq q; rw [hqout] at heq; rw [heq, QuotientGroup.eq]; simpa using hx]
    exact isClosed_iUnion_of_finite fun q ↦ hclosed.preimage (continuous_const_mul q.1.out⁻¹)
  obtain ⟨g, hg, hnot⟩ := hirr Stab hopen v hv0; exact hnot _ (Submodule.mem_span_singleton.mp (hg v (Submodule.subset_span rfl))).choose_spec.symm

/-- **Dasgupta–Kakde Proposition 9.3** (Dasgupta–Kakde (2023)): given chosen `ℓ`-ordinary bases
`M f v hv` at `New.placeOver v` for all `f ∈ Mbar` and `v ∣ ℓ`, there exists `τ ∈ Gal(New.Ω/F)`
restricting to `cmConjAut F H` such that no line `V_{v,f}` is stabilized by `ρ_f(τ)`. -/
theorem exists_wrench_element (G : OrdinaryHilbertGaloisRepDatum E)
    (M : ∀ (_f : G.Mbar) (v : HeightOneSpectrum (𝓞 F)), (ℓ : 𝓞 F) ∈ v.asIdeal →
      GL (Fin 2) (FractionRing G.O'))
    (hM : ∀ f v hv, IsOrdinaryBasisAt (G.ρ f) (New.placeOver v)
      (Ideal.absNorm v.asIdeal) (G.eig f (E.U v)) (M f v hv)) :
    ∃ τ : Gal(New.Ω/F),
      AlgEquiv.restrictNormalHom H τ = cmConjAut F H ∧
      ∀ f v hv, conjByGL (M f v hv) (repMatrixK (G.ρ f) τ) 1 0 ≠ 0 := by
  classical
  obtain ⟨c, hc_conj, hc_H⟩ := exists_complexConj_restrict_H (F := F) (H := H)
  have hℓ0 : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  have : Finite {v : HeightOneSpectrum (𝓞 F) // (ℓ : 𝓞 F) ∈ v.asIdeal} := Set.Finite.to_subtype ((Ideal.finite_factors hℓ0).subset
    (show {v : HeightOneSpectrum (𝓞 F) | (ℓ : 𝓞 F) ∈ v.asIdeal} ⊆ {v | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 F)}} from fun _ hv ↦ Ideal.dvd_span_singleton.mpr hv))
  let LH : IntermediateField F New.Ω := (IsScalarTower.toAlgHom F H New.Ω).fieldRange
  have : FiniteDimensional F LH := ((IsScalarTower.toAlgHom F H New.Ω).equivFieldRange).toLinearEquiv.finiteDimensional
  have hL_cm (f : G.Mbar) : ∃ K : IntermediateField F New.Ω, FiniteDimensional F K ∧ (IsCMWrenchCompatible ℓ (G.ρ f) (fun v ↦ G.eig f (E.U v)) →
      ∀ τ' c' : Gal(New.Ω/F), New.IsComplexConj c' → (∀ x ∈ K, τ' x = c' x) → ∀ v hv, conjByGL (M f v hv) (repMatrixK (G.ρ f) τ') 1 0 ≠ 0) := by
    by_cases h : IsCMWrenchCompatible ℓ (G.ρ f) (fun v ↦ G.eig f (E.U v))
    · exact ⟨h.choose, h.choose_spec.1, fun _ τ' c' hc ha v hv ↦
        h.choose_spec.2 τ' c' hc ha v hv (New.placeOver v) (New.FinPlace.isPlaceOver_placeOver v) (M f v hv) (hM f v hv)⟩
    · exact ⟨⊥, inferInstance, fun h' ↦ absurd h' h⟩
  choose L_cm hL_fd hL_prop using hL_cm; let H₀ := LH.fixingSubgroup ⊓ ⨅ f : G.Mbar, (L_cm f).fixingSubgroup
  have hH₀_open : IsOpen (H₀ : Set Gal(New.Ω/F)) := by
    rw [show (H₀ : Set Gal(New.Ω/F)) = (LH.fixingSubgroup : Set Gal(New.Ω/F)) ∩ ⋂ f : G.Mbar, ((L_cm f).fixingSubgroup : Set Gal(New.Ω/F)) by ext x; simp [H₀]]
    exact (IntermediateField.fixingSubgroup_isOpen LH).inter (isOpen_iInter_of_finite fun f ↦ IntermediateField.fixingSubgroup_isOpen (L_cm f))
  have : H₀.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ H₀ (H₀.quotient_finite_of_isOpen hH₀_open)
  let ρK (f : G.Mbar) := (Matrix.GeneralLinearGroup.map (algebraMap G.O' (FractionRing G.O'))).comp (G.ρ f)
  let Ksub : {p : G.Mbar × {v : HeightOneSpectrum (𝓞 F) // (ℓ : 𝓞 F) ∈ v.asIdeal} // IsIrreducibleOnOpenSubgroups (G.ρ p.1)} → Subgroup Gal(New.Ω/F) :=
    fun p ↦ subspaceStabilizer (ρK p.1.1) (Submodule.span (FractionRing G.O') {fun i : Fin 2 ↦ (M p.1.1 p.1.2.1 p.1.2.2 : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i 0})
  obtain ⟨τ, hτH₀, hτK⟩ := exists_mem_coset_not_mem_iUnion_of_infiniteIndex (H₀ := H₀) c Ksub fun p ↦
    not_finiteIndex_stabilizer_of_isIrreducibleOnOpenSubgroups (G.ρ p.1.1) p.2 (G.continuous p.1.1) (M p.1.1 p.1.2.1 p.1.2.2)
  have hτ_H : AlgEquiv.restrictNormalHom H τ = cmConjAut F H := by
    rw [← hc_H]; ext x; apply (algebraMap H New.Ω).injective; change algebraMap H New.Ω (τ.restrictNormal H x) = algebraMap H New.Ω (c.restrictNormal H x)
    rw [AlgEquiv.restrictNormal_commutes τ H x, AlgEquiv.restrictNormal_commutes c H x,
      show τ (algebraMap H New.Ω x) = c ((c⁻¹ * τ) (algebraMap H New.Ω x)) from by simp,
      (IntermediateField.mem_fixingSubgroup_iff LH _).mp hτH₀.1 (algebraMap H New.Ω x) ⟨x, rfl⟩]
  refine ⟨τ, hτ_H, fun f v hv ↦ ?_⟩; rcases G.wrench f with hirr | hcm
  · intro h0; apply hτK ⟨⟨f, ⟨v, hv⟩⟩, hirr⟩; intro x hx; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ a (Submodule.mem_span_singleton.mpr ?_); let Mv := M f v hv
    let col0 : Fin 2 → FractionRing G.O' := fun i ↦ (Mv : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i 0
    have hcol0 : (Mv : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) *ᵥ Pi.single 0 1 = col0 := by ext i; simp [col0, Matrix.mulVec_single]
    have hmul : (ρK f τ : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) *ᵥ col0 = (Mv : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) *ᵥ (conjByGL Mv (repMatrixK (G.ρ f) τ) *ᵥ Pi.single 0 1) := by
      rw [← hcol0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, conjByGL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]; rfl
    have hconj0 : conjByGL Mv (repMatrixK (G.ρ f) τ) *ᵥ Pi.single 0 1 = conjByGL Mv (repMatrixK (G.ρ f) τ) 0 0 • Pi.single 0 1 := by
      ext i; fin_cases i <;> [simp [Matrix.mulVec_single, Fin.isValue]; simp [Mv, Matrix.mulVec_single, Fin.isValue, h0]]
    rw [hmul, hconj0, Matrix.mulVec_smul, hcol0]; exact ⟨_, rfl⟩
  · refine hL_prop f hcm τ c hc_conj (fun x hx ↦ ?_) v hv
    rw [show τ x = c ((c⁻¹ * τ) x) from by simp, (IntermediateField.mem_fixingSubgroup_iff (L_cm f) _).mp (Subgroup.mem_iInf.mp hτH₀.2 f) x hx]

omit [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private lemma isUnit_two_Tsub : IsUnit (2 : E.Tsub) := by simpa only [map_ofNat] using (isUnit_two_padicInt D.hℓ_odd).map (padicIntToTsub E)

omit [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private lemma isUnit_sub_of_residues_eq {x y : E.Tsub} (hx : IsLocalRing.residue E.Tsub x = 1) (hy : IsLocalRing.residue E.Tsub y = -1) : IsUnit (x - y) :=
  (IsLocalRing.residue_ne_zero_iff_isUnit _).mp fun h0 ↦ (IsLocalRing.residue_ne_zero_iff_isUnit (2 : E.Tsub)).mpr (isUnit_two_Tsub (E := E)) <| by
    let r := IsLocalRing.residue E.Tsub; change r (x - y) = 0 at h0; rw [r.map_sub, hx, hy, sub_neg_eq_add, ← r.map_one, ← r.map_add, one_add_one_eq_two] at h0; exact h0

/-- Existence of the bundled `WrenchData E G` (DK Prop. 9.3 + Hensel diagonalization + eq. (111), `L3722–3749`). -/
theorem exists_wrenchData [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (G : OrdinaryHilbertGaloisRepDatum E) :
    Nonempty (WrenchData E G) := by
  have := E.isAdicComplete_Tsub; choose M_ord hM_ord using fun f v hv ↦ G.ordinary f v hv (New.placeOver v) (New.FinPlace.isPlaceOver_placeOver v)
  obtain ⟨τ, hτ_H, hτ_wrench⟩ := exists_wrench_element G M_ord hM_ord; obtain ⟨t, d, ht, hd, ht_res, hd_res⟩ := trace_det_tau_mod_maxIdeal E hG'_coprime hG'_index hχ_odd hΘ_not_unit G hτ_H
  let P : Polynomial E.Tsub := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d; let r := IsLocalRing.residue E.Tsub
  have h1 : (Polynomial.C t * Polynomial.X).degree < (Polynomial.X ^ 2 : Polynomial E.Tsub).degree := (Polynomial.degree_C_mul_X_le t).trans_lt (by rw [Polynomial.degree_X_pow]; decide)
  have hP_monic : P.Monic := ((Polynomial.monic_X_pow 2).sub_of_left h1).add_of_left (Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]; decide))
  have hPr : P.map r = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, ht_res, hd_res, Polynomial.C_0, zero_mul, sub_zero, Polynomial.C_neg, Polynomial.C_1, sub_neg_eq_add, sub_mul, mul_add, mul_add, mul_one, one_mul, one_mul, sq, ← sub_sub, add_sub_cancel_right, sub_eq_add_neg]
  have hder : P.derivative = Polynomial.C 2 * Polynomial.X - Polynomial.C t := by simp only [P, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Nat.cast_ofNat, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero, Nat.reduceSub, pow_one, Polynomial.C_ofNat]
  have hroot (a₀ : E.Tsub) (ha₀ : a₀ = 1 ∨ a₀ = -1) : ∃ α : E.Tsub, P.IsRoot α ∧ r α = r a₀ := by
    have heval : P.eval a₀ ∈ IsLocalRing.maximalIdeal E.Tsub := by rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval_map_apply, hPr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]; rcases ha₀ with rfl | rfl <;> [rw [r.map_one, sub_self, zero_mul]; rw [r.map_neg, r.map_one, sub_self, mul_zero]]
    have hdu : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal E.Tsub) (P.derivative.eval a₀)) := by
      change IsUnit (r (P.derivative.eval a₀)); have hr2 : r 2 = 2 := by rw [← one_add_one_eq_two, r.map_add, r.map_one, one_add_one_eq_two]
      rw [hder, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, ← one_add_one_eq_two, r.map_sub, r.map_mul, r.map_add, r.map_one, ht_res, sub_zero]
      rcases ha₀ with rfl | rfl
      · rw [r.map_one, mul_one, one_add_one_eq_two, ← hr2]; exact isUnit_two_Tsub.map r
      · rw [r.map_neg, r.map_one, mul_neg_one, one_add_one_eq_two, ← hr2, ← r.map_neg]; exact isUnit_two_Tsub.neg.map r
    obtain ⟨α, hα, hα'⟩ := HenselianRing.is_henselian P hP_monic a₀ heval hdu; exact ⟨α, hα, by rwa [← sub_eq_zero, ← r.map_sub, IsLocalRing.residue_eq_zero_iff]⟩
  obtain ⟨lam1, hlam1_root, hlam1_res'⟩ := hroot 1 (Or.inl rfl); obtain ⟨lam2, hlam2_root, hlam2_res'⟩ := hroot (-1) (Or.inr rfl)
  have hlam1_res : r lam1 = 1 := hlam1_res'.trans r.map_one; have hlam2_res : r lam2 = -1 := hlam2_res'.trans (by rw [r.map_neg, r.map_one]); have hdiff_unit : IsUnit (lam1 - lam2) := isUnit_sub_of_residues_eq hlam1_res hlam2_res
  have hQ_f : ∀ f : G.Mbar, ∃ Q_f : GL (Fin 2) (FractionRing G.O'),
      (((Q_f⁻¹ : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) * repMatrixK (G.ρ f) τ * (Q_f : Matrix (Fin 2) (Fin 2) (FractionRing G.O'))) =
        Matrix.diagonal ![((TotalFrac.ofTsubHom G lam1).val f), ((TotalFrac.ofTsubHom G lam2).val f)] := fun f ↦ by
    let K' := FractionRing G.O'; let φ := (TotalFrac.evalHom f).comp (TotalFrac.ofTsubHom G); let Mf := repMatrixK (G.ρ f) τ
    have hPf : P.map φ = Mf.charpoly := by rw [Matrix.charpoly_fin_two]; simp only [P, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, show φ t = Mf.trace by change (TotalFrac.ofTsubHom G t).val f = Mf.trace; rw [ht]; rfl, show φ d = Mf.det by change (TotalFrac.ofTsubHom G d).val f = Mf.det; rw [hd]; rfl]
    have heig (γ : E.Tsub) (hγ : P.IsRoot γ) : ∃ w, Module.End.HasEigenvector (Matrix.toLin' Mf) (φ γ) w := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (by rw [Polynomial.IsRoot, Matrix.charpoly_toLin', ← hPf, Polynomial.eval_map_apply, hγ.eq_zero, map_zero])).exists_hasEigenvector
    obtain ⟨w1, hw1⟩ := heig lam1 hlam1_root; obtain ⟨w2, hw2⟩ := heig lam2 hlam2_root
    have hne : φ lam1 ≠ φ lam2 := fun h ↦ by have hu := hdiff_unit.map φ; rw [RingHom.map_sub, h, sub_self] at hu; exact not_isUnit_zero hu
    let Q₀ : Matrix (Fin 2) (Fin 2) K' := Matrix.of fun i j ↦ ![w1, w2] j i
    have hli : LinearIndependent K' Q₀.col := by
      rw [show Q₀.col = ![w1, w2] by ext j i; fin_cases j <;> simp [Q₀]]; refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' Mf) ![φ lam1, φ lam2] ?_ _ (Fin.forall_fin_two.mpr ⟨hw1, hw2⟩)
      intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne
    have hQ : IsUnit Q₀ := Matrix.linearIndependent_col_iff_isUnit.mp hli; refine ⟨hQ.unit, ?_⟩
    have hMQ : Mf * Q₀ = Q₀ * Matrix.diagonal ![φ lam1, φ lam2] := by
      ext i j; rw [Matrix.mul_diagonal]; fin_cases j
      · have hw := congrFun hw1.apply_eq_smul i; simp only [Matrix.mul_apply, Fin.sum_univ_two, Q₀, Matrix.of_apply]; change Mf i 0 * w1 0 + Mf i 1 * w1 1 = w1 i * φ lam1; rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hw; exact hw.trans (mul_comm _ _)
      · have hw := congrFun hw2.apply_eq_smul i; simp only [Matrix.mul_apply, Fin.sum_univ_two, Q₀, Matrix.of_apply]; change Mf i 0 * w2 0 + Mf i 1 * w2 1 = w2 i * φ lam2; rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hw; exact hw.trans (mul_comm _ _)
    rw [Matrix.mul_assoc, hQ.unit_spec, hMQ, ← Matrix.mul_assoc, hQ.val_inv_mul, Matrix.one_mul]; rfl
  choose Q_f hQ_f using hQ_f; let Q := TotalFrac.mkGL Q_f; let M_loc v hv := Q⁻¹ * TotalFrac.mkGL (fun f ↦ M_ord f v hv)
  have hconj_τ : (((Q⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) * (ρProd G τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) * (Q : Matrix (Fin 2) (Fin 2) (TotalFrac G))) = Matrix.diagonal ![TotalFrac.ofTsubHom G lam1, TotalFrac.ofTsubHom G lam2] := by
    ext i j f; have hf := congrFun (congrFun (hQ_f f) i) j; have hdiag (k : Fin 2) : (![TotalFrac.ofTsubHom G lam1, TotalFrac.ofTsubHom G lam2] k).val f = ![((TotalFrac.ofTsubHom G lam1).val f), ((TotalFrac.ofTsubHom G lam2).val f)] k := by fin_cases k <;> rfl
    by_cases hij : i = j <;> simpa [Q, TotalFrac.mkGL, ρProd, repMatrixK, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, hij, hdiag] using hf
  have hAC v hv (f : G.Mbar) : ((M_loc v hv : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 0 0).val f ≠ 0 ∧ ((M_loc v hv : Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 0).val f ≠ 0 := by
    let Nf := TotalFrac.evalGL f (M_loc v hv); have h1 : Nf = (Q_f f)⁻¹ * M_ord f v hv := by simp [Nf, M_loc, map_mul, map_inv, Q]
    have hNf_conj : (((Nf⁻¹ : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) * Matrix.diagonal ![((TotalFrac.ofTsubHom G lam1).val f), ((TotalFrac.ofTsubHom G lam2).val f)] * (Nf : Matrix (Fin 2) (Fin 2) (FractionRing G.O'))) = conjByGL (M_ord f v hv) (repMatrixK (G.ρ f) τ) := by rw [← hQ_f f, conjByGL, h1]; simp [mul_assoc]
    have h10_ne := hτ_wrench f v hv; rw [← hNf_conj, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two] at h10_ne; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add] at h10_ne
    constructor <;> intro hzero <;> apply h10_ne <;> [change (Nf : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) 0 0 = 0 at hzero; change (Nf : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) 1 0 = 0 at hzero] <;> · rw [hzero]; ring
  exact ⟨{
    τ := τ, τ_restrict_H := hτ_H, lam1 := lam1, lam2 := lam2, lam1_res := hlam1_res, lam2_res := hlam2_res, Q := Q, conj_τ := hconj_τ, M_loc := M_loc,
    M_loc_ordinary := fun v hv f ↦ by rw [show TotalFrac.evalGL f (Q * M_loc v hv) = M_ord f v hv by simp [M_loc, mul_inv_cancel_left]]; exact hM_ord f v hv,
    A_isUnit := fun v hv ↦ (TotalFrac.isUnit_iff _).mpr fun f ↦ (hAC v hv f).1, C_isUnit := fun v hv ↦ (TotalFrac.isUnit_iff _).mpr fun f ↦ (hAC v hv f).2 }⟩

/-- **DK eqs. (118)–(120)** (Dasgupta–Kakde (2023)): in the Hensel-diagonalized basis `W`,
for every `σ ∈ Gal(New.Ω/F)`, the diagonal entries `a(σ)` and `d(σ)` lie in `𝕋_𝔐` and satisfy
`a(σ) ≡ ε_cyc^{k-1}(σ) (mod I_sub)` and `d(σ) ≡ ψ(σ) (mod I_sub)`. -/
theorem diag_mem_Tsub_and_congr_I [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    {G : OrdinaryHilbertGaloisRepDatum E} (W : WrenchData E G) (σ : Gal(New.Ω/F)) :
    ∃ aT dT : E.Tsub,
      TotalFrac.ofTsubHom G aT = W.a σ ∧
      TotalFrac.ofTsubHom G dT = W.d σ ∧
      aT - padicIntToTsub E (epsPow E σ).val ∈ I_sub E ∧
      dT - algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub
        (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val ∈ I_sub E := by
  let _ := hΘ_not_unit; let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ; let ε : Gal(New.Ω/F) →* E.Tsubˣ := (Units.map (padicIntToTsub E).toMonoidHom).comp (epsPow E)
  let ψ : Gal(New.Ω/F) →* E.Tsubˣ := (Units.map (algebraMap RΨ E.Tsub).toMonoidHom).comp (psiGal (O := O) (G' := G') (χ := χ) (θ := θ))
  have hψτ : (ψ W.τ : E.Tsub) = -1 := by
    let c' : G' := ⟨cmConjAut F H, cmConjAut_mem_G' D.hℓ_odd hG'_index⟩; have hχc : (χ c' : O) = -1 := by rw [hχ_odd c' rfl]; simp
    have hpsi : (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) W.τ).val = (-1 : RΨ) := by
      change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) RΨ (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H W.τ) (1 : ℤ)) = -1
      rw [W.τ_restrict_H, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ) RΨ, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra O (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ)]
      simp only [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, map_one, Ideal.Quotient.algebraMap_eq]
      have hrel : Ideal.Quotient.mk (Ideal.span (Set.range fun g : G' ↦ MonoidAlgebra.single (g : H ≃ₐ[F] H) (1 : O) - MonoidAlgebra.single (1 : H ≃ₐ[F] H) (χ g : O))) (MonoidAlgebra.single (cmConjAut F H) (1 : O)) = -1 := by
        rw [← sub_eq_zero, sub_neg_eq_add, ← (Ideal.Quotient.mk _).map_one, ← (Ideal.Quotient.mk _).map_add, MonoidAlgebra.one_def, Ideal.Quotient.eq_zero_iff_mem,
          show MonoidAlgebra.single (cmConjAut F H) (1 : O) + MonoidAlgebra.single (1 : H ≃ₐ[F] H) 1 = MonoidAlgebra.single (c' : H ≃ₐ[F] H) (1 : O) - MonoidAlgebra.single (1 : H ≃ₐ[F] H) (χ c' : O) from by rw [hχc, MonoidAlgebra.single_neg, sub_neg_eq_add]]
        exact Ideal.subset_span ⟨c', rfl⟩
      change Ideal.Quotient.mk (annihilatorIdeal θ) _ = -1; rw [hrel, (Ideal.Quotient.mk (annihilatorIdeal θ)).map_neg, (Ideal.Quotient.mk _).map_one]
    change algebraMap RΨ E.Tsub (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) W.τ).val = -1; rw [hpsi, (algebraMap RΨ E.Tsub).map_neg, (algebraMap RΨ E.Tsub).map_one]
  have htr_eq g : (W.ρDiag g : Matrix (Fin 2) (Fin 2) (TotalFrac G)).trace = (ρProd G g : Matrix (Fin 2) (Fin 2) (TotalFrac G)).trace := by rw [W.ρDiag_apply, Matrix.trace_mul_cycle]; simp
  have hdet_τ : W.lam1 * W.lam2 = -(ε W.τ : E.Tsub) := by
    apply TotalFrac.ofTsubHom_injective G; rw [(TotalFrac.ofTsubHom G).map_mul, ← W.diag_tau.1, ← W.diag_tau.2]
    have hd1 : W.a W.τ * W.d W.τ = (W.ρDiag W.τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det := by rw [W.ρDiag_apply, W.conj_τ, Matrix.det_diagonal]; simp [W.diag_tau]
    have hd2 : (W.ρDiag W.τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det = (ρProd G W.τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det := by rw [W.ρDiag_apply, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]; simp
    rw [hd1, hd2, det_ρProd_eq G W.τ, (TotalFrac.ofTsubHom G).map_neg, ← ofTsubHom_padicIntToTsub E G (epsPow E W.τ).val,
      show algebraMap RΨ (TotalFrac G) (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) W.τ).val = TotalFrac.ofTsubHom G (ψ W.τ : E.Tsub) from rfl, hψτ, (TotalFrac.ofTsubHom G).map_neg, (TotalFrac.ofTsubHom G).map_one, neg_one_mul]; rfl
  choose t ht ht_congr using fun g ↦ trace_congr_I E hG'_coprime hG'_index G g
  have htτ : t W.τ = W.lam1 + W.lam2 := by apply TotalFrac.ofTsubHom_injective G; rw [ht W.τ, ← htr_eq W.τ, W.ρDiag_apply, W.conj_τ, Matrix.trace_diagonal, (TotalFrac.ofTsubHom G).map_add]; simp
  have hsum_τ : W.lam1 + W.lam2 - ((ε W.τ : E.Tsub) - 1) ∈ I_sub E := by
    rw [← htτ]; have hc := ht_congr W.τ; rw [show (algebraMap RΨ E.Tsub) (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) W.τ).val = (ψ W.τ : E.Tsub) from rfl, show padicIntToTsub E (epsPow E W.τ).val = (ε W.τ : E.Tsub) from rfl, hψτ] at hc; convert hc using 1; rw [sub_eq_add_neg (ε W.τ : E.Tsub) 1]
  have hprod_mem : (W.lam1 - (ε W.τ : E.Tsub)) * (W.lam1 + 1) ∈ I_sub E := by rw [show (W.lam1 - (ε W.τ : E.Tsub)) * (W.lam1 + 1) = W.lam1 * (W.lam1 + W.lam2 - ((ε W.τ : E.Tsub) - 1)) - (W.lam1 * W.lam2 + (ε W.τ : E.Tsub)) by rw [sub_mul, mul_sub, mul_add, mul_add, mul_add, mul_sub, mul_one, mul_one, mul_comm (ε W.τ : E.Tsub)]; abel]; rw [hdet_τ, neg_add_cancel, sub_zero]; exact Ideal.mul_mem_left _ _ hsum_τ
  obtain ⟨u1, hu1⟩ : IsUnit (W.lam1 + 1) := by rw [← sub_neg_eq_add]; exact isUnit_sub_of_residues_eq W.lam1_res (by rw [(IsLocalRing.residue E.Tsub).map_neg, (IsLocalRing.residue E.Tsub).map_one])
  have hlam1_I : W.lam1 - (ε W.τ : E.Tsub) ∈ I_sub E := by rw [show W.lam1 - (ε W.τ : E.Tsub) = (↑u1⁻¹ : E.Tsub) * ((W.lam1 - (ε W.τ : E.Tsub)) * (W.lam1 + 1)) by rw [← hu1, mul_left_comm, Units.inv_mul, mul_one]]; exact Ideal.mul_mem_left _ _ hprod_mem
  have hlam2_I : W.lam2 - (-1 : E.Tsub) ∈ I_sub E := by rw [show W.lam2 - (-1 : E.Tsub) = (W.lam1 + W.lam2 - ((ε W.τ : E.Tsub) - 1)) - (W.lam1 - (ε W.τ : E.Tsub)) by rw [sub_neg_eq_add]; abel]; exact Ideal.sub_mem _ hsum_τ hlam1_I
  obtain ⟨u, hu⟩ := isUnit_sub_of_residues_eq W.lam1_res W.lam2_res; let aT : E.Tsub := (↑u⁻¹ : E.Tsub) * (t (W.τ * σ) - W.lam2 * t σ); let dT : E.Tsub := t σ - aT; obtain ⟨h0, _⟩ := mul_diag_entries_eq_trace_sub W.ρDiag W.conj_τ σ
  have haT_eq : TotalFrac.ofTsubHom G aT = W.a σ := by
    let f := TotalFrac.ofTsubHom G; have huK : f (↑u⁻¹ : E.Tsub) * (f W.lam1 - f W.lam2) = 1 := by rw [← f.map_sub, ← hu, ← f.map_mul, Units.inv_mul, f.map_one]
    have h0' : (f W.lam1 - f W.lam2) * W.a σ = f (t (W.τ * σ) - W.lam2 * t σ) := by rw [f.map_sub, f.map_mul, ht (W.τ * σ), ht σ, ← htr_eq (W.τ * σ), ← htr_eq σ]; exact h0
    rw [show aT = (↑u⁻¹ : E.Tsub) * (t (W.τ * σ) - W.lam2 * t σ) from rfl, f.map_mul, ← h0', ← mul_assoc, huK, one_mul]
  have hdT_eq : TotalFrac.ofTsubHom G dT = W.d σ := by have htr_diag : W.a σ + W.d σ = (W.ρDiag σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).trace := (Matrix.trace_fin_two _).symm; dsimp only [dT]; rw [(TotalFrac.ofTsubHom G).map_sub, haT_eq, ht σ, ← htr_eq σ, ← htr_diag, add_sub_cancel_left]
  let q := Ideal.Quotient.mk (I_sub E); have hq_lam1 : q W.lam1 = q (ε W.τ : E.Tsub) := Ideal.Quotient.eq.2 hlam1_I; have hq_lam2 : q W.lam2 = q (-1 : E.Tsub) := Ideal.Quotient.eq.2 hlam2_I
  have hq_t g : q (t g) = q (ε g : E.Tsub) + q (ψ g : E.Tsub) := by rw [← q.map_add]; exact Ideal.Quotient.eq.2 (ht_congr g)
  have hq_a : q (W.lam1 - W.lam2) * q aT = q (W.lam1 - W.lam2) * q (ε σ : E.Tsub) := by
    have ha_mul : (W.lam1 - W.lam2) * aT = t (W.τ * σ) - W.lam2 * t σ := by rw [← hu]; dsimp only [aT]; rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [← q.map_mul, ha_mul, q.map_sub, q.map_mul, hq_t (W.τ * σ), hq_t σ, hq_lam2, show q (ε (W.τ * σ) : E.Tsub) = q (ε W.τ : E.Tsub) * q (ε σ : E.Tsub) by rw [map_mul, Units.val_mul, q.map_mul],
      show q (ψ (W.τ * σ) : E.Tsub) = -q (ψ σ : E.Tsub) by rw [map_mul, Units.val_mul, q.map_mul, hψτ, q.map_neg, q.map_one, neg_one_mul], q.map_sub, hq_lam1, hq_lam2, q.map_neg, q.map_one, neg_one_mul, sub_neg_eq_add, sub_neg_eq_add, add_mul, one_mul]; abel
  have haT_I : aT - (ε σ : E.Tsub) ∈ I_sub E := Ideal.Quotient.eq.1 ((IsUnit.map q ⟨u, hu⟩).mul_left_cancel hq_a)
  refine ⟨aT, dT, haT_eq, hdT_eq, haT_I, ?_⟩
  change dT - (ψ σ : E.Tsub) ∈ I_sub E
  rw [show dT - (ψ σ : E.Tsub) = (t σ - ((ε σ : E.Tsub) + (ψ σ : E.Tsub))) - (aT - (ε σ : E.Tsub)) by dsimp only [dT]; abel]; exact Ideal.sub_mem _ (ht_congr σ) haT_I

end Wrench

end Lib.BrumerStark.Ribet
