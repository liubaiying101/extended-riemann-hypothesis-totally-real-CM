module

public import Lib.BrumerStark.Ribet.TotalFracDefs
import Lib.BrumerStark.Ribet.GlueEigensystems
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.BrumerStark.Ribet.RingBridge
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Eisenstein Ideal `I = ker(φ|_𝕋_𝔐)` and Trace Congruence (DK §9.2–§9.3, eq. (117))

Defines the Eisenstein ideals `I_tilde = ker(E.φ)` in `𝕋̃_𝔐` and `I_sub = I_tilde ∩ 𝕋_𝔐` in
`𝕋_𝔐` (DK §9.3, `dk.txt L3753–3754`), and establishes:

* `epsPow_sub_one_mem_span_pow`: `ε_cyc^{k-1}(σ) ≡ 1 (mod ℓ^m)` from `E.k_cong`;
* `exists_pow_ell_mem_I_sub`: some power `ℓ^M` lies in `I_sub` (since `E.x * Θ^#` is a
  non-zerodivisor in `R_Ψ`);
* `exists_sub_mem_I_sub`: every `t ∈ 𝕋_𝔐` is congruent modulo `I_sub` to an element of `R_Ψ`
  (from `E.φ_Tsub`);
* `trace_congr_I`: `Tr ρ(σ) ≡ ε_cyc^{k-1}(σ) + ψ(σ) (mod I_sub)` for all `σ ∈ Gal(New.Ω/F)`
  (DK eq. (117), `dk.txt L3756–3760`);
* `trace_det_tau_mod_maxIdeal`: for any `τ` restricting to `cmConjAut F H`, `Tr ρ(τ) ≡ 0` and
  `det ρ(τ) ≡ -1` modulo `𝔪_{𝕋_𝔐}` (DK `dk.txt L3715–3724`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.Ribet

section EisensteinIdeal

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  (E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m)

/-- The Eisenstein ideal `Ĩ = ker(φ : 𝕋̃_𝔐 → W)` (DK §9.3, `dk.txt L3753`). -/
def I_tilde : Ideal E.Ttilde :=
  RingHom.ker E.φ.toRingHom

/-- The restricted Eisenstein ideal `I = Ĩ ∩ 𝕋_𝔐 = ker(φ|_{𝕋_𝔐})` (DK §9.3, `dk.txt L3753–3754`). -/
def I_sub : Ideal E.Tsub :=
  (I_tilde E).comap E.Tsub.val.toRingHom

/-- Canonical ring homomorphism `ℤ_[ℓ] →+* 𝕋_𝔐` factoring through `O → R_Ψ → 𝕋_𝔐`. -/
def padicIntToTsub : ℤ_[ℓ] →+* E.Tsub :=
  ((algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub).comp
    (algebraMap O (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ))).comp
    (algebraMap ℤ_[ℓ] O)

@[simp]
lemma ofTsubHom_padicIntToTsub [Algebra F New.Ω] (G : OrdinaryHilbertGaloisRepDatum E)
    (a : ℤ_[ℓ]) :
    TotalFrac.ofTsubHom G (padicIntToTsub E a) =
      TotalFrac.ofPadicIntHom G a := by
  ext f
  change algebraMap G.O' (FractionRing G.O')
      (G.eig f (algebraMap _ E.Ttilde (algebraMap O _ (algebraMap ℤ_[ℓ] O a)))) =
    algebraMap G.O' (FractionRing G.O')
      (G.eig f (algebraMap O E.Ttilde (algebraMap ℤ_[ℓ] O a)))
  rw [← IsScalarTower.algebraMap_apply O _ E.Ttilde]

/-- Every element of `𝕋_𝔐` is congruent modulo `I_sub` to an element of `R_Ψ`
(from `E.φ_Tsub`, DK `dk.txt L3952–3954`). -/
theorem exists_sub_mem_I_sub (t : E.Tsub) :
    ∃ r : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ,
      t - algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub r ∈ I_sub E := by
  obtain ⟨r, hr⟩ := E.φ_Tsub t.1 t.2
  refine ⟨r, ?_⟩
  change E.φ ((t : E.Ttilde) - algebraMap _ E.Ttilde r) = 0
  rw [map_sub, AlgHom.commutes, hr, sub_self]

/-- When `Θ^#` is not a unit in `R_Ψ`, `I_sub` is a proper ideal, hence contained in
`IsLocalRing.maximalIdeal E.Tsub`. -/
theorem I_sub_le_maximalIdeal (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ)) :
    I_sub E ≤ IsLocalRing.maximalIdeal E.Tsub := by
  refine IsLocalRing.le_maximalIdeal fun htop ↦ hΘ_not_unit ?_
  have h1 : (1 : E.Tsub) ∈ I_sub E := htop ▸ Submodule.mem_top
  have h0 : (1 : E.W) = 0 := by
    simpa [I_sub, I_tilde] using h1
  have h1mem : (1 : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ∈
      Ideal.span {E.x * trivialZeroFreeTheta θ} := by
    rw [← E.ker_algebraMap, RingHom.mem_ker, map_one, h0]
  rw [Ideal.mem_span_singleton] at h1mem
  obtain ⟨u, hu⟩ := h1mem
  exact isUnit_iff_exists_inv.mpr ⟨E.x * u, by linear_combination -hu⟩

private lemma cyclotomicChar_pow_sub_one_mem_span {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    (r c : ℕ) (hc : (ℓ ^ r).totient ∣ c) (σ : Gal(New.Ω/F)) :
    (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ σ : ℤ_[ℓ]) ^ c - 1 ∈
      Ideal.span {(ℓ : ℤ_[ℓ]) ^ r} := by
  rcases r with _ | r
  · simp
  · have : NeZero (ℓ ^ (r + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    let v : (ZMod (ℓ ^ (r + 1)))ˣ :=
      Units.map (PadicInt.toZModPow (r + 1)).toMonoidHom
        (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ σ)
    have hv_pow : v ^ (ℓ ^ (r + 1)).totient = 1 := by
      rw [← ZMod.card_units_eq_totient]; exact pow_card_eq_one
    obtain ⟨q, hq⟩ := hc
    have hv_c : v ^ c = 1 := by rw [hq, pow_mul, hv_pow, one_pow]
    rw [← PadicInt.ker_toZModPow (r + 1), RingHom.mem_ker, map_sub, map_pow, map_one]
    have hval : (PadicInt.toZModPow (r + 1)
        (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ σ : ℤ_[ℓ])) ^ c =
        ((v ^ c : (ZMod (ℓ ^ (r + 1)))ˣ) : ZMod (ℓ ^ (r + 1))) := by simp [v]
    rw [hval, hv_c, Units.val_one, sub_self]

/-- Since `(ℓ - 1) * ℓ^m ∣ E.k - 1`, `ε_cyc^{k-1}(σ) ≡ 1 (mod ℓ^m)` in `ℤ_[ℓ]` for every
`σ ∈ Gal(New.Ω/F)` (DK §9.3, `dk.txt L3805–3807`). -/
theorem epsPow_sub_one_mem_span_pow [Algebra F New.Ω] (σ : Gal(New.Ω/F)) :
    (epsPow E σ : ℤ_[ℓ]) - 1 ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ m} := by
  change (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ σ : ℤ_[ℓ]) ^ (E.k - 1) - 1 ∈
    Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}
  rcases m with _ | n
  · simp
  · refine cyclotomicChar_pow_sub_one_mem_span (n + 1) (E.k - 1) ?_ σ
    rw [Nat.totient_prime_pow Fact.out (Nat.succ_pos n)]
    exact dvd_trans ⟨ℓ, by simp only [Nat.succ_sub_one]; rw [pow_succ]; ring⟩ E.k_cong

/-- Some power `ℓ^M` lies in `I_sub` (since `E.x` and `Θ^#` are non-zerodivisors in `R_Ψ`, so
`E.x * Θ^#` divides `ℓ^M` in `R_Ψ`, hence `ℓ^M ∈ ker(R_Ψ → W)`). -/
theorem exists_pow_ell_mem_I_sub [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k) :
    ∃ M : ℕ, (ℓ : E.Tsub) ^ M ∈ I_sub E := by
  have hnz : E.x * trivialZeroFreeTheta θ ∈
      nonZeroDivisors (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
    Submonoid.mul_mem _ E.x_mem_nonZeroDivisors
      (theta_mem_nonZeroDivisors_RΨ hG'_coprime hG'_index χ θ)
  obtain ⟨M, hM⟩ := exists_pow_ell_mem_span_of_mem_nonZeroDivisors hG'_coprime hG'_index χ θ hnz
  rw [← E.ker_algebraMap, RingHom.mem_ker] at hM
  exact ⟨M, by simpa [I_sub, I_tilde] using hM⟩

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
private lemma restrictNormalHom_eq_galFrob_of_isFrob
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {v : HeightOneSpectrum (𝓞 F)} (hram : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    {A : ValuationSubring New.Ω} (hA : New.IsPlaceOver A v)
    {τ : Gal(New.Ω/F)} (hτ : New.IsFrob A (Ideal.absNorm v.asIdeal) τ) :
    AlgEquiv.restrictNormalHom H τ = galFrob F H v := by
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
  rw [show τ • algebraMap H New.Ω (x : H) - (algebraMap H New.Ω (x : H)) ^ Ideal.absNorm v.asIdeal =
    algebraMap H New.Ω (((AlgEquiv.restrictNormalHom H τ • x - x ^ Ideal.absNorm v.asIdeal : 𝓞 H) : H)) by
    rw [hsmul]; simp [map_sub, map_pow]] at hlt
  exact (hu _).mp hlt

/-- **DK eq. (117)** (`dk.txt L3756–3760`): for every `σ ∈ Gal(New.Ω/F)`, `Tr(ρProd σ)` lies in
`𝕋_𝔐` and satisfies `Tr(ρProd σ) ≡ ε_cyc^{k-1}(σ) + ψ(σ) (mod I_sub)`. -/
theorem trace_congr_I [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (G : OrdinaryHilbertGaloisRepDatum E) (σ : Gal(New.Ω/F)) :
    ∃ t : E.Tsub,
      TotalFrac.ofTsubHom G t =
        (ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).trace ∧
      t - (padicIntToTsub E (epsPow E σ).val +
        algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub
          (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val) ∈ I_sub E := by
  obtain ⟨t, ht⟩ := trace_ρProd_mem_Tsub G σ
  refine ⟨t, ht, ?_⟩
  obtain ⟨M, hM⟩ := exists_pow_ell_mem_I_sub E hG'_coprime hG'_index
  obtain ⟨N, hN⟩ := Tsub_dvd_pow_of_eig_dvd G
  have hℓ_ne0 : (ℓ : G.O') ≠ 0 := by
    have hℓO : (ℓ : O) ≠ 0 := by
      simpa only [map_natCast, map_zero] using
        (algebraMap_padicInt_injective_of_dvr (ℓ := ℓ) (O := O)).ne
          (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
    simpa only [map_natCast, map_zero] using G.algebraMap_injective.ne hℓO
  have hex_pow (f : G.Mbar) :
      ∃ n : ℕ, IsLocalRing.maximalIdeal G.O' ^ n ≤ Ideal.span {(ℓ : G.O') ^ (N + M)} := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := G.O')
    obtain ⟨n, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (pow_ne_zero (N + M) hℓ_ne0) hϖ
    refine ⟨n, ?_⟩
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨(u⁻¹ : G.O'ˣ), by rw [hu, mul_comm (u : G.O') _, mul_assoc, Units.mul_inv, mul_one]⟩
  choose nf hnf using hex_pow
  let W₁ : Set Gal(New.Ω/F) := ⋂ f : G.Mbar, (fun g : Gal(New.Ω/F) ↦ σ⁻¹ * g) ⁻¹'
    {g | ∀ i j : Fin 2, (G.ρ f g : Matrix (Fin 2) (Fin 2) G.O') i j -
      (1 : Matrix (Fin 2) (Fin 2) G.O') i j ∈ IsLocalRing.maximalIdeal G.O' ^ nf f}
  have : NeZero (ℓ ^ M) := ⟨pow_ne_zero M (Fact.out : ℓ.Prime).ne_zero⟩
  let W₂ : Set Gal(New.Ω/F) := (fun g : Gal(New.Ω/F) ↦ σ⁻¹ * g) ⁻¹'
    ((New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (ℓ ^ M)).ker : Set Gal(New.Ω/F))
  let b := Module.finBasis F H
  let W₃ : Set Gal(New.Ω/F) := ⋂ i, (fun g : Gal(New.Ω/F) ↦ σ⁻¹ * g) ⁻¹'
    (MulAction.stabilizer Gal(New.Ω/F) (algebraMap H New.Ω (b i)) : Set Gal(New.Ω/F))
  have hW_open : IsOpen (W₁ ∩ (W₂ ∩ W₃)) :=
    (isOpen_iInter_of_finite fun f ↦ (G.continuous f (nf f)).preimage
      (continuous_const.mul continuous_id)).inter <|
    ((Fact.out : IsOpen ((New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (ℓ ^ M)).ker :
        Set Gal(New.Ω/F))).preimage (continuous_const.mul continuous_id)).inter <|
    isOpen_iInter_of_finite fun i ↦
      ((inferInstance : New.IsProGalois Gal(New.Ω/F) F New.Ω).isOpen_stabilizer _).preimage
        (continuous_const.mul continuous_id)
  have hW_ne : (W₁ ∩ (W₂ ∩ W₃)).Nonempty :=
    ⟨σ, Set.mem_iInter.mpr fun _ _ _ ↦ by simp, by simp [W₂], Set.mem_iInter.mpr fun _ ↦ by simp⟩
  let S : Set (New.FinPlace F) :=
    (D.T : Set (New.FinPlace F)) ∪ {v : New.FinPlace F | (ℓ : 𝓞 F) ∈ v.asIdeal}
  have hS_fin : S.Finite := D.T.finite_toSet.union <|
    (Ideal.finite_factors (Ideal.span_singleton_eq_bot.ne.mpr
      (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))).subset fun v hv ↦
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  obtain ⟨v, hvS, -, A, hA, τ, hτW, hτ_frob, -⟩ := New.chebotarev hW_open hW_ne hS_fin
  have hvT : v ∉ D.T := fun h ↦ hvS (Or.inl h)
  have hvℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := fun h ↦ hvS (Or.inr h)
  let Tv : E.Tsub := ⟨E.T v, E.T_mem v hvT hvℓ⟩
  have hdvd_eig : ∀ f : G.Mbar, (ℓ : G.O') ^ (N + M) ∣ G.eig f ((t - Tv : E.Tsub) : E.Ttilde) := by
    intro f
    have hft : G.eig f (t : E.Ttilde) = (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O').trace := by
      have hf := congrArg (fun z : TotalFrac G ↦ z.val f) ht
      simp only [TotalFrac.ofTsubHom, RingHom.comp_apply, TotalFrac.ofTtildeHom, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_fin_two, TotalFrac.val_add] at hf
      change _ = algebraMap G.O' (FractionRing G.O') ((G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') 0 0) +
        algebraMap G.O' (FractionRing G.O') ((G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') 1 1) at hf
      rw [← map_add, ← Matrix.trace_fin_two] at hf
      exact IsFractionRing.injective G.O' (FractionRing G.O') hf
    have hdiff_mat : ∀ i j : Fin 2, (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O') i j -
        (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i j ∈ IsLocalRing.maximalIdeal G.O' ^ nf f := by
      have hmem := Set.mem_iInter.mp hτW.1 f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hmem
      have hmul : (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O') = (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') *
          (G.ρ f (σ⁻¹ * τ) : Matrix (Fin 2) (Fin 2) G.O') := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
      intro i j; rw [hmul, Matrix.mul_apply, Fin.sum_univ_two]
      have hadd := Ideal.add_mem _
        (Ideal.mul_mem_left _ ((G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i 0) (hmem 0 j))
        (Ideal.mul_mem_left _ ((G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i 1) (hmem 1 j))
      fin_cases j
      · convert hadd using 1; simp [Matrix.one_apply]; ring
      · convert hadd using 1; simp [Matrix.one_apply]; ring
    have htr_mem : (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O').trace -
        (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O').trace ∈ IsLocalRing.maximalIdeal G.O' ^ nf f := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
      convert neg_mem (Ideal.add_mem _ (hdiff_mat 0 0) (hdiff_mat 1 1)) using 1; ring
    rw [Subalgebra.coe_sub, map_sub, hft, ← G.frob_trace f v hvT hvℓ A hA τ hτ_frob]
    exact Ideal.mem_span_singleton.mp (hnf f htr_mem)
  have ht_sub_Tv : t - Tv ∈ I_sub E := by
    obtain ⟨q, hq⟩ := hN M (t - Tv) hdvd_eig; rw [hq]; exact Ideal.mul_mem_right q (I_sub E) hM
  have heps_sub : padicIntToTsub E (epsPow E τ).val - padicIntToTsub E (epsPow E σ).val ∈ I_sub E := by
    have hker : σ⁻¹ * τ ∈ (New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (ℓ ^ M)).ker := hτW.2.1
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hker
    have hmod : PadicInt.toZModPow M (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ τ : ℤ_[ℓ]) =
        PadicInt.toZModPow M (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ σ : ℤ_[ℓ]) := by
      simpa [New.cyclotomicCharMod_prime_pow_eq] using
        (congrArg (fun u : (ZMod (ℓ ^ M))ˣ ↦ (u : ZMod (ℓ ^ M))) hker).symm
    have heps_congr : (epsPow E τ : ℤ_[ℓ]) - (epsPow E σ : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ M} := by
      rw [← PadicInt.ker_toZModPow M, RingHom.mem_ker, map_sub]
      change PadicInt.toZModPow M ((New.cyclotomicChar New.Ω ℓ τ : ℤ_[ℓ]) ^ (E.k - 1)) -
        PadicInt.toZModPow M ((New.cyclotomicChar New.Ω ℓ σ : ℤ_[ℓ]) ^ (E.k - 1)) = 0
      rw [map_pow, map_pow, hmod, sub_self]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp heps_congr
    rw [← map_sub, hc, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ (I_sub E) hM
  have heps_norm : (epsPow E τ : ℤ_[ℓ]) = (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (E.k - 1) := by
    have hcyc := hτ_frob.cyclotomicChar_eq ℓ (hA.valuation_natCast_eq_one_iff.mpr hvℓ)
    change (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ τ : ℤ_[ℓ]) ^ (E.k - 1) = _
    rw [hcyc]
  have hres_eq : AlgEquiv.restrictNormalHom H τ = AlgEquiv.restrictNormalHom H σ := by
    have hker : AlgEquiv.restrictNormalHom H (σ⁻¹ * τ) = 1 := by
      ext x; apply (algebraMap H New.Ω).injective
      change (algebraMap H New.Ω) ((AlgEquiv.restrictNormal (σ⁻¹ * τ) H) x) = algebraMap H New.Ω x
      rw [AlgEquiv.restrictNormal_commutes, ← b.linearCombination_repr x,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (σ⁻¹ * τ) (algebraMap H New.Ω (b i)) = algebraMap H New.Ω (b i) :=
        Set.mem_iInter.mp hτW.2.2 i
      rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply F H New.Ω,
        AlgEquiv.commutes, hi]
    rw [map_mul, map_inv, inv_mul_eq_one] at hker; exact hker.symm
  have hpsi_eq : psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ =
      psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ := by ext1; simp [psiGal, hres_eq]
  have hfrob_eq : galFrob F H v = AlgEquiv.restrictNormalHom H τ :=
    (restrictNormalHom_eq_galFrob_of_isFrob (D.hram v hvℓ) hA hτ_frob).symm
  have hTv_congr : Tv - (padicIntToTsub E (epsPow E τ).val +
      algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub
        (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val) ∈ I_sub E := by
    change E.φ ((Tv : E.Ttilde) - (((padicIntToTsub E (epsPow E τ).val : E.Tsub) : E.Ttilde) +
      algebraMap _ E.Ttilde (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val)) = 0
    rw [map_sub, map_add]
    have hT_eq : E.φ (Tv : E.Ttilde) = E.φ (E.T v) := rfl
    rw [hT_eq, E.φ_T v hvT hvℓ]
    have heps_map : E.φ ((padicIntToTsub E (epsPow E τ).val : E.Tsub) : E.Ttilde) =
        algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.W
          ((Ideal.absNorm v.asIdeal : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ (E.k - 1)) := by
      rw [heps_norm]
      change E.φ (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Ttilde
        (algebraMap O _ (algebraMap ℤ_[ℓ] O ((Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (E.k - 1))))) = _
      rw [AlgHom.commutes]; simp [map_pow, map_natCast]
    have hpsi_map : E.φ (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Ttilde
        (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val) =
        algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.W
          (diamondChar F H (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) v) := by
      rw [AlgHom.commutes]; congr 1
      change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _
          (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H τ) (1 : ℤ)) =
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _ (MonoidAlgebra.single (galFrob F H v) (1 : ℤ))
      rw [hfrob_eq]
    rw [heps_map, hpsi_map, ← RingHom.map_add, sub_self]
  have hcomb := Ideal.add_mem (I_sub E) (Ideal.add_mem (I_sub E) ht_sub_Tv hTv_congr) heps_sub
  rw [hpsi_eq]; convert hcomb using 1; ring

/-- **DK §9.2 (`dk.txt L3715–3724`)**: for any `τ ∈ Gal(New.Ω/F)` restricting to `cmConjAut F H`,
the trace and determinant of `ρProd τ` lie in `𝕋_𝔐` with residues `0` and `-1` modulo
`IsLocalRing.maximalIdeal E.Tsub` (so `charpoly (ρProd τ) ≡ (X - 1)(X + 1) mod 𝔪_{𝕋_𝔐}`). -/
theorem trace_det_tau_mod_maxIdeal [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (G : OrdinaryHilbertGaloisRepDatum E) {τ : Gal(New.Ω/F)}
    (hτ : AlgEquiv.restrictNormalHom H τ = cmConjAut F H) :
    ∃ t d : E.Tsub,
      TotalFrac.ofTsubHom G t =
        (ρProd G τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).trace ∧
      TotalFrac.ofTsubHom G d =
        (ρProd G τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det ∧
      IsLocalRing.residue E.Tsub t = 0 ∧
      IsLocalRing.residue E.Tsub d = -1 := by
  obtain ⟨t, ht_eq, ht_congr⟩ := trace_congr_I E hG'_coprime hG'_index G τ
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  let d : E.Tsub := algebraMap RΨ E.Tsub (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val *
    padicIntToTsub E (epsPow E τ).val
  have hd_eq : TotalFrac.ofTsubHom G d = (ρProd G τ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det := by
    rw [det_ρProd_eq, map_mul, ofTsubHom_padicIntToTsub]; rfl
  obtain ⟨M, hM⟩ := exists_pow_ell_mem_I_sub E hG'_coprime hG'_index
  have hImax : I_sub E ≤ IsLocalRing.maximalIdeal E.Tsub := I_sub_le_maximalIdeal E hΘ_not_unit
  have hℓ_res : IsLocalRing.residue E.Tsub (ℓ : E.Tsub) = 0 := by
    have hM_res : IsLocalRing.residue E.Tsub ((ℓ : E.Tsub) ^ M) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (hImax hM)
    rw [RingHom.map_pow] at hM_res; exact eq_zero_of_pow_eq_zero hM_res
  have heps_res : IsLocalRing.residue E.Tsub (padicIntToTsub E (epsPow E τ).val) = 1 := by
    have heps_ell : (epsPow E τ : ℤ_[ℓ]) - 1 ∈ Ideal.span {(ℓ : ℤ_[ℓ])} := by
      simpa [epsPow] using cyclotomicChar_pow_sub_one_mem_span (ℓ := ℓ) (F := F) 1 (E.k - 1)
        (by rw [pow_one, Nat.totient_prime Fact.out]; exact dvd_trans (dvd_mul_right _ _) E.k_cong) τ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp heps_ell
    have h0 : IsLocalRing.residue E.Tsub (padicIntToTsub E ((epsPow E τ : ℤ_[ℓ]) - 1)) = 0 := by
      rw [hc, RingHom.map_mul, map_natCast, RingHom.map_mul, hℓ_res, zero_mul]
    rw [RingHom.map_sub, RingHom.map_one, RingHom.map_sub, RingHom.map_one, sub_eq_zero] at h0
    exact h0
  have hpsi_eq : (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val = -1 := by
    let c' : G' := ⟨cmConjAut F H, cmConjAut_mem_G' D.hℓ_odd hG'_index⟩
    have hχc : (χ c' : O) = -1 := by rw [hχ_odd c' rfl]; simp
    have hchi : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ)
        (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1 := by
      rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (MonoidAlgebra O (H ≃ₐ[F] H)) (chiComponent O (H ≃ₐ[F] H) G' χ)]
      simp only [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, map_one,
        Ideal.Quotient.algebraMap_eq]
      rw [← sub_eq_zero, sub_neg_eq_add, ← map_one (Ideal.Quotient.mk _), ← map_add,
        Ideal.Quotient.eq_zero_iff_mem, show MonoidAlgebra.single (cmConjAut F H) (1 : O) +
          (1 : MonoidAlgebra O (H ≃ₐ[F] H)) = MonoidAlgebra.single (c' : H ≃ₐ[F] H) (1 : O) -
          MonoidAlgebra.single (1 : H ≃ₐ[F] H) (χ c' : O) by
          rw [hχc, MonoidAlgebra.single_neg, sub_neg_eq_add, MonoidAlgebra.one_def]]
      exact Ideal.subset_span ⟨c', rfl⟩
    change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) RΨ
      (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H τ) (1 : ℤ)) = -1
    rw [hτ, IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (chiComponent O (H ≃ₐ[F] H) G' χ) RΨ, hchi, map_neg, map_one]
  have hpsi_res : IsLocalRing.residue E.Tsub
      (algebraMap RΨ E.Tsub (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val) = -1 := by
    rw [hpsi_eq, RingHom.map_neg, RingHom.map_one, RingHom.map_neg, RingHom.map_one]
  have ht_res : IsLocalRing.residue E.Tsub t = 0 := by
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr (hImax ht_congr)
    rw [RingHom.map_sub, RingHom.map_add, heps_res, hpsi_res, add_neg_cancel, sub_zero] at h0
    exact h0
  exact ⟨t, d, ht_eq, hd_eq, ht_res, by simp only [d, RingHom.map_mul, hpsi_res, heps_res, mul_one]⟩

end EisensteinIdeal

end Lib.BrumerStark.Ribet
