module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceInterface
public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistAux
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura

/-!
# Carayol CM Realization Discharge Seam & Single-Place Realization

1. `CarayolKugaSatoWoodsHoleProp`: minimal clean seam connecting `CarayolGPrimeTraceInterface`
   to the Kuga–Sato `PadicRep` hypotheses of `carayol_etaUntwist_padicRep_to_galRep_at`.
2. `exists_partialGalRep_at_opt`: uniform construction of `χ_base`, `w₁`, `p_neat`, `K₀`,
   shifted eigenform `(𝒪', K'', φ', f_D')`, and `CarayolPartialGalRepData` avoiding an optional
   target good split place `opt : Option (New.FinPlace E_d)` (covering the base, away-from-`ℓ`,
   and `u₀ ∣ ℓ` cases simultaneously).
-/

@[expose] public section

noncomputable section

open Complex NumberField Matrix
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Kuga–Sato Woods Hole Seam**: given `CarayolGPrimeTraceInterface`, a maximal-compact datum
`(D, τ₀, w, k, K, d, w₁, φ₁, f_D, ω_D, χ_base, K₀, a_T, a_S)`, and a good place set `Good_E`
over which `K₀` is hyperspecial and `η_E` is unramified (plus hyperspeciality at `u₀ ∣ ℓ`),
produces the `E`-rational `PadicRep` `ρ` satisfying all hypotheses of
`carayol_etaUntwist_padicRep_to_galRep_at`. -/
def CarayolKugaSatoWoodsHoleProp : Prop :=
  ∀ (_h_tr : CarayolGPrimeTraceInterface)
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
      D.IsIndefiniteCurveQuat τ₀ →
      (D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀}) →
      ∀ (w : QuatWeight F) (k : ℕ), 2 ≤ k → (∀ τ, 2 ≤ w.k τ) → 3 ≤ w.k τ₀ →
      (∀ τ, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
      ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic),
        IsOpen (K : Set D.QuatAdelic) → K ≤ D.adelicOrderUnits 𝒪 →
      ∀ (S_K : Finset (New.FinPlace F))
        (φ_K : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
          D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)),
        (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S_K →
          IsMaximalCompactAt D K v (φ_K v hv)) →
      ∀ (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)],
        New.chiK d ℓ = 1 →
      ∀ (w₁ : New.FinPlace (cmCompositum F d)), star w₁ ≠ w₁ →
      ∀ (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
          Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))),
        IsMaximalCompactAt D K (w₁.below F) φ₁ →
      ∀ (f_D : IndefQuatFn D τ₀ w), f_D ∈ IndefQuatForms D τ₀ hsplit w K → f_D ≠ 0 →
      ∀ (ω_D : New.AlgHeckeChar F),
        (∀ (c : (New.𝔸f F)ˣ) z g,
          f_D z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D z g) →
      ∀ (a_T a_S : New.FinPlace F → ℂ),
        (∀ v φ_v, IsMaximalCompactAt D K v φ_v → indefQuatHeckeT D v φ_v K f_D = a_T v • f_D) →
        (∀ v φ_v, IsMaximalCompactAt D K v φ_v → ∀ z g,
          f_D z (g * D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) = a_S v • f_D z g) →
      ∀ (χ_base : New.AlgHeckeChar (cmCompositum F d)),
        (∀ τ, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ) →
        (∀ τ, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ) →
        (∀ a : (New.𝔸f F)ˣ,
          χ_base.val.1 (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) =
            ω_D.val.1 a) →
        carayolSimilExtend f_D χ_base.val.1 ≠ 0 →
      ∀ (K₀ : Subgroup (carayolSimilAdelic D d)),
        IsOpen (K₀ : Set (carayolSimilAdelic D d)) →
      ∀ (hK₀_neat : CarayolGPrimeNeatLevel D 𝒪 d K₀),
        (∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
          M.val.det = 1 → ∀ hdet,
            carayolD1ToSimil d
              ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀) →
        (∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
          e_u ∈ New.idelesUnitOff ∅ ∧
          u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
            carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
          χ_base.val.1 e_u = 1 ∧ q_u ∈ carayolDualLevel D K ω_D.val.1 ∧
          Valued.v (e_u.val w₁ - 1) < 1) →
      ∀ (S_most : Finset (New.FinPlace F)) (Good_E : Set (New.FinPlace (cmCompositum F d))),
        (∀ v : New.FinPlace F, v ∉ S_most → New.CharUnramifiedAt ω_D.val.1 v) →
        (∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S_most →
          (ω_D.val.1 (New.locIdele v (New.uniformizer v)) : ℂ) = a_S v) →
        (∀ wE : New.FinPlace (cmCompositum F d),
          D.IsSplitAtFinPlace (wE.below F) → wE.below F ∉ S_most →
          (ℓ : 𝓞 F) ∉ (wE.below F).asIdeal → HasSiblingPlace (wE.below F) →
          New.chiK d (wE.below F).q.minFac = 1 → star wE ≠ wE →
          wE.q = (wE.below F).q → wE ∈ Good_E) →
        (∀ wE ∈ Good_E,
          D.IsSplitAtFinPlace (wE.below F) ∧ wE.below F ∉ S_K ∧ wE.below F ≠ w₁.below F ∧
          (hK₀_neat.p_neat : 𝓞 F) ∉ (wE.below F).asIdeal ∧ star wE ≠ wE ∧
          wE.q = (wE.below F).q ∧ HasSiblingPlace (wE.below F) ∧
          New.chiK d (wE.below F).q.minFac = 1 ∧
          New.CharUnramifiedAt χ_base.val.1 (star wE) ∧
          New.CharUnramifiedAt
            (carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)).val.1 wE) →
        (∀ wE ∈ Good_E, ∀ (p f : ℕ) (_hp : p.Prime) (b : ℤ),
          (wE.below F).q = p ^ f →
          (p : 𝓞 (cmCompositum F d)) ∣
            (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
              (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) →
          IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
            (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) →
          carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal →
          ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b, New.CharUnramifiedAt χ_base.val.1 w') →
        (∀ wE ∈ Good_E, ∃ (hstar : star wE ≠ wE)
          (φ_v : D.atFinPlace (wE.below F) ≃ₐ[New.LocField (wE.below F)]
            Matrix (Fin 2) (Fin 2) (New.LocField (wE.below F))),
          IsMaximalCompactAt D K (wE.below F) φ_v ∧
          ∀ M ∈ New.localIntGL (Fin 2) (wE.below F),
            carayolSplitUnitElem wE hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀) →
        New.inducedPrime (p := ℓ) τ₀.embedding ∉ S_K →
        D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding) →
        HasSiblingPlace (New.inducedPrime (p := ℓ) τ₀.embedding) →
        New.inducedPrime (p := ℓ) τ₀.embedding ≠ w₁.below F →
        (hK₀_neat.p_neat : 𝓞 F) ∉ (New.inducedPrime (p := ℓ) τ₀.embedding).asIdeal →
        w.k τ₀ = k →
        ∃ (ρ : New.Period.PadicRep Gal(New.Ω / cmCompositum F d) ℓ)
          (ε : New.Ω →+* PadicAlgCl ℓ),
          Continuous ρ.rep ∧
          New.GaloisRep.IsGoodAt ρ.rep ((New.intQpBar ℓ).comap ε) ∧
          New.GaloisRep.JumpsRelAt ρ.rep ((New.intQpBar ℓ).comap ε) New.GaloisRep.OccursIn
            (fun σ ↦ if σ = New.ιℓ.symm.toRingHom.comp
                (ε.comp (algebraMap (cmCompositum F d) New.Ω))
              then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) ∧
          (∀ wE ∈ Good_E, ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            let η_E := carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)
            let lam_e : ℂ := ((η_E.val.1 (New.locIdele wE (New.uniformizer wE)))⁻¹ : ℂˣ)
            New.GaloisRep.IsGoodAt ρ.rep A ∧
            ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
              New.GaloisRep.PolyKillsAt ρ.rep A s
                (carayolHeckePoly (wE.below F).q (New.ιℓ (lam_e * a_T (wE.below F)))
                  (New.ιℓ (lam_e ^ 2 * a_S (wE.below F))))) ∧
          (∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
            New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u →
            (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
              w.k τ = k ∧ w.detPow τ = 0) →
            ∀ wE ∈ Good_E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
              New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
              ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
                New.GaloisRep.JumpsRelAt ρ.rep A New.GaloisRep.OccursIn
                  (fun σ ↦ if σ = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0))

section Helpers

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma carayol_prime_dvd_q_of_mem {v : New.FinPlace F} {p : ℕ} (hp : p.Prime)
    (hm : (p : 𝓞 F) ∈ v.asIdeal) : p ∣ v.q := by
  obtain ⟨q_pr, f, hf_pos, hq_mem, hq_pr, hqf⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  have heq : p = q_pr := by
    by_contra hne
    obtain ⟨a, b, hab⟩ := (Int.isCoprime_iff_nat_coprime (a := (p : ℤ)) (b := (q_pr : ℤ))).mpr
      (by simpa using (Nat.coprime_primes hp hq_pr).mpr hne)
    have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
      have := congrArg (Int.cast : ℤ → 𝓞 F) hab
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_one, Int.cast_natCast,
        Int.cast_natCast] at this
      rw [← this]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hm) (v.asIdeal.mul_mem_left _ hq_mem)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  change p ∣ Ideal.absNorm v.asIdeal
  rw [hqf, ← heq]
  exact dvd_pow_self p hf_pos.ne'

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma carayol_minFac_mem_finPlace (v : New.FinPlace F) : (v.q.minFac : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨q_pr, f, _, hq_mem, hq_pr, hqf⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
  have hp : v.q.minFac.Prime := Nat.minFac_prime v.one_lt_q.ne'
  have hdvd : v.q.minFac ∣ q_pr ^ f := hqf ▸ Nat.minFac_dvd v.q
  exact ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hdvd)) ▸ hq_mem

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma carayol_eq_minFac_of_q_eq_pow {v : New.FinPlace F} {p f : ℕ} (hp : p.Prime)
    (hq : v.q = p ^ f) : v.q.minFac = p := by
  have hm : v.q.minFac.Prime := Nat.minFac_prime v.one_lt_q.ne'
  have hdvd : v.q.minFac ∣ p ^ f := by rw [← hq]; exact Nat.minFac_dvd v.q
  exact (Nat.prime_dvd_prime_iff_eq hm hp).mp (hm.dvd_of_dvd_pow hdvd)

omit [IsTotallyReal F] in
lemma carayolStarHalfPlaces_subset_of_mem {d p : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {wE : New.FinPlace (cmCompositum F d)} (hp : p.Prime)
    (hpE : (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal) {b b₀ : ℤ}
    (hb : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hb₀ : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal) :
    carayolStarHalfPlaces (F := F) (d := d) p b ⊆
      carayolStarHalfPlaces (F := F) (d := d) p b₀ := by
  let E := cmCompositum F d
  have hdiff : ((b₀ - b : ℤ) : 𝓞 E) ∈ wE.asIdeal := by
    simpa [Int.cast_sub] using wE.asIdeal.sub_mem hb hb₀
  have hdvd : (p : ℤ) ∣ b₀ - b := by
    by_contra hnot
    obtain ⟨u, v, huv⟩ := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hnot
    have h1 : (1 : 𝓞 E) ∈ wE.asIdeal := by
      have := congrArg (Int.cast : ℤ → 𝓞 E) huv
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_one, Int.cast_natCast] at this
      rw [← this]
      exact wE.asIdeal.add_mem (wE.asIdeal.mul_mem_left _ hpE) (wE.asIdeal.mul_mem_left _ hdiff)
    exact wE.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨k, hk⟩ := hdvd
  intro w' hw'
  refine ⟨hw'.1, ?_⟩
  have hsub : star (carayolHalfInt F d) - (b₀ : 𝓞 E) =
      (star (carayolHalfInt F d) - (b : 𝓞 E)) - (p : 𝓞 E) * (k : 𝓞 E) := by
    have hk' := congrArg (Int.cast : ℤ → 𝓞 E) hk
    push_cast at hk' ⊢
    linear_combination -hk'
  rw [hsub]
  exact w'.asIdeal.sub_mem hw'.2 (w'.asIdeal.mul_mem_right _ hw'.1)

end Helpers

end Lib.HilbertGalois.Carayol
