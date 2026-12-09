module

public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.HilbertGalois.Carayol.CarayolSimilCMTypeSheet
public import Lib.PadicHodge.Characters
import Lib.HilbertGalois.Carayol.CarayolSimilAvatarCompat
import Lib.HilbertGalois.Carayol.CarayolSimilCharExtAux
import Lib.HilbertGalois.Carayol.ExistsCarayolPEL

/-!
# Auxiliary Helpers for Arbitrary-Rank `PadicRep` CM-Untwist

Provides split-place, ramification, `star w ≠ w`, and local avatar compatibility helpers for
`CarayolSimilPadicRepUntwist`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma isSplit_of_ram_ell' {ℓ : ℕ} {D : QuatAlg F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) : D.IsSplitAtFinPlace v := by
  by_contra hnot; have hmem : v ∈ D.ramFinPlaces := hnot
  rcases hram with h0 | ⟨v₀, hv₀, h1⟩
  · simp [h0] at hmem
  · rw [h1, Set.mem_singleton_iff] at hmem; exact hv (hmem ▸ hv₀)

lemma not_mem_sq_of_not_dvd_diff' {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} {p : ℕ} (hp : p.Prime) (hndvd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 E)) :
    (p : 𝓞 E) ∉ w.asIdeal ^ 2 := fun hsq ↦ hndvd <| by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  simpa using pow_sub_one_dvd_differentIdeal ℤ w.asIdeal 2 (by simp [hp.ne_zero])
    (by simp [Ideal.map_span, hsq] : w.asIdeal ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)))

lemma cmCompositum_star_ne_of_prime_q' {d : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {w : New.FinPlace (cmCompositum F d)}
    (hq : w.q.Prime) (h2d : ((2 * d : ℕ) : 𝓞 (cmCompositum F d)) ∉ w.asIdeal) :
    star w ≠ w := fun hst ↦ by
  classical
  let E := cmCompositum F d; let p := w.q; have : Fact p.Prime := ⟨hq⟩
  have hint : IsIntegral ℤ (sqrtNegDGen F d) :=
    ⟨X ^ 2 + C (d : ℤ), (monic_X_pow 2).add_of_left (by
      rw [degree_X_pow]; exact degree_C_le.trans_lt (by decide)), by
      simp [eval₂_add, eval₂_X_pow, sqrtNegDGen_sq]⟩
  let α : 𝓞 E := ⟨sqrtNegDGen F d, hint⟩
  let : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hcard : Nat.card (𝓞 E ⧸ w.asIdeal) = p := by
    change Nat.card (𝓞 E ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hdvd : ringChar (𝓞 E ⧸ w.asIdeal) ∣ p :=
    (ringChar.spec (𝓞 E ⧸ w.asIdeal) p).mp <| by
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.absNorm_mem w.asIdeal
  have hrc_prime : (ringChar (𝓞 E ⧸ w.asIdeal)).Prime :=
    (CharP.char_is_prime_or_zero (𝓞 E ⧸ w.asIdeal) (ringChar (𝓞 E ⧸ w.asIdeal))).resolve_right
      fun h0 ↦ absurd (by rw [h0] at hdvd; exact zero_dvd_iff.mp hdvd) hq.ne_zero
  have hchar_eq : ringChar (𝓞 E ⧸ w.asIdeal) = p :=
    (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hrc_prime.ne_one
  have hchar : CharP (𝓞 E ⧸ w.asIdeal) p := hchar_eq ▸ ringChar.charP _
  let φ : ZMod p →+* (𝓞 E ⧸ w.asIdeal) := ZMod.castHom dvd_rfl (𝓞 E ⧸ w.asIdeal)
  have hfin : Finite (𝓞 E ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (hcard ▸ hq.ne_zero)
  let : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
  have hcard' : Fintype.card (𝓞 E ⧸ w.asIdeal) = p := by rw [← Nat.card_eq_fintype_card, hcard]
  let e : ZMod p ≃ (𝓞 E ⧸ w.asIdeal) := Fintype.equivOfCardEq (by rw [ZMod.card, hcard'])
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨n, hn⟩ := (Finite.injective_iff_surjective.mp (e.symm.injective.comp φ.injective)) (e.symm y)
    exact ⟨n, e.symm.injective hn⟩
  obtain ⟨n, hn⟩ := hsurj (Ideal.Quotient.mk w.asIdeal α)
  have hsub : (n.val : 𝓞 E) - α ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, ← hn]
    rw [show φ n = ((n.val : ℕ) : 𝓞 E ⧸ w.asIdeal) by rw [← map_natCast φ n.val, ZMod.natCast_zmod_val],
      sub_self]
  have hstar_α : star α = -α := Subtype.ext (cmCompositum_star_sqrtNegDGen d)
  have hadd : (n.val : 𝓞 E) + α ∈ w.asIdeal := by
    have h1 : star ((n.val : 𝓞 E) - α) ∈ (star w).asIdeal :=
      New.mem_star_place.mpr (by simpa [star_star] using hsub)
    rw [hst, star_sub, hstar_α, show star (n.val : 𝓞 E) = (n.val : 𝓞 E) from map_natCast _ _,
      sub_neg_eq_add] at h1
    exact h1
  have h2α : (2 : 𝓞 E) * α ∈ w.asIdeal := by
    have := w.asIdeal.sub_mem hadd hsub
    rwa [show ((n.val : 𝓞 E) + α) - ((n.val : 𝓞 E) - α) = (2 : 𝓞 E) * α by ring] at this
  have h4d : ((2 * d : ℕ) : 𝓞 E) * (2 : 𝓞 E) ∈ w.asIdeal := by
    have hsq : ((2 : 𝓞 E) * α) * ((2 : 𝓞 E) * α) ∈ w.asIdeal := w.asIdeal.mul_mem_right _ h2α
    have heq : -(((2 : 𝓞 E) * α) * ((2 : 𝓞 E) * α)) = ((2 * d : ℕ) : 𝓞 E) * (2 : 𝓞 E) := by
      apply Subtype.ext; push_cast
      change -(2 * sqrtNegDGen F d * (2 * sqrtNegDGen F d)) = 2 * (d : E) * 2
      have := sqrtNegDGen_sq F d; linear_combination -4 * this
    rw [← heq]; exact w.asIdeal.neg_mem hsq
  rcases w.isPrime.mem_or_mem h4d with h | h2
  · exact h2d h
  · exact h2d (by rw [Nat.cast_mul]; exact w.asIdeal.mul_mem_right _ h2)

lemma carayol_avatar_loc_any {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hk : 2 ≤ k) (hchi : New.chiK d ℓ = 1)
    (χ : New.AlgHeckeChar (cmCompositum F d)) {wE : New.FinPlace (cmCompositum F d)}
    (hχ_cm : ∀ τ : InfinitePlace F, (ℓ : 𝓞 F) ∈ (New.inducedPrime (p := ℓ) τ.embedding).asIdeal →
      New.inducedPrime (p := ℓ) τ.embedding = wE.below F → χ.val.2.toAdd (cmEmbAt F d τ) = 2 - (k : ℤ))
    (hχ_conj : ∀ τ : InfinitePlace F, (ℓ : 𝓞 F) ∈ (New.inducedPrime (p := ℓ) τ.embedding).asIdeal →
      New.inducedPrime (p := ℓ) τ.embedding = wE.below F →
      χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = 0)
    (hunr : New.CharUnramifiedAt χ.val.1 (star wE))
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A wE) :
    let ω := cmStarAlgHeckeChar χ
    New.GaloisRep.IsGoodAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A ∧
      New.GaloisRep.HasJumpsAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A
        (fun τ ↦ {-ω.val.2.toAdd τ}) ∧
      ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
        New.GaloisRep.PolyKillsAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A s
          (X - C (New.ιℓ (χ.val.1 (New.locIdele (star wE) (New.uniformizer (star wE)))).val)) := by
  let ω := cmStarAlgHeckeChar χ
  have hω_unr : New.CharUnramifiedAt ω.val.1 wE := cmStarAlgHeckeChar_unramified χ hunr
  have hω_eval : ω.val.1 (New.locIdele wE (New.uniformizer wE)) =
      χ.val.1 (New.locIdele (star wE) (New.uniformizer (star wE))) :=
    cmStarAlgHeckeChar_apply_uniformizer χ hunr
  by_cases hℓE : (ℓ : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal
  · have hℓF : (ℓ : 𝓞 F) ∈ (wE.below F).asIdeal := by simpa [New.FinPlace.below] using hℓE
    rcases cmCompositum_inducedPrime_cmEmbAt_dichotomy (F := F) hchi hℓE with hsheet | hsheet
    · have htype : ∀ σ : cmCompositum F d →+* ℂ, New.inducedPrime (p := ℓ) σ = wE →
          ω.val.2.toAdd σ = -((0 : ℕ) : ℤ) := fun σ hσ ↦ by
        obtain ⟨τ, rfl⟩ := hsheet σ hσ
        have hτ := (inducedPrime_below_cmEmbAt (ℓ := ℓ) (Or.inl rfl)).symm.trans (congrArg (·.below F) hσ)
        change χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = 0
        exact hχ_conj τ (hτ ▸ hℓF) hτ
      simpa [ω, hω_eval] using carayol_avatar_negConstType_local_props ω 0 hω_unr htype hA
    · have htype : ∀ σ : cmCompositum F d →+* ℂ, New.inducedPrime (p := ℓ) σ = wE →
          ω.val.2.toAdd σ = -((k - 2 : ℕ) : ℤ) := fun σ hσ ↦ by
        obtain ⟨τ, rfl⟩ := hsheet σ hσ
        have hτ := (inducedPrime_below_cmEmbAt (ℓ := ℓ) (Or.inr rfl)).symm.trans (congrArg (·.below F) hσ)
        have hcc : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = cmEmbAt F d τ :=
          RingHom.ext fun x ↦ by simp
        change χ.val.2.toAdd ((starRingEnd ℂ).comp ((starRingEnd ℂ).comp (cmEmbAt F d τ))) = _
        rw [hcc, hχ_cm τ (hτ ▸ hℓF) hτ]; omega
      simpa [ω, hω_eval] using carayol_avatar_negConstType_local_props ω (k - 2) hω_unr htype hA
  · have htype : ∀ σ : cmCompositum F d →+* ℂ, New.inducedPrime (p := ℓ) σ = wE →
        ω.val.2.toAdd σ = -((0 : ℕ) : ℤ) := fun σ hσ ↦
      absurd (hσ ▸ New.natCast_mem_placeOfEmb (p := ℓ) (New.ιℓ.toRingHom.comp σ)) hℓE
    simpa [ω, hω_eval] using carayol_avatar_negConstType_local_props ω 0 hω_unr htype hA

end Lib.HilbertGalois.Carayol
