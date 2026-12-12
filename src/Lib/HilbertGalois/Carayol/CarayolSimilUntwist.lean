module

public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.HilbertGalois.Carayol.CarayolSimilCMTypeSheet
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeGlue
public import Lib.HilbertGalois.Carayol.CarayolSimilAvatarCompat
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.ClassField.Global.Chebotarev
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# 2D CM-Character Untwist and Auxiliary Ramification Removal

1. `carayol_cmSplit_mostFrobenii`: along `New.mostFrobenii (cmCompositum F d)`, almost all
   Frobenius data lie over good split places of `F` with `HasSiblingPlace`, `star w ≠ w`, `w.q = v.q`.
2. `carayol_avatar_at_ell_of_cmType`: local-global compatibility for `cmStarAlgHeckeChar χ` at
   places `wE ∣ ℓ` via `cmCompositum_inducedPrime_cmEmbAt_dichotomy` and
   `carayol_avatar_negConstType_local_props`.
3. `carayol_untwist_galRep2`: untwists a 2-dimensional Galois representation `r'` attached to the
   `χ`-twisted eigenvalues `(λ_w * a_T v, λ_w ^ 2 * a_S v)` and shifted Hodge–Tate jumps into
   `CarayolSplitPrimeCurveGalRepData` for `(a_T, a_S)`.
4. `carayol_galRepData_of_forall_avoid`: removes auxiliary ramification places of `χ` by
   conjugation across `mostFrobenii`, recovering `CarayolSplitPrimeCurveGalRepData` at exact `S`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitFrobeniiAndAvatar

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma isSplit_of_ram_ell {ℓ : ℕ} {D : QuatAlg F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) : D.IsSplitAtFinPlace v := by
  by_contra hnot; have hmem : v ∈ D.ramFinPlaces := hnot
  rcases hram with h0 | ⟨v₀, hv₀, h1⟩
  · simp [h0] at hmem
  · rw [h1, Set.mem_singleton_iff] at hmem; exact hv (hmem ▸ hv₀)

private lemma not_mem_sq_of_not_dvd_diff {E : Type} [Field E] [NumberField E]
    {w : New.FinPlace E} {p : ℕ} (hp : p.Prime) (hndvd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 E)) :
    (p : 𝓞 E) ∉ w.asIdeal ^ 2 := fun hsq ↦ hndvd <| by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  simpa using pow_sub_one_dvd_differentIdeal ℤ w.asIdeal 2 (by simp [hp.ne_zero])
    (by simp [Ideal.map_span, hsq] : w.asIdeal ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 E)))

private lemma cmCompositum_star_ne_of_prime_q {d : ℕ} [New.PrimeSevenModEight d]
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
  have hp_mem : (p : 𝓞 E) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
  have hdvd : ringChar (𝓞 E ⧸ w.asIdeal) ∣ p :=
    (ringChar.spec (𝓞 E ⧸ w.asIdeal) p).mp <| by
      rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hp_mem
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
  have hsurj : Function.Surjective φ := by
    let e : ZMod p ≃ (𝓞 E ⧸ w.asIdeal) := Fintype.equivOfCardEq (by rw [ZMod.card, hcard'])
    have hcomp : Function.Surjective (e.symm ∘ φ) :=
      Finite.injective_iff_surjective.mp (e.symm.injective.comp φ.injective)
    intro y; obtain ⟨n, hn⟩ := hcomp (e.symm y); exact ⟨n, e.symm.injective hn⟩
  obtain ⟨n, hn⟩ := hsurj (Ideal.Quotient.mk w.asIdeal α)
  have hsub : (n.val : 𝓞 E) - α ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, ← hn]
    have hnv : φ n = ((n.val : ℕ) : 𝓞 E ⧸ w.asIdeal) := by
      rw [← map_natCast φ n.val, ZMod.natCast_zmod_val]
    rw [hnv, sub_self]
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

/-- Almost all Frobenius data in `New.mostFrobenii (cmCompositum F d)` lie over split places of `F`
outside `S_avoid ∪ {ℓ}` with `HasSiblingPlace`, `star w ≠ w`, and `w.q = v.q`. -/
theorem carayol_cmSplit_mostFrobenii {ℓ d : ℕ} [New.ThePrime ℓ] [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hdeg : 2 ≤ Module.finrank ℚ F)
    {D : QuatAlg F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    (S_avoid : Finset (New.FinPlace F)) :
    ∀ᶠ y : New.FrobeniusDatum (cmCompositum F d) in New.mostFrobenii (cmCompositum F d),
      let v := y.place.below F
      v ∉ S_avoid ∧ (ℓ : 𝓞 F) ∉ v.asIdeal ∧ D.IsSplitAtFinPlace v ∧ HasSiblingPlace v ∧
        star y.place ≠ y.place ∧ y.place.q = v.q ∧ New.chiK d v.q.minFac = 1 := by
  let E := cmCompositum F d
  let N_S : ℕ := ∏ v ∈ S_avoid, v.q
  have : NeZero N_S := ⟨Finset.prod_ne_zero_iff.mpr fun v _ ↦ (lt_trans zero_lt_one v.one_lt_q).ne'⟩
  have : NeZero (2 * d) := ⟨mul_ne_zero two_ne_zero (Fact.out : d.Prime).ne_zero⟩
  have hgood : ∀ᶠ w : New.FinPlace E in Filter.cofinite,
      (N_S : 𝓞 E) ∉ w.asIdeal ∧ (ℓ : 𝓞 E) ∉ w.asIdeal ∧ ((2 * d : ℕ) : 𝓞 E) ∉ w.asIdeal ∧
        ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 E) :=
    (New.finite_natCast_mem (K := E) N_S).eventually_cofinite_notMem.and
      ((New.finite_natCast_mem (K := E) ℓ).eventually_cofinite_notMem.and
        ((New.finite_natCast_mem (K := E) (2 * d)).eventually_cofinite_notMem.and
          (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))).eventually_cofinite_notMem))
  exact New.eventually_mostFrobenii hgood fun y ⟨hNS, hℓE, h2d, hdiff⟩ ↦ by
    let v := y.place.below F
    have hv_notS : v ∉ S_avoid := fun hvS ↦ hNS <| by
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun v : New.FinPlace F ↦ v.q) hvS
      dsimp only [N_S]; rw [ht, Nat.cast_mul]
      have hmemE : (v.q : 𝓞 E) ∈ y.place.asIdeal := by
        simpa [v, New.FinPlace.below] using Ideal.absNorm_mem v.asIdeal
      exact y.place.asIdeal.mul_mem_right _ hmemE
    have hv_notℓ : (ℓ : 𝓞 F) ∉ v.asIdeal := fun h ↦ hℓE (by simpa [v, New.FinPlace.below] using h)
    have hq_eq : y.place.q = v.q :=
      (y.prime_q.pow_eq_iff.mp ((y.place.below F).asIdeal.absNorm_pow_inertiaDeg y.place.asIdeal)).1.symm
    have hv_unram : (v.q : 𝓞 F) ∉ v.asIdeal ^ 2 := fun hsq ↦
      not_mem_sq_of_not_dvd_diff y.prime_q hdiff <| by
        have hle : Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (v.asIdeal ^ 2) ≤ y.place.asIdeal ^ 2 := by
          rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr le_rfl) 2
        simpa [hq_eq] using hle (Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 E)) hsq)
    have hchi_v : New.chiK d v.q.minFac = 1 := by
      rw [← hq_eq, y.prime_q.minFac_eq]
      exact carayol_chiK_eq_one_of_q_eq_prime y.prime_q rfl fun h ↦ h2d <| by
        rw [Nat.cast_mul]; exact y.place.asIdeal.mul_mem_left _ (by simpa [New.FinPlace.below] using h)
    exact ⟨hv_notS, hv_notℓ, isSplit_of_ram_ell hram hv_notℓ,
      hasSiblingPlace_of_prime_q_unramified hdeg (hq_eq ▸ y.prime_q) hv_unram,
      cmCompositum_star_ne_of_prime_q y.prime_q h2d, hq_eq, hchi_v⟩

/-- Local-global compatibility of `avatar (cmStarAlgHeckeChar χ)` at a place `wE ∣ ℓ` when `χ`
has CM infinity type `(2 - k, 0)` and `New.chiK d ℓ = 1`. -/
theorem carayol_avatar_at_ell_of_cmType {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hk : 2 ≤ k) (hchi : New.chiK d ℓ = 1)
    (χ : New.AlgHeckeChar (cmCompositum F d))
    (hχ_cm : ∀ τ : InfinitePlace F, χ.val.2.toAdd (cmEmbAt F d τ) = 2 - (k : ℤ))
    (hχ_conj : ∀ τ : InfinitePlace F, χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = 0)
    {wE : New.FinPlace (cmCompositum F d)} (hℓE : (ℓ : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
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
  rcases cmCompositum_inducedPrime_cmEmbAt_dichotomy (F := F) hchi hℓE with hsheet | hsheet
  · have htype : ∀ σ : cmCompositum F d →+* ℂ, New.inducedPrime (p := ℓ) σ = wE →
        ω.val.2.toAdd σ = -((0 : ℕ) : ℤ) := fun σ hσ ↦ by
      obtain ⟨τ, rfl⟩ := hsheet σ hσ
      change χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = 0; exact hχ_conj τ
    simpa [ω, hω_eval] using carayol_avatar_negConstType_local_props ω 0 hω_unr htype hA
  · have htype : ∀ σ : cmCompositum F d →+* ℂ, New.inducedPrime (p := ℓ) σ = wE →
        ω.val.2.toAdd σ = -((k - 2 : ℕ) : ℤ) := fun σ hσ ↦ by
      obtain ⟨τ, rfl⟩ := hsheet σ hσ
      have hcc : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = cmEmbAt F d τ :=
        RingHom.ext fun x ↦ by simp
      change χ.val.2.toAdd ((starRingEnd ℂ).comp ((starRingEnd ℂ).comp (cmEmbAt F d τ))) = _
      rw [hcc, hχ_cm τ]; omega
    simpa [ω, hω_eval] using carayol_avatar_negConstType_local_props ω (k - 2) hω_unr htype hA

end SplitFrobeniiAndAvatar

section Untwist2DAndRamificationRemoval

/-- **2D Galois representation untwist**: twists a 2-dimensional representation `r'` attached to
the `χ`-twisted eigenvalues `(λ_w * a_T v, λ_w ^ 2 * a_S v)` and shifted Hodge–Tate jumps
`{ω(σ), ω(σ) + k - 1}` by `avatar (cmStarAlgHeckeChar χ)` to recover
`CarayolSplitPrimeCurveGalRepData` for the untwisted eigenvalues `(a_T, a_S)`. -/
def carayol_untwist_galRep2 {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F}
    {S_ext : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    (hk : 2 ≤ k) (hchi : New.chiK d ℓ = 1)
    (χ : New.AlgHeckeChar (cmCompositum F d))
    (hχ_cm : ∀ τ : InfinitePlace F, χ.val.2.toAdd (cmEmbAt F d τ) = 2 - (k : ℤ))
    (hχ_conj : ∀ τ : InfinitePlace F, χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = 0)
    (hχ_unr : ∀ wE : New.FinPlace (cmCompositum F d), wE.below F ∉ S_ext →
      New.CharUnramifiedAt χ.val.1 (star wE))
    (r' : New.GalRep ℓ (cmCompositum F d) (Fin 2))
    (hr'_cont : Continuous r') (hr'_ss : New.IsTraceNondeg r')
    (hr'_away : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S_ext → (ℓ : 𝓞 F) ∉ v.asIdeal →
      HasSiblingPlace v → New.chiK d v.q.minFac = 1 → ∀ wE : New.FinPlace (cmCompositum F d),
        wE.below F = v → star wE ≠ wE → wE.q = v.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          let lam : ℂ := ((χ.val.1 (New.locIdele (star wE) (New.uniformizer (star wE))))⁻¹ : ℂˣ)
          (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, r' g = 1) ∧
          (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            Matrix.trace (r' s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (lam * a_T v) ∧
            (r' s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((v.q : ℂ) * (lam ^ 2 * a_S v))))
    (hr'_ell : ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
      New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u → u ∉ S_ext →
      (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u → w.k τ = k ∧ w.detPow τ = 0) →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = u → star wE ≠ wE → wE.q = u.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          let lam : ℂ := ((χ.val.1 (New.locIdele (star wE) (New.uniformizer (star wE))))⁻¹ : ℂˣ)
          New.GaloisRep.IsGoodAt r' A ∧
          (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
            HasJumpsAtEmb r' A (cmEmbAt F d τ₀)
              ({(cmStarAlgHeckeChar χ).val.2.toAdd (cmEmbAt F d τ₀),
                (cmStarAlgHeckeChar χ).val.2.toAdd (cmEmbAt F d τ₀) + ((k : ℤ) - 1)} : Multiset ℤ)) ∧
          ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            New.GaloisRep.PolyKillsAt r' A s
              (carayolHeckePoly u.q (New.ιℓ (lam * a_T u)) (New.ιℓ (lam ^ 2 * a_S u)))) :
    CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S_ext a_T a_S := by
  let E := cmCompositum F d
  let ω := cmStarAlgHeckeChar χ
  let μ : Gal(New.Ω / E) →* (PadicAlgCl ℓ)ˣ := New.AlgHeckeChar.avatar ω
  let r : New.GalRep ℓ E (Fin 2) := New.twistByChar μ r'
  have htw : ∀ g : Gal(New.Ω / E), (r g).val = (μ g).val • (r' g).val := fun _ ↦ rfl
  refine ⟨r, Continuous.of_coeHom_comp ((Units.continuous_val.comp (New.AlgHeckeChar.continuous_avatar ω)).smul
    (Units.continuous_val.comp hr'_cont)), hr'_ss.twist μ, ?_, ?_⟩
  · intro v hv_sp hvS hvℓ hv_sib hchi_p wE hw_bel hw_st hw_q A hA
    have hℓE : (ℓ : 𝓞 E) ∉ wE.asIdeal := fun h ↦ hvℓ (by simpa [← hw_bel, New.FinPlace.below] using h)
    have hunr : New.CharUnramifiedAt χ.val.1 (star wE) := hχ_unr wE (hw_bel.symm ▸ hvS)
    obtain ⟨hμ_in, hμ_fr⟩ := carayol_avatar_away_from_ell ω hℓE (cmStarAlgHeckeChar_unramified χ hunr) hA
    obtain ⟨hr'_in, hr'_fr⟩ := hr'_away v hv_sp hvS hvℓ hv_sib hchi_p wE hw_bel hw_st hw_q A hA
    refine ⟨fun g hg ↦ Units.ext <| by rw [htw g, hμ_in g hg, hr'_in g hg]; simp, fun s hs ↦ ?_⟩
    set uχ : ℂˣ := χ.val.1 (New.locIdele (star wE) (New.uniformizer (star wE)))
    have hμs : (μ s).val = New.ιℓ (uχ : ℂ) := by
      rw [hμ_fr s hs, cmStarAlgHeckeChar_apply_uniformizer χ hunr]
    obtain ⟨htr', hdet'⟩ := hr'_fr s hs
    have hu_cancel : (uχ : ℂ) * (uχ⁻¹ : ℂˣ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine ⟨?_, ?_⟩
    · rw [htw s, Matrix.trace_smul, smul_eq_mul, hμs, htr', ← map_mul, ← mul_assoc, hu_cancel, one_mul]
    · rw [htw s, Matrix.det_smul, Fintype.card_fin, hμs, hdet', ← map_pow, ← map_mul]
      congr 1; calc (uχ : ℂ) ^ 2 * ((v.q : ℂ) * (((uχ⁻¹ : ℂˣ) : ℂ) ^ 2 * a_S v))
          = (v.q : ℂ) * (((uχ : ℂ) * (uχ⁻¹ : ℂˣ)) ^ 2 * a_S v) := by ring
        _ = (v.q : ℂ) * a_S v := by rw [hu_cancel, one_pow, one_mul]
  · intro u huℓ hu_sib hu_ind hu_sp huS hu_wt wE hw_bel hw_st hw_q A hA
    have hℓE : (ℓ : 𝓞 E) ∈ wE.asIdeal := by simpa [← hw_bel, New.FinPlace.below] using huℓ
    have hunr : New.CharUnramifiedAt χ.val.1 (star wE) := hχ_unr wE (hw_bel.symm ▸ huS)
    obtain ⟨hμ_good, hμ_jump, hμ_kill⟩ :=
      carayol_avatar_at_ell_of_cmType hk hchi χ hχ_cm hχ_conj hℓE hunr hA
    obtain ⟨hr'_good, hr'_jump, hr'_kill⟩ := hr'_ell u huℓ hu_sib hu_ind hu_sp huS hu_wt wE hw_bel hw_st hw_q A hA
    obtain ⟨-, hloc_good, hloc_jump, hloc_kill⟩ := New.GaloisRep.localConditions_twist A htw
    refine ⟨hloc_good hr'_good hμ_good, fun hwE_cm ↦ ?_, fun s hs ↦ ?_⟩
    · have hocc' := (hloc_jump (hasJumpsAtEmb_to_occursIn (hr'_jump hwE_cm)) hμ_jump).congr hA
        (J' := fun σ ↦ if σ = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) fun σ _ ↦ ?_
      · exact carayol_hasJumpsAtEmb_of_occursIn_fin2 (hloc_good hr'_good hμ_good) hk _ hocc'
      · by_cases hσ : σ = cmEmbAt F d τ₀
        · subst hσ; simp only [↓reduceIte]
          change Multiset.map (fun v : ℤ ↦ v + -ω.val.2.toAdd (cmEmbAt F d τ₀))
            ({ω.val.2.toAdd (cmEmbAt F d τ₀), ω.val.2.toAdd (cmEmbAt F d τ₀) + ((k : ℤ) - 1)} : Multiset ℤ) =
            {0, (k : ℤ) - 1}
          simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
          have h1 : ω.val.2.toAdd (cmEmbAt F d τ₀) + -ω.val.2.toAdd (cmEmbAt F d τ₀) = 0 := add_neg_cancel _
          have h2 : ω.val.2.toAdd (cmEmbAt F d τ₀) + ((k : ℤ) - 1) + -ω.val.2.toAdd (cmEmbAt F d τ₀) = (k : ℤ) - 1 := by omega
          rw [h1, h2]
        · simp [hσ]
    · set uχ : ℂˣ := χ.val.1 (New.locIdele (star wE) (New.uniformizer (star wE)))
      have hc_ne : New.ιℓ ((uχ⁻¹ : ℂˣ) : ℂ) ≠ 0 := by simp
      have hcomp := carayolHeckePoly_twist_comp (R := PadicAlgCl ℓ) u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)) hc_ne
      have hinv : (New.ιℓ ((uχ⁻¹ : ℂˣ) : ℂ))⁻¹ = New.ιℓ (uχ : ℂ) := by
        rw [← map_inv₀]; congr 1; rw [Units.val_inv_eq_inv_val, inv_inv]
      rw [hinv] at hcomp
      have hP' : New.GaloisRep.PolyKillsAt r' A s
          ((carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u))).comp (C (New.ιℓ (uχ : ℂ)) * X)) := by
        rw [hcomp]
        refine (hr'_kill s hs).of_dvd ?_
        have hmul_eq : carayolHeckePoly u.q (New.ιℓ (((uχ⁻¹ : ℂˣ) : ℂ) * a_T u))
            (New.ιℓ (((uχ⁻¹ : ℂˣ) : ℂ) ^ 2 * a_S u)) =
            carayolHeckePoly u.q (New.ιℓ ((uχ⁻¹ : ℂˣ) : ℂ) * New.ιℓ (a_T u))
              (New.ιℓ ((uχ⁻¹ : ℂˣ) : ℂ) ^ 2 * New.ιℓ (a_S u)) := by
          simp [map_mul, map_pow]
        rw [← hmul_eq]; exact dvd_mul_left _ _
      exact hloc_kill hP' (hμ_kill s hs)

/-- **Auxiliary ramification removal**: given one base `CarayolSplitPrimeCurveGalRepData` at `S₀`
and, for every `v ∉ S`, another `CarayolSplitPrimeCurveGalRepData` at some `S_v` avoiding `v`,
conjugation via `mostFrobenii` + `IsTraceNondeg.exists_conj_of_trace_eq` transfers every local
property at `v` to the base representation, yielding `CarayolSplitPrimeCurveGalRepData` at `S`. -/
def carayol_galRepData_of_forall_avoid {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hdeg : 2 ≤ Module.finrank ℚ F) (hk : 2 ≤ k)
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {S S₀ : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    (h₀ : CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S₀ a_T a_S)
    (h_avoid : ∀ v : New.FinPlace F, v ∉ S →
      ∃ S_v : Finset (New.FinPlace F), v ∉ S_v ∧
        Nonempty (CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S_v a_T a_S)) :
    CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S a_T a_S := by
  classical
  let E := cmCompositum F d
  have hcont_tr {ρ : New.GalRep ℓ E (Fin 2)} (hρ : Continuous ρ) :
      Continuous (fun g : Gal(New.Ω / E) ↦ (ρ g).val.trace) := by
    have hval : Continuous (fun g : Gal(New.Ω / E) ↦ (ρ g).val) := Units.continuous_val.comp hρ
    have hent (i j : Fin 2) : Continuous (fun g : Gal(New.Ω / E) ↦ (ρ g).val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hval)
    simp only [Matrix.trace_fin_two]
    exact (hent 0 0).add (hent 1 1)
  have hconj_of {S_v : Finset (New.FinPlace F)}
      (h₁ : CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S_v a_T a_S) :
      ∃ Q : GL (Fin 2) (PadicAlgCl ℓ),
        ∀ g : Gal(New.Ω / E), (h₁.ρ g).val * Q.val = Q.val * (h₀.ρ g).val := by
    have htr_all : ∀ g : Gal(New.Ω / E), (h₁.ρ g).val.trace = (h₀.ρ g).val.trace := by
      have hdense : Dense {g : Gal(New.Ω / E) | (h₁.ρ g).val.trace = (h₀.ρ g).val.trace} :=
        New.dense_of_mostFrobenii <| by
          filter_upwards [carayol_cmSplit_mostFrobenii (ℓ := ℓ) (d := d) hdeg hram (S₀ ∪ S_v)] with y
            ⟨hvS, hvℓ, hsp, hsib, hst, hq, hchi_v⟩
          have h1 := (h₁.good_away (y.place.below F) hsp (Finset.notMem_union.mp hvS).2 hvℓ hsib
            hchi_v y.place rfl hst hq y.valuationSubring y.isPlaceOver).2 y.frob y.isFrob_inv
          have h0 := (h₀.good_away (y.place.below F) hsp (Finset.notMem_union.mp hvS).1 hvℓ hsib
            hchi_v y.place rfl hst hq y.valuationSubring y.isPlaceOver).2 y.frob y.isFrob_inv
          exact h1.1.trans h0.1.symm
      exact congrFun (Continuous.ext_on hdense (hcont_tr h₁.continuous) (hcont_tr h₀.continuous) fun _ hg ↦ hg)
    exact New.IsTraceNondeg.exists_conj_of_trace_eq
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))).comp h₀.ρ)
      h₁.isTraceNondeg (AlgHom.id (PadicAlgCl ℓ) _) h₀.isTraceNondeg.hasSemiprimeSpan htr_all
  refine ⟨h₀.ρ, h₀.continuous, h₀.isTraceNondeg, ?_, ?_⟩
  · intro v hsp hvS hvℓ hsib hchi_p wE hw_bel hst hq A hA
    obtain ⟨S_v, hvSv, ⟨h₁⟩⟩ := h_avoid v hvS
    obtain ⟨Q, hQ⟩ := hconj_of h₁
    have hρ_eq (g : Gal(New.Ω / E)) : h₀.ρ g = Q⁻¹ * h₁.ρ g * Q := Units.ext <| by
      simpa [Matrix.mul_assoc] using (congrArg (Q.val⁻¹ * ·) (hQ g)).symm
    obtain ⟨h1_in, h1_fr⟩ := h₁.good_away v hsp hvSv hvℓ hsib hchi_p wE hw_bel hst hq A hA
    refine ⟨fun g hg ↦ by rw [hρ_eq g, h1_in g hg, mul_one, inv_mul_cancel], fun s hs ↦ ?_⟩
    obtain ⟨htr, hdet⟩ := h1_fr s hs
    rw [show (h₀.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = Q.val⁻¹ * (h₁.ρ s).val * Q.val by
      simpa using congrArg Units.val (hρ_eq s)]
    exact ⟨by simpa [Matrix.trace_mul_cycle, Q.val_inv] using htr, by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.coe_units_inv,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul, hdet]⟩
  · intro u huℓ hu_sib hu_ind hu_sp huS hu_wt wE hw_bel hst hq A hA
    obtain ⟨S_u, huSu, ⟨h₁⟩⟩ := h_avoid u huS
    obtain ⟨Q, hQ⟩ := hconj_of h₁
    obtain ⟨hgood, hjumps, hkills⟩ := h₁.good_at_ell u huℓ hu_sib hu_ind hu_sp huSu hu_wt wE hw_bel hst hq A hA
    have h₀_good := isGoodAt_of_conj_on_split_decomp (F := E) (E := E) (MonoidHom.id _)
      (fun _ _ ↦ rfl) (fun g _ ↦ ⟨g, rfl⟩) hQ hgood
    refine ⟨h₀_good, fun hwE_cm ↦ ?_, fun s hs ↦ ?_⟩
    · have h_occ_A : New.GaloisRep.JumpsRelAt h₁.ρ
          (ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω))
          New.GaloisRep.OccursIn
          (fun σ : E →+* ℂ ↦ if σ.comp (RingHom.id E) = cmEmbAt F d τ₀
            then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) := by
        rw [show ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A from by ext; rfl]
        simpa only [RingHom.comp_id] using hasJumpsAtEmb_to_occursIn (hjumps hwE_cm)
      have h_occ : New.GaloisRep.JumpsRelAt h₀.ρ A New.GaloisRep.OccursIn
          (fun σ : E →+* ℂ ↦ if σ = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) :=
        New.GaloisRep.jumpsRelAt_of_retract (φ := MonoidHom.id _) (A := A)
          (r := h₀.ρ) (r' := h₁.ρ) (RingEquiv.refl New.Ω) (RingHom.id E)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) Filter.univ_mem (fun g _ ↦ hQ g) Q.inv_val Q.val_inv h_occ_A
      exact carayol_hasJumpsAtEmb_of_occursIn_fin2 h₀_good hk (cmEmbAt F d τ₀) h_occ
    · have h_kill_A : New.GaloisRep.PolyKillsAt h₁.ρ
          (ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω)) s
          (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u))) := by
        rw [show ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A from by ext; rfl]
        exact hkills s hs
      exact New.GaloisRep.polyKillsAt_of_retract (φ := MonoidHom.id _)
        (r := h₀.ρ) (r' := h₁.ρ) (A := A) (RingEquiv.refl New.Ω) (fun _ _ ↦ rfl) Filter.univ_mem
        (fun g _ ↦ hQ g) Q.inv_val (Set.mem_univ s) h_kill_A

end Untwist2DAndRamificationRemoval

end Lib.HilbertGalois.Carayol
