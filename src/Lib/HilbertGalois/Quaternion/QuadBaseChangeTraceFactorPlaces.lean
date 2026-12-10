module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNorm
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormLoc
public import Lib.HilbertGalois.Quaternion.QuadRamLevel
public import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Ideal.Over
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits

/-!
# Local `K₁(𝔫)` helpers, place dichotomy, and split local ring isomorphisms

* `mem_localK1_iff_factor`, `localK1_eq_localIntGL_of_not_dvd_factor`,
  `mem_K1_iff_forall_evalAt_factor`, `isOpen_localK1_factor`, `isCompact_localK1_factor`.
* `quadExt_place_dichotomy`: every `v : New.FinPlace F` is either split (`w₁ ≠ w₂`, `σ w₁ = w₂`,
  `e = 1`, `q = v.q`) or non-split (unique `w` above `v`, `σ w = w`, inert `w.q = v.q ^ 2` or
  ramified `e = 2`).
* `splitLocRingEquivFactor`, `v_splitLocRingEquivFactor`, `locSigma_comp_splitLocMap`,
  `mem_localK1_quadExt_iff_split`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section LocalK1Helpers

variable {K : Type} [Field K] [NumberField K]

lemma mem_localK1_iff_factor (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    g ∈ localK1 𝔫 v ↔
      g ∈ New.localIntGL (Fin 2) v ∧
      Valued.v (g.1 1 0) ≤
        WithZero.exp (-(FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K))) ∧
      Valued.v (g.1 1 1 - 1) ≤
        WithZero.exp (-(FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K))) := by
  have hint_iff : g ∈ New.localIntGL (Fin 2) v ↔
      (∀ i j, Valued.v (g.1 i j) ≤ 1) ∧ (∀ i j, Valued.v (g⁻¹.1 i j) ≤ 1) := by
    rw [New.mem_intGL]; simp [New.mem_LocInt]
  rw [localK1, Subgroup.mem_comap, K1, mem_level1_iff, hint_iff]
  constructor
  · rintro ⟨hg, hginv, h10, h11⟩
    refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ?_, ?_⟩
    · have h := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
        (mem_integralAdeles.mp (hg i j) v)
      rwa [singlePlaceGL_apply_self] at h
    · have h := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
        (mem_integralAdeles.mp (hginv i j) v)
      rwa [← map_inv (singlePlaceGL v) g, singlePlaceGL_apply_self] at h
    · simpa [singlePlaceGL_apply_self] using mem_completedIdeal_iff_forall_val.mp h10 v
    · simpa [singlePlaceGL_apply_self] using mem_completedIdeal_iff_forall_val.mp h11 v
  · rintro ⟨⟨hg, hginv⟩, h10, h11⟩
    refine ⟨fun i j ↦ mem_integralAdeles.mpr fun u ↦ ?_,
      fun i j ↦ mem_integralAdeles.mpr fun u ↦ ?_,
      mem_completedIdeal_iff_forall_val.mpr fun u ↦ ?_,
      mem_completedIdeal_iff_forall_val.mpr fun u ↦ ?_⟩
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact hg i j
      · rw [singlePlaceGL_apply_ne v g i j hu]; split_ifs <;> simp
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← map_inv (singlePlaceGL v) g]
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact hginv i j
      · rw [singlePlaceGL_apply_ne v g⁻¹ i j hu]; split_ifs <;> simp
    · change Valued.v (((singlePlaceGL v g : GL (Fin 2) (New.𝔸f K)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f K)) 1 0 u) ≤ _
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact h10
      · rw [singlePlaceGL_apply_ne v g 1 0 hu]; simp
    · change Valued.v (((singlePlaceGL v g : GL (Fin 2) (New.𝔸f K)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f K)) 1 1 u - 1) ≤ _
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact h11
      · rw [singlePlaceGL_apply_ne v g 1 1 hu]; simp

lemma localK1_eq_localIntGL_of_not_dvd_factor (𝔫 : (Ideal (𝓞 K))⁰) {v : New.FinPlace K}
    (hv : ¬ v.asIdeal ∣ 𝔫.1) : localK1 𝔫 v = New.localIntGL (Fin 2) v := by
  ext g
  rw [mem_localK1_iff_factor,
    (FractionalIdeal.count_coeIdeal_eq_zero_iff
      (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).mpr hv,
    neg_zero, WithZero.exp_zero]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, ?_⟩⟩
  · exact (New.mem_LocInt).mp ((New.mem_intGL.mp h).1 1 0)
  · exact (Valuation.map_sub _ _ _).trans
      (max_le ((New.mem_LocInt).mp ((New.mem_intGL.mp h).1 1 1)) (by simp))

lemma mem_K1_iff_forall_evalAt_factor (𝔫 : (Ideal (𝓞 K))⁰) (g : GL (Fin 2) (New.𝔸f K)) :
    g ∈ K1 𝔫 ↔ ∀ v : New.FinPlace K,
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ localK1 𝔫 v := by
  constructor
  · intro hg v
    rw [mem_localK1_iff_factor, New.mem_intGL]
    obtain ⟨h1, h2, h10, h11⟩ := mem_level1_iff.mp hg
    refine ⟨⟨fun i j ↦ (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
        (mem_integralAdeles.mp (h1 i j) v), fun i j ↦ ?_⟩,
      mem_completedIdeal_iff_forall_val.mp h10 v,
      mem_completedIdeal_iff_forall_val.mp h11 v⟩
    have hi := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
      (mem_integralAdeles.mp (h2 i j) v)
    rwa [← map_inv (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v)) g]
  · intro h
    refine mem_K1_of_pointwise fun v ↦ ⟨𝔫, singlePlaceGL v (Matrix.GeneralLinearGroup.map
        (adeleEvalRingHom v) g), h v, le_rfl,
      fun i j ↦ (singlePlaceGL_apply_self v
        (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g) i j).symm, fun i j ↦ ?_⟩
    rw [← map_inv (singlePlaceGL v), singlePlaceGL_apply_self]; rfl

lemma isOpen_localK1_factor (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K) :
    IsOpen (localK1 𝔫 v : Set (GL (Fin 2) (New.LocField v))) := by
  have hle : localPrincipalCong v (FractionalIdeal.count K v
      (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K)).toNat ≤ localK1 𝔫 v := fun g hg ↦ by
    obtain ⟨h1, h2, hcong⟩ := mem_localPrincipalCong_iff.mp hg
    have hcast : ((FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K)).toNat : ℤ) =
        FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K) :=
      Int.toNat_of_nonneg (FractionalIdeal.count_coeIdeal_nonneg K v 𝔫.1)
    rw [mem_localK1_iff_factor, New.mem_intGL]
    exact ⟨⟨h1, h2⟩, by simpa [hcast] using hcong 1 0, by simpa [hcast] using hcong 1 1⟩
  exact Subgroup.isOpen_mono hle (isOpen_localPrincipalCong v _)

lemma isCompact_localK1_factor (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K) :
    IsCompact (localK1 𝔫 v : Set (GL (Fin 2) (New.LocField v))) :=
  (New.isCompact_localIntGL v).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_localK1_factor 𝔫 v))
    fun _ h ↦ (mem_localK1_iff_factor 𝔫 v _).mp h |>.1

end LocalK1Helpers

section PlaceDichotomy

omit [NumberField F] in
private lemma gal_eq_one_or_quadExtGalAut_factor {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (τ : quadExtField F d ≃ₐ[F] quadExtField F d) :
    τ = AlgEquiv.refl ∨ τ = quadExtGalAut F d := by
  let pb := IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
  have hgen : IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d) = quadExtSqrtMem F d :=
    Subtype.ext rfl
  have hsq : (τ (quadExtSqrtMem F d)) ^ 2 = (quadExtSqrtMem F d) ^ 2 := by
    rw [← map_pow, QBCI.quadExtSqrtMem_sq_inert F d, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left; refine AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext ?_)
    change τ (IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d)) = _
    rw [hgen]; exact h
  · right; refine AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext ?_)
    change τ (IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d)) =
      quadExtGalAut F d (IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d))
    rw [hgen, hσ]; exact h

private lemma exists_gal_comap_eq {d : ℕ}
    {v : New.FinPlace F} {u w : New.FinPlace (quadExtField F d)}
    (hu : u.below F = v) (hw : w.below F = v) :
    ∃ τ : quadExtField F d ≃ₐ[F] quadExtField F d,
      New.FinPlace.comap τ.toRingHom w = u := by
  let F₀ := quadExtField F d
  have _ : IsGalois F F₀ := isGalois_quadExtField F d
  have _ : Algebra.IsIntegral (𝓞 F) (𝓞 F₀) := Algebra.IsIntegral.tower_top ℤ
  have _ : u.asIdeal.LiesOver v.asIdeal := ⟨hu.symm ▸ rfl⟩
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm ▸ rfl⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal u.asIdeal w.asIdeal (F₀ ≃ₐ[F] F₀)
  refine ⟨τ, HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
  change RingOfIntegers.mapRingHom τ.toRingHom x ∈ w.asIdeal ↔ x ∈ u.asIdeal
  rw [← hτ]
  have hsmul : RingOfIntegers.mapRingHom τ.toRingHom x = τ • x := Subtype.ext rfl
  rw [hsmul]
  exact ⟨fun hx ↦ by
    have h1 := Ideal.smul_mem_pointwise_smul τ⁻¹ (τ • x) (τ • u.asIdeal) hx
    simpa [inv_smul_smul] using h1,
    fun hx ↦ Ideal.smul_mem_pointwise_smul τ x u.asIdeal hx⟩

/-- For `F₀ = quadExtField F d` of degree `2` over `F`, every finite place `v` of `F` is either
split (`w₁ ≠ w₂`, `σ w₁ = w₂`, `e = 1`, `q = v.q`) or non-split (unique `w` over `v`, `σ w = w`,
and either inert `w.q = v.q ^ 2` or ramified `e = 2`). -/
theorem quadExt_place_dichotomy {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (v : New.FinPlace F) :
    (∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂ ∧
      w₁.q = v.q ∧ w₂.q = v.q ∧
      w₁.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w₂.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
      ∀ w : New.FinPlace (quadExtField F d), w.below F = v → w = w₁ ∨ w = w₂) ∨
    (∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w ∧
      (w.q = v.q ^ 2 ∨ w.asIdeal.ramificationIdx (𝓞 F) = 2) ∧
      ∀ w' : New.FinPlace (quadExtField F d), w'.below F = v → w' = w) := by
  let F₀ := quadExtField F d
  let σ := quadExtGalAut F d
  have _ : IsGalois F F₀ := isGalois_quadExtField F d
  obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap F F₀) v
  have hwb : w.below F = v := hw
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [h2, hwb] at hmul
  have hfin : {u : New.FinPlace F₀ | u.below F = v}.Finite :=
    Set.finite_of_ncard_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := by
    by_contra! h0; have : w.asIdeal.ramificationIdx (𝓞 F) = 0 := by omega
    rw [this, zero_mul, mul_zero] at hmul; omega
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  let w' := New.FinPlace.comap σ.toRingHom w
  have hw'_below : w'.below F = v := by
    rw [← hwb]; ext x
    change RingOfIntegers.mapRingHom σ.toRingHom
      (RingOfIntegers.mapRingHom (algebraMap F F₀) x) ∈ w.asIdeal ↔ _
    rw [show RingOfIntegers.mapRingHom σ.toRingHom
        (RingOfIntegers.mapRingHom (algebraMap F F₀) x) =
      RingOfIntegers.mapRingHom (algebraMap F F₀) x from Subtype.ext (σ.commutes x)]; rfl
  have hcomap_refl : New.FinPlace.comap (AlgEquiv.refl : F₀ ≃ₐ[F] F₀).toRingHom w = w :=
    HeightOneSpectrum.ext (Ideal.ext fun _ ↦ Iff.rfl)
  by_cases hfix : w' = w
  · right
    have huniq : ∀ u : New.FinPlace F₀, u.below F = v → u = w := fun u hu ↦ by
      obtain ⟨τ, hτ⟩ := exists_gal_comap_eq F hu hwb
      rcases gal_eq_one_or_quadExtGalAut_factor F hσ τ with rfl | rfl
      · exact hτ.symm.trans hcomap_refl
      · exact hτ.symm.trans hfix
    have hncard1 : {u : New.FinPlace F₀ | u.below F = v}.ncard = 1 := by
      have hset : {u : New.FinPlace F₀ | u.below F = v} = {w} :=
        Set.ext fun u ↦ ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hwb⟩
      rw [hset, Set.ncard_singleton]
    have hef : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 2 := by
      rw [hncard1, one_mul] at hmul; exact hmul
    have h_or : w.q = v.q ^ 2 ∨ w.asIdeal.ramificationIdx (𝓞 F) = 2 := by
      by_cases he2 : w.asIdeal.ramificationIdx (𝓞 F) = 2
      · exact Or.inr he2
      · left
        have he1 : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
          have hdvd : w.asIdeal.ramificationIdx (𝓞 F) ∣ 2 := ⟨_, hef.symm⟩
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
          · exact h1
          · exact absurd h2' he2
        have hf2 : w.asIdeal.inertiaDeg (𝓞 F) = 2 := by rw [he1, one_mul] at hef; exact hef
        have _ : w.asIdeal.LiesOver v.asIdeal := ⟨hwb.symm ▸ rfl⟩
        have hq := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
        rw [hf2] at hq; exact hq.symm
    exact ⟨w, hwb, hfix, h_or, huniq⟩
  · left
    have hge2 : 2 ≤ {u : New.FinPlace F₀ | u.below F = v}.ncard := by
      have hsub : ({w, w'} : Set (New.FinPlace F₀)) ⊆ {u | u.below F = v} := by
        rintro u (rfl | rfl) <;> assumption
      exact (Set.ncard_pair (Ne.symm hfix)) ▸ Set.ncard_le_ncard hsub hfin
    have hpos_ef : 0 < w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) :=
      Nat.mul_pos he_pos hf_pos
    have hncard2 : {u : New.FinPlace F₀ | u.below F = v}.ncard = 2 := by nlinarith
    have hef1 : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
    have he1 : w.asIdeal.ramificationIdx (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_right hef1
    have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left hef1
    have hmul' := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w'
    rw [h2, hw'_below, hncard2] at hmul'
    have hef1' : w'.asIdeal.ramificationIdx (𝓞 F) * w'.asIdeal.inertiaDeg (𝓞 F) = 1 := by omega
    have he1' : w'.asIdeal.ramificationIdx (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_right hef1'
    have hf1' : w'.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left hef1'
    have _ : w.asIdeal.LiesOver v.asIdeal := ⟨hwb.symm ▸ rfl⟩
    have _ : w'.asIdeal.LiesOver v.asIdeal := ⟨hw'_below.symm ▸ rfl⟩
    have hq1 : w.q = v.q := by
      have hq := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal; rw [hf1, pow_one] at hq; exact hq.symm
    have hq2 : w'.q = v.q := by
      have hq := Ideal.absNorm_pow_inertiaDeg v.asIdeal w'.asIdeal; rw [hf1', pow_one] at hq; exact hq.symm
    have hall : ∀ u : New.FinPlace F₀, u.below F = v → u = w ∨ u = w' := fun u hu ↦ by
      obtain ⟨τ, hτ⟩ := exists_gal_comap_eq F hu hwb
      rcases gal_eq_one_or_quadExtGalAut_factor F hσ τ with rfl | rfl
      · left; exact hτ.symm.trans hcomap_refl
      · right; exact hτ.symm
    exact ⟨w, w', Ne.symm hfix, hwb, hw'_below, rfl, hq1, hq2, he1, he1', hall⟩

/-- Local ring isomorphism `LocField (w.below F) ≃+* LocField w` at a split place `w`. -/
def splitLocRingEquivFactor {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q) :
    New.LocField (w.below F) ≃+* New.LocField w :=
  RingEquiv.ofBijective (New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl)
    ⟨(New.locMap (algebraMap F (quadExtField F d)) rfl).injective,
      surjective_locMap_of_ram_one_q_eq F he hq⟩

lemma v_splitLocRingEquivFactor {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q)
    (x : New.LocField (w.below F)) :
    Valued.v (splitLocRingEquivFactor F he hq x) = Valued.v x := by
  let v := w.below F
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨e, -, he_pow⟩ :=
    New.exists_v_locMap_eq_pow (algebraMap F (quadExtField F d)) (u := v) (w := w) rfl
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hϖ_val : v.valuation F (ϖ : F) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]; exact hϖ
  have he_eq : e = 1 := by
    have h1 := he_pow (algebraMap F (New.LocField v) (ϖ : F))
    rw [New.locMap_algebraMap, New.v_algebraMap_eq_valuation, New.v_algebraMap_eq_valuation,
      ← HeightOneSpectrum.valuation_liesOver (quadExtField F d) v w (ϖ : F),
      he, pow_one, hϖ_val] at h1
    have hlog := congrArg WithZero.log h1
    simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, mul_neg, mul_one, neg_inj] at hlog
    exact_mod_cast hlog.symm
  change Valued.v (New.locMap (algebraMap F (quadExtField F d)) rfl x) = Valued.v x
  rw [he_pow x, he_eq, pow_one]

lemma locSigma_comp_splitLocMap {d : ℕ} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hb₁ : w₁.below F = w₂.below F)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (x : New.LocField (w₁.below F)) :
    New.locMap (quadExtGalAut F d).toRingHom hwσ
        (New.locMap (algebraMap F (quadExtField F d)) hb₁.symm x) =
      New.locMap (algebraMap F (quadExtField F d)) rfl x := by
  have hdense := (w₁.below F).denseRange_algebraMap F
  refine congrFun (hdense.equalizer
    ((New.continuous_locMap _ hwσ).comp (New.continuous_locMap _ hb₁.symm))
    (New.continuous_locMap _ rfl) (funext fun c ↦ ?_)) x
  change New.locMap (quadExtGalAut F d).toRingHom hwσ
      (New.locMap (algebraMap F (quadExtField F d)) hb₁.symm (algebraMap F _ c)) =
    New.locMap (algebraMap F (quadExtField F d)) rfl (algebraMap F _ c)
  rw [New.locMap_algebraMap, New.locMap_algebraMap, New.locMap_algebraMap]
  exact congrArg (algebraMap (quadExtField F d) (New.LocField w₁)) ((quadExtGalAut F d).commutes c)

lemma mem_localK1_quadExt_iff_split {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {w : New.FinPlace (quadExtField F d)}
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    Matrix.GeneralLinearGroup.map (splitLocRingEquivFactor F he hq).toRingHom g ∈
        localK1 (quadExtLevel F d 𝔫) w ↔
      g ∈ localK1 𝔫 (w.below F) := by
  let F₀ := quadExtField F d
  let v := w.below F
  let e := splitLocRingEquivFactor F he hq
  have hv_eq : ∀ x, Valued.v (e x) = Valued.v x := v_splitLocRingEquivFactor F he hq
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hcount : FractionalIdeal.count F₀ w
        ((quadExtLevel F d 𝔫).1 : FractionalIdeal (𝓞 F₀)⁰ F₀) =
      FractionalIdeal.count F v (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hI0 : 𝔫.1 ≠ 0 := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
    have hJ0 : (quadExtLevel F d 𝔫).1 ≠ 0 := by
      simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (quadExtLevel F d 𝔫).2
    rw [FractionalIdeal.count_coeIdeal _ _ hJ0, FractionalIdeal.count_coeIdeal _ _ hI0,
      Ideal.count_associates_factors_eq hJ0 w.isPrime w.ne_bot,
      Ideal.count_associates_factors_eq hI0 v.isPrime v.ne_bot,
      w.count_normalizedFactors_eq_multiplicity hJ0,
      v.count_normalizedFactors_eq_multiplicity hI0]
    have hmult := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
      (R := 𝓞 F) (S := 𝓞 F₀) (I := 𝔫.1) hI0 v.irreducible w.irreducible w.ne_bot
    have hJeq : Ideal.map (algebraMap (𝓞 F) (𝓞 F₀)) 𝔫.1 = (quadExtLevel F d 𝔫).1 := rfl
    rw [hJeq, Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, Nat.cast_one,
      one_mul, (FiniteMultiplicity.of_prime_left v.prime hI0).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left w.prime hJ0).emultiplicity_eq_multiplicity] at hmult
    exact_mod_cast (ENat.natCast_inj.mp hmult)
  have hint_w (x : GL (Fin 2) (New.LocField w)) : x ∈ New.localIntGL (Fin 2) w ↔
      (∀ i j, Valued.v (x.1 i j) ≤ 1) ∧ (∀ i j, Valued.v (x⁻¹.1 i j) ≤ 1) := by
    rw [New.mem_intGL]; simp [New.mem_LocInt]
  have hint_v (x : GL (Fin 2) (New.LocField v)) : x ∈ New.localIntGL (Fin 2) v ↔
      (∀ i j, Valued.v (x.1 i j) ≤ 1) ∧ (∀ i j, Valued.v (x⁻¹.1 i j) ≤ 1) := by
    rw [New.mem_intGL]; simp [New.mem_LocInt]
  rw [mem_localK1_iff_factor, mem_localK1_iff_factor, hint_w, hint_v, hcount]
  have hent (i j : Fin 2) : Valued.v ((Matrix.GeneralLinearGroup.map e.toRingHom g).1 i j) =
      Valued.v (g.1 i j) := hv_eq (g.1 i j)
  have hinv_e (i j : Fin 2) : Valued.v (((Matrix.GeneralLinearGroup.map e.toRingHom g)⁻¹).1 i j) =
      Valued.v (g⁻¹.1 i j) := by
    rw [← map_inv]; exact hv_eq (g⁻¹.1 i j)
  have h11 : Valued.v ((Matrix.GeneralLinearGroup.map e.toRingHom g).1 1 1 - 1) =
      Valued.v (g.1 1 1 - 1) := by
    have heq : (Matrix.GeneralLinearGroup.map e.toRingHom g).1 1 1 - 1 = e (g.1 1 1 - 1) := by
      change e (g.1 1 1) - 1 = _; rw [map_sub, map_one]
    rw [heq, hv_eq]
  exact and_congr
    (and_congr (forall₂_congr fun i j ↦ by rw [hent i j]) (forall₂_congr fun i j ↦ by rw [hinv_e i j]))
    (and_congr (by rw [hent 1 0]) (by rw [h11]))

end PlaceDichotomy

end Lib.HilbertGalois
