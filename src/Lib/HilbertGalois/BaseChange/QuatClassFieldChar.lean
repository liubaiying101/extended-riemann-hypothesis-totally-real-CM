module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.BaseChange.LocalWildNormHelpers
import Lib.HilbertGalois.BaseChange.QuatClassFieldLocal
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Global class-field character, norm-congruence levels, and prime-degree splitting

Provides the class-field and ramification inputs to `QuatOrderLevelSetup`:
* `exists_classFieldChar`: the global cyclic class-field character `η : (New.𝔸f F)ˣ →* ℂˣ` of a
  totally real prime-degree Galois extension `L / F`;
* `exists_norm_unitCong_level`: wild/general norm congruence levels `(r_w, r')` at a totally
  ramified place `v` matching `TwistedTraceSetup.K'_F_loc_v`;
* `prime_galois_place_trichotomy`: every finite place of `F` is split, inert, or totally ramified;
* `finite_ramified_places`: only finitely many finite places of `F` ramify in `L / F`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section ClassFieldChar

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- **Global cyclic class-field character**: for a prime-degree Galois extension `L / F` of
totally real number fields, there is an open-kernel idele character `η : (New.𝔸f F)ˣ →* ℂˣ` of
order dividing `p`, trivial on principal ideles, whose local kernel at every finite place `u`
and every `w` above `u` is `(localNormAt hw).range`. -/
theorem exists_classFieldChar [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p) :
    ∃ η : (New.𝔸f F)ˣ →* ℂˣ,
      IsOpen (η.ker : Set (New.𝔸f F)ˣ) ∧
      (∀ a : (New.𝔸f F)ˣ, η a ^ p = 1) ∧
      (∀ z : Fˣ, η (New.principalIdele z) = 1) ∧
      (∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u) (z : (New.LocField u)ˣ),
        η (New.locIdele u z) = 1 ↔ z ∈ (localNormAt hw).range) := by
  have hcard : Nat.card Gal(L/F) = p := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic Gal(L/F) := isCyclic_of_prime_card hcard
  algebraize [New.Ω.fieldEmb L, (New.Ω.fieldEmb L).comp (algebraMap F L)]
  obtain ⟨χ, hχ⟩ := New.exists_isProGalois_ker_of_isCyclic (K := F) (L := L) hcyc
  let η : (New.𝔸f F)ˣ →* ℂˣ :=
    New.QZ.expUnit.comp ((New.QZChar.abelianLift χ).comp (New.artinMap Gal(New.Ω/F)))
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · have hker : η.ker = ((New.QZChar.abelianLift χ).comp (New.artinMap Gal(New.Ω/F))).ker := by
      ext a
      exact New.QZ.expUnit_eq_one_iff
    rw [hker]
    exact New.QZChar.continuous_iff_forall_isOpen_ker_comp.mp New.continuous_artinMap χ
  · intro a
    have hidx : (New.QZChar.ker χ).index = p := by
      rw [(New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω/F)) (L := L)
        (V := New.QZChar.ker χ)).2, hdeg]
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/F) a)
    have hpow_ker : g ^ p ∈ New.QZChar.ker χ := hidx ▸ (New.QZChar.ker χ).pow_index_mem g
    have hpow_ab : (New.QZChar.abelianLift χ (New.artinMap Gal(New.Ω/F) a)) ^ p = 1 := by
      rw [← hg, ← map_pow, ← QuotientGroup.mk_pow, New.QZChar.abelianLift_mk,
        ← New.QZChar.toHom_apply]
      exact hpow_ker
    change New.QZ.expUnit (New.QZChar.abelianLift χ (New.artinMap Gal(New.Ω/F) a)) ^ p = 1
    rw [← map_pow, hpow_ab, map_one]
  · intro z
    have hconj : ∀ c : Gal(New.Ω/F), New.IsComplexConj c → χ.val c = 0 := by
      rintro c ⟨j, hj⟩
      have hfix : c ∈ New.QZChar.ker χ := by
        rw [(New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω/F)) (L := L)
          (V := New.QZChar.ker χ)).1, mem_fixingSubgroup_iff]
        rintro _ ⟨y, rfl⟩
        apply j.injective
        rw [hj]
        have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal
          (j.comp (algebraMap L New.Ω))
        simpa [NumberField.ComplexEmbedding.IsReal] using congrFun (congrArg DFunLike.coe hreal) y
      exact Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hfix)
    have hz := New.abelianLift_artinMap_principalIdele_eq_one χ z hconj
    change New.QZ.expUnit
      (New.QZChar.abelianLift χ (New.artinMap Gal(New.Ω/F) (New.principalIdele z))) = 1
    rw [hz, map_one]
  · intro u w hw z
    subst hw
    let A : New.ClosurePlace := New.placeOver w
    have hA1 : A.comap (1 : New.Ω →+* New.Ω) = A := by ext; rfl
    have hwA : New.IsPlaceOver A w := w.isPlaceOver_placeOver
    have huA : New.IsPlaceOver (A.comap (1 : New.Ω →+* New.Ω)) (w.below F) :=
      hA1 ▸ hwA.isPlaceOver_below (K := F)
    have hcompat := hwA.isNormCompatible (k := F) (New.QZChar.ker χ).subtype 1
      (fun g x ↦ by simp [Subgroup.smul_def])
      (fun x ↦ by simp [IsScalarTower.algebraMap_apply F L New.Ω])
    have heq : η (New.locIdele (w.below F) z) = 1 ↔
        New.QZChar.abelianLift
          (New.QZChar.comap (New.subgroupIncl (New.decompGroup Gal(New.Ω/F) (A.comap 1))) χ)
          (New.localArtin Gal(New.Ω/F) (A.comap 1) (w.below F) z) = 1 := by
      change New.QZ.expUnit (New.QZChar.abelianLift χ
        (New.artinMap Gal(New.Ω/F) (New.locIdele (w.below F) z))) = 1 ↔ _
      rw [New.QZ.expUnit_eq_one_iff, New.artinMap_locIdele, huA.abelianLift_artinAt]
    rw [heq]
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := hcompat.exists_localNorm_eq
        (χ := New.QZChar.comap (New.subgroupIncl (New.decompGroup Gal(New.Ω/F) (A.comap 1))) χ)
        (x := z)
        (fun g' ↦ by
          change χ.val g'.val = 0 ↔ ∃ g : New.decompGroup (New.QZChar.ker χ) A, g.val.val = g'.val
          have hmem : χ.val g'.val = 0 ↔ g'.val ∈ New.QZChar.ker χ := by
            change _ ↔ New.QZChar.toHom χ g'.val = 1
            rw [New.QZChar.toHom_apply]
            exact ⟨fun h ↦ by rw [h, ofAdd_zero], fun h ↦ Multiplicative.ofAdd.injective h⟩
          rw [hmem]
          refine ⟨fun hg' ↦ ⟨⟨⟨g'.val, hg'⟩,
            New.mem_decompGroup_iff.mpr fun x ↦ New.mem_decompGroup_iff.mp g'.prop x⟩, rfl⟩,
            fun ⟨g, hg⟩ ↦ ?_⟩
          rw [← hg]; exact g.val.prop)
        hz
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin (New.QZChar.ker χ) A w y)
      have hnorm : New.localArtin Gal(New.Ω/F) (A.comap 1) (w.below F) (localNormAt rfl y) = _ :=
        hcompat.localArtin_localNorm hg.symm
      rw [hnorm, New.QZChar.abelianLift_mk]
      change New.QZChar.toHom χ g.val.val = 1
      exact g.val.prop

/-- **Norm-unit congruence level at a totally ramified place `v`**: for prime-degree cyclic `L / F`
totally ramified at `v` (`w_v` unique above `v`, `w_v.q = v.q`), an open-kernel character `ω`, and
`r_v > 0`, there exist `r_w, r' > 0` with `r_v ≤ r'` such that `U₂ = N(1 + w_v^{r_w})` lies in
`1 + v^{r_v} 𝓞_v`, kills `ω ∘ locIdele v`, and contains `1 + v^{r'} 𝓞_v`. -/
theorem exists_norm_unitCong_level {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    {v : New.FinPlace F} {w_v : New.FinPlace L}
    (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (ω : (New.𝔸f F)ˣ →* ℂˣ) (hω_open : IsOpen (ω.ker : Set (New.𝔸f F)ˣ))
    (r_v : ℕ) (hr_v : 0 < r_v) :
    ∃ (r_w r' : ℕ) (hr_w : 0 < r_w) (_ : 0 < r'),
      r_v ≤ r' ∧
      (∀ u ∈ (locUnitCong w_v r_w hr_w).map (localNormAt hw_v),
        Valued.v (u : New.LocField v) = 1) ∧
      (∀ u ∈ (locUnitCong w_v r_w hr_w).map (localNormAt hw_v),
        Valued.v ((u : New.LocField v) - 1) ≤ WithZero.exp (-(r_v : ℤ))) ∧
      (∀ u ∈ locUnitCong w_v r_w hr_w,
        ω (New.locIdele v (localNormAt hw_v u)) = 1) ∧
      (∀ z : New.LocField v, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
        ∃ u : (New.LocField v)ˣ, u ∈ (locUnitCong w_v r_w hr_w).map (localNormAt hw_v) ∧
          (u : New.LocField v) = z) := by
  have _ := hp
  have _ := hdeg
  have _ := hσ_ord
  have hball_open (r : ℕ) :
      IsOpen {z : New.LocField v | Valued.v (z - 1) ≤ WithZero.exp (-(r : ℤ))} := by
    have hset : {z : New.LocField v | Valued.v (z - 1) ≤ WithZero.exp (-(r : ℤ))} =
        (fun z : New.LocField v ↦ z - 1) ⁻¹'
          {x : New.LocField v | Valued.v x < WithZero.exp (-(r : ℤ) + 1)} := by
      ext z
      change Valued.v (z - 1) ≤ WithZero.exp (-(r : ℤ)) ↔
        Valued.v (z - 1) < WithZero.exp (-(r : ℤ) + 1)
      rcases eq_or_ne (Valued.v (z - 1)) 0 with h0 | hne
      · simp [h0]
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne
        rw [← hk, show (k : WithZero (Multiplicative ℤ)) =
            WithZero.exp (Multiplicative.toAdd k) from rfl,
          WithZero.exp_le_exp, WithZero.exp_lt_exp]
        exact Int.lt_add_one_iff.symm
    rw [hset]
    exact (New.isOpen_v_lt v _).preimage (continuous_sub_right 1)
  have hloc_cont : Continuous (New.locIdele v) := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · simp only [Function.comp_def, New.locIdele]
      exact continuous_const.add
        ((New.continuous_singleAdele v).comp (Units.continuous_val.sub continuous_const))
    · simp only [← map_inv, New.locIdele]
      exact continuous_const.add
        ((New.continuous_singleAdele v).comp
          ((Units.continuous_val.comp continuous_inv).sub continuous_const))
  let V : Set (New.LocField v)ˣ :=
    {z | Valued.v (z.val - 1) ≤ WithZero.exp (-(r_v : ℤ))} ∩
      (New.locIdele v) ⁻¹' (ω.ker : Set (New.𝔸f F)ˣ)
  have hV_open : IsOpen V :=
    ((hball_open r_v).preimage Units.continuous_val).inter (hω_open.preimage hloc_cont)
  have hV_one : (1 : (New.LocField v)ˣ) ∈ V := by simp [V]
  obtain ⟨r_w, hr_w, hsub_w⟩ := exists_locUnitCong_le_of_isOpen w_v
    (hV_open.preimage (continuous_localNormAt hw_v)) (by simpa using hV_one)
  have hU₂_open : IsOpen (((locUnitCong w_v r_w hr_w).map (localNormAt hw_v) :
      Subgroup (New.LocField v)ˣ) : Set (New.LocField v)ˣ) :=
    isOpen_map_localNormAt_locUnitCong hw_v hw_v_q hw_v_uniq hr_w
  obtain ⟨r₀, hr₀, hsub_v⟩ := exists_locUnitCong_le_of_isOpen v hU₂_open (one_mem _)
  refine ⟨r_w, max r_v r₀, hr_w, lt_of_lt_of_le hr_v (le_max_left _ _), le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨y, hy, rfl⟩
    have hy_val : Valued.v ((y : New.LocField w_v) - 1) ≤ WithZero.exp (-(r_w : ℤ)) := hy
    have hlt : WithZero.exp (-(r_w : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hy1 : Valued.v (y : New.LocField w_v) = 1 := by
      have h : (y : New.LocField w_v) = 1 + ((y : New.LocField w_v) - 1) := by ring
      rw [h, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hy_val.trans_lt hlt), map_one]
    exact (valued_localNormAt_eq hw_v hw_v_q y).trans hy1
  · rintro u ⟨y, hy, rfl⟩
    exact (hsub_w hy).1
  · intro u hu
    exact (hsub_w hu).2
  · intro z hz
    have hle : -(↑(max r_v r₀) : ℤ) ≤ -(r₀ : ℤ) := by omega
    have hz₀ : Valued.v (z - 1) ≤ WithZero.exp (-(r₀ : ℤ)) :=
      hz.trans (WithZero.exp_le_exp.mpr hle)
    have hlt : WithZero.exp (-(r₀ : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hz1 : Valued.v z = 1 := by
      have h : z = 1 + (z - 1) := by ring
      rw [h, Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hz₀.trans_lt hlt), map_one]
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz1
    exact ⟨Units.mk0 z hz_ne, hsub_v hz₀, rfl⟩

/-- **Prime-degree Galois place trichotomy**: every finite place `u` of `F` is either split
(`≥ 2` places above, all with `w.q = u.q` and `e = 1`), inert (all places above have `w.q = u.q ^ p`
and `e = 1`), or totally ramified (unique place `w` above with `w.q = u.q` and `e = p`). -/
theorem prime_galois_place_trichotomy {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (u : New.FinPlace F) :
    ((∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) ∧
      ∀ w : New.FinPlace L, w.below F = u → w.q = u.q ∧ w.asIdeal.ramificationIdx (𝓞 F) = 1) ∨
    (∀ w : New.FinPlace L, w.below F = u → w.q = u.q ^ p ∧ w.asIdeal.ramificationIdx (𝓞 F) = 1) ∨
    (∃ w : New.FinPlace L, w.below F = u ∧ w.q = u.q ∧ w.asIdeal.ramificationIdx (𝓞 F) = p ∧
      ∀ w' : New.FinPlace L, w'.below F = u → w' = w) := by
  obtain ⟨w₀, hw₀⟩ := New.FinPlace.comap_surjective (algebraMap F L) u
  let S : Set (New.FinPlace L) := {w | w.below F = u}
  have hefg (w : New.FinPlace L) (hw : w.below F = u) :
      S.ncard * (w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F)) = p := by
    have h := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
    rwa [hw, hdeg] at h
  have hS_eq := hefg w₀ hw₀
  have hS_dvd : S.ncard ∣ p := ⟨_, hS_eq.symm⟩
  have hq_eq (w : New.FinPlace L) (hw : w.below F = u) :
      w.q = u.q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
    rw [New.FinPlace.q, New.FinPlace.q, ← hw]
    exact ((w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal).symm
  rcases hp.eq_one_or_self_of_dvd _ hS_dvd with h1 | hp_card
  · have huniq : ∀ w : New.FinPlace L, w.below F = u → w = w₀ := by
      obtain ⟨w, hwS⟩ := Set.ncard_eq_one.mp h1
      intro w' hw'
      have h1' : w' ∈ S := hw'
      have h0' : w₀ ∈ S := hw₀
      rw [hwS, Set.mem_singleton_iff] at h1' h0'
      exact h1'.trans h0'.symm
    have hef : w₀.asIdeal.ramificationIdx (𝓞 F) * w₀.asIdeal.inertiaDeg (𝓞 F) = p := by
      simpa [h1] using hS_eq
    rcases hp.eq_one_or_self_of_dvd _ ⟨_, hef.symm⟩ with he1 | hep
    · have hf : w₀.asIdeal.inertiaDeg (𝓞 F) = p := by simpa [he1] using hef
      refine Or.inr (Or.inl fun w hw ↦ ?_)
      have hww₀ : w = w₀ := huniq w hw
      subst hww₀
      exact ⟨by rw [hq_eq w hw, hf], he1⟩
    · have hf : w₀.asIdeal.inertiaDeg (𝓞 F) = 1 := by
        rw [hep] at hef
        exact mul_left_cancel₀ hp.ne_zero (hef.trans (mul_one p).symm)
      refine Or.inr (Or.inr ⟨w₀, hw₀, ?_, hep, huniq⟩)
      rw [hq_eq w₀ hw₀, hf, pow_one]
  · refine Or.inl ⟨?_, fun w hw ↦ ?_⟩
    · by_contra! hsub
      have hle : S.ncard ≤ 1 := by
        rcases S.eq_empty_or_nonempty with h_empty | ⟨w₁, hw₁⟩
        · simp [h_empty]
        · have hsub_sing : S ⊆ {w₁} := fun w₂ hw₂ ↦ by
            by_contra hne
            exact hsub w₁ w₂ (Ne.symm hne) hw₁ hw₂
          calc S.ncard ≤ ({w₁} : Set (New.FinPlace L)).ncard :=
              Set.ncard_le_ncard hsub_sing (Set.finite_singleton w₁)
            _ = 1 := Set.ncard_singleton w₁
      have := hp.two_le
      omega
    · have h := hefg w hw
      rw [hp_card] at h
      have hef : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1 :=
        mul_left_cancel₀ hp.ne_zero (h.trans (mul_one p).symm)
      rw [mul_eq_one] at hef
      exact ⟨by rw [hq_eq w hw, hef.2, pow_one], hef.1⟩

/-- Only finitely many finite places of `F` ramify in a finite extension `L / F`. -/
theorem finite_ramified_places :
    {u : New.FinPlace F |
      ∃ w : New.FinPlace L, w.below F = u ∧ 1 < w.asIdeal.ramificationIdx (𝓞 F)}.Finite := by
  let : Algebra (FractionRing (𝓞 F)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  have hdiff : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hfin : {w : New.FinPlace L | w.asIdeal ∣ differentIdeal (𝓞 F) (𝓞 L)}.Finite :=
    Ideal.finite_factors hdiff
  refine (hfin.image (New.FinPlace.below F)).subset ?_
  rintro u ⟨w, rfl, hram⟩
  refine ⟨w, ?_, rfl⟩
  have hdvd_map : w.asIdeal ^ w.asIdeal.ramificationIdx (𝓞 F) ∣
      (w.below F).asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      _ _ (Ideal.map_ne_bot_of_ne_bot (w.below F).ne_bot)]
    exact pow_multiplicity_dvd _ _
  have hdvd_diff := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L w.asIdeal (w.below F).ne_bot hdvd_map
  exact dvd_trans (dvd_pow_self _ (by omega)) hdvd_diff

end ClassFieldChar

end Lib.HilbertGalois.BaseChange
