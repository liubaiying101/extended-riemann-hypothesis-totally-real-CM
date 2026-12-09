module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.TotallyRealQuadHelpers
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Helper lemmas for `SplitPrimeBiquadraticDischarge`

Local unit-character index descent, tower residue-degree compatibility, and Galois-group
restriction equivalence used by `SplitPrimeBiquadraticDischarge`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertGalois.BaseChange
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

lemma not_mem_sq_of_not_dvd_different_biquad {F : Type} [Field F] [NumberField F]
    {v : New.FinPlace F} {p : ℕ} (hp : p.Prime) (hndvd : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
    (p : 𝓞 F) ∉ v.asIdeal ^ 2 := fun hsq ↦ hndvd <| by
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  simpa using pow_sub_one_dvd_differentIdeal ℤ v.asIdeal 2 (by simp [hp.ne_zero])
    (by simp [Ideal.map_span, hsq] : v.asIdeal ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)))

lemma below_below_eq {F₀ E L : Type} [Field F₀] [Field E] [Field L]
    [Algebra F₀ E] [Algebra E L] [Algebra F₀ L] [IsScalarTower F₀ E L] (w : New.FinPlace L) :
    (w.below E).below F₀ = w.below F₀ := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
  change (RingOfIntegers.mapRingHom (algebraMap E L))
      ((RingOfIntegers.mapRingHom (algebraMap F₀ E)) x) ∈ w.asIdeal ↔
    (RingOfIntegers.mapRingHom (algebraMap F₀ L)) x ∈ w.asIdeal
  rw [show (RingOfIntegers.mapRingHom (algebraMap E L))
      ((RingOfIntegers.mapRingHom (algebraMap F₀ E)) x) =
      RingOfIntegers.mapRingHom (algebraMap F₀ L) x from
    Subtype.ext (IsScalarTower.algebraMap_apply F₀ E L (x : F₀)).symm]

lemma q_eq_of_tower {F₀ E L : Type} [Field F₀] [NumberField F₀] [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra F₀ E] [Algebra E L] [Algebra F₀ L] [IsScalarTower F₀ E L]
    {w : New.FinPlace L} (hq : w.q = (w.below F₀).q) :
    w.q = (w.below E).q ∧ (w.below E).q = (w.below F₀).q := by
  have : w.asIdeal.LiesOver (w.below E).asIdeal := ⟨rfl⟩
  have : (w.below E).asIdeal.LiesOver (w.below F₀).asIdeal :=
    ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (below_below_eq w).symm⟩
  have hdvd₁ : (w.below E).q ∣ w.q := by
    dsimp only [New.FinPlace.q]
    rw [← (w.below E).asIdeal.absNorm_pow_inertiaDeg w.asIdeal]
    exact dvd_pow_self _ fun h0 ↦
      (New.FinPlace.one_lt_q w).ne'
        (by dsimp only [New.FinPlace.q]; rw [← (w.below E).asIdeal.absNorm_pow_inertiaDeg w.asIdeal, h0, pow_zero])
  have hdvd₂ : (w.below F₀).q ∣ (w.below E).q := by
    dsimp only [New.FinPlace.q]
    rw [← (w.below F₀).asIdeal.absNorm_pow_inertiaDeg (w.below E).asIdeal]
    exact dvd_pow_self _ fun h0 ↦
      (New.FinPlace.one_lt_q (w.below E)).ne'
        (by dsimp only [New.FinPlace.q]; rw [← (w.below F₀).asIdeal.absNorm_pow_inertiaDeg (w.below E).asIdeal, h0, pow_zero])
  have hle₁ := Nat.le_of_dvd (New.FinPlace.q_pos w) hdvd₁
  have hle₂ := Nat.le_of_dvd (New.FinPlace.q_pos (w.below E)) hdvd₂
  exact ⟨by omega, by omega⟩

def restrictScalarsEquiv (E L : Type) [Field E] [Field L] [Algebra E L]
    [Algebra E New.Ω] [Algebra L New.Ω] [IsScalarTower E L New.Ω] :
    Gal(New.Ω/L) ≃* (AlgEquiv.restrictScalarsHom E : Gal(New.Ω/L) →* Gal(New.Ω/E)).range where
  toFun g := ⟨g.restrictScalars E, g, rfl⟩
  invFun g :=
    { toRingEquiv := g.1.toRingEquiv
      commutes' := fun x ↦ by
        obtain ⟨h, hh⟩ := g.2
        change g.1 (algebraMap L New.Ω x) = _
        rw [← hh]
        exact h.commutes x }
  left_inv _ := AlgEquiv.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)

lemma localUnitChar_isOpen_ker {F : Type} [Field F] [NumberField F]
    (u : New.FinPlace F) {ω : (New.𝔸f F)ˣ →* ℂˣ} (hω : IsOpen (ω.ker : Set (New.𝔸f F)ˣ)) :
    IsOpen ((localUnitChar ω u).ker : Set (New.LocInt u)ˣ) := by
  have h1 : Continuous (New.locIdele u) := Units.continuous_iff.mpr
    ⟨continuous_const.add ((New.continuous_singleAdele u).comp (Units.continuous_val.sub continuous_const)),
     continuous_const.add ((New.continuous_singleAdele u).comp (Units.continuous_coe_inv.sub continuous_const))⟩
  have h2 : Continuous (Units.map (New.LocInt u).subtype.toMonoidHom) :=
    Units.continuous_iff.mpr
      ⟨continuous_subtypeVal.comp Units.continuous_val,
       continuous_subtypeVal.comp (Units.continuous_val.comp continuous_inv)⟩
  exact hω.preimage (h1.comp h2)

lemma localUnitChar_ker_finiteIndex {F : Type} [Field F] [NumberField F]
    (u : New.FinPlace F) (χ : (New.LocInt u)ˣ →* ℂˣ)
    (hχ_open : IsOpen (χ.ker : Set (New.LocInt u)ˣ)) :
    Finite ((New.LocInt u)ˣ ⧸ χ.ker) := by
  let : CompactSpace (New.LocInt u) := New.compactSpace_LocInt u
  have h_comp : IsCompact (Set.univ : Set (New.LocInt u)ˣ) := by
    rw [← Set.preimage_univ (f := Units.embedProduct (New.LocInt u))]
    exact Units.isClosedEmbedding_embedProduct.isCompact_preimage isCompact_univ
  have : CompactSpace (New.LocInt u)ˣ := ⟨h_comp⟩
  have : DiscreteTopology ((New.LocInt u)ˣ ⧸ χ.ker) := QuotientGroup.discreteTopology hχ_open
  exact finite_of_compact_of_discrete

private lemma v_coe_locInt_unit {F : Type} [Field F] [NumberField F]
    (v : New.FinPlace F) (y : (New.LocInt v)ˣ) :
    Valued.v (Units.map (New.LocInt v).subtype.toMonoidHom y).val = 1 := by
  refine le_antisymm (New.mem_LocInt.mp y.val.prop) (not_lt.mp fun hlt ↦ ?_)
  have hmul : (y.val : New.LocField v) * ((y⁻¹).val : New.LocField v) = 1 :=
    congrArg Subtype.val (congrArg Units.val (mul_inv_cancel y))
  have hlt1 : Valued.v (1 : New.LocField v) < 1 := by
    rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt (New.mem_LocInt.mp (y⁻¹).val.prop)
  simp at hlt1

private lemma adeleNorm_locIdele_of_below {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] {u : New.FinPlace E} {w : New.FinPlace L}
    (hw : w.below E = u) (z : (New.LocField w)ˣ) :
    Units.map (New.adeleNorm E L) (New.locIdele w z) = New.locIdele u (localNormAt hw z) := by
  subst hw; exact New.adeleNorm_locIdele w z

lemma localUnitChar_pullback_index_lt {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L]
    (u : New.FinPlace E) {w_u : New.FinPlace L} (hw_u : w_u.below E = u) (hw_u_q : w_u.q = u.q)
    {ω : (New.𝔸f E)ˣ →* ℂˣ} (hω_open : IsOpen (ω.ker : Set (New.𝔸f E)ˣ))
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ (localUnitChar ω u).ker.index)
    (H : Subgroup (New.LocField u)ˣ) (hnorm_eq : (localNormAt hw_u).range = H)
    (hH_pow : ∀ z : (New.LocInt u)ˣ, Units.map (New.LocInt u).subtype.toMonoidHom z ∈ H →
      localUnitChar ω u z ^ ((localUnitChar ω u).ker.index / p) = 1) :
    (localUnitChar (ω.comp (Units.map (New.adeleNorm E L))) w_u).ker.index <
      (localUnitChar ω u).ker.index := by
  let χ := localUnitChar ω u; let χ_L := localUnitChar (ω.comp (Units.map (New.adeleNorm E L))) w_u
  let m := χ.ker.index
  have hχ_open := localUnitChar_isOpen_ker u hω_open
  have : Finite ((New.LocInt u)ˣ ⧸ χ.ker) := localUnitChar_ker_finiteIndex u χ hχ_open
  have : Finite χ.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange χ).toEquiv
  have hm_pos : 0 < m := by dsimp only [m]; rw [Subgroup.index_ker]; exact Nat.card_pos
  have hcard_G : Nat.card χ.range = m := (Subgroup.index_ker χ).symm
  let K₀ : Subgroup χ.range := (powMonoidHom (m / p)).ker
  have hK₀_idx : K₀.index = p := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := χ.range)
    have hrange : (powMonoidHom (m / p) : χ.range →* χ.range).range = Subgroup.zpowers (g ^ (m / p)) := by
      ext z; refine ⟨?_, ?_⟩
      · rintro ⟨w, rfl⟩; obtain ⟨k, rfl⟩ := hg w
        exact ⟨k, by simp only [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨g ^ k, by simp only [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
    rw [Subgroup.index_ker, hrange, Nat.card_zpowers, orderOf_pow, orderOf_eq_card_of_forall_mem_zpowers hg, hcard_G]
    have hm_dvd : m / p ∣ m := Nat.div_dvd_of_dvd hp_dvd
    have hm_div_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm_pos hp_dvd) hp.pos
    rw [Nat.gcd_eq_right hm_dvd, show m = p * (m / p) from (Nat.mul_div_cancel' hp_dvd).symm,
      Nat.mul_div_right _ hp.pos, Nat.mul_div_left p hm_div_pos]
  have hcard_K₀ : Nat.card K₀ = m / p := by
    have hmul := K₀.card_mul_index
    rw [hK₀_idx, hcard_G] at hmul
    exact Nat.mul_right_cancel hp.pos (hmul.trans (by rw [← mul_comm p, Nat.mul_div_cancel' hp_dvd]))
  have hle : χ_L.range ≤ K₀.map χ.range.subtype := by
    rintro _ ⟨y, rfl⟩
    let y' := Units.map (New.LocInt w_u).subtype.toMonoidHom y
    have hy'_val : Valued.v y'.val = 1 := v_coe_locInt_unit w_u y
    have hz'_val : Valued.v (localNormAt hw_u y').val = 1 := by
      rw [v_localNormAt_pow hw_u (by rw [hw_u_q, pow_one]) y', hy'_val, one_pow]
    let z : (New.LocInt u)ˣ :=
      ⟨⟨(localNormAt hw_u y').val, New.mem_LocInt.mpr hz'_val.le⟩,
       ⟨((localNormAt hw_u y')⁻¹).val, New.mem_LocInt.mpr (by rw [Units.val_inv_eq_inv_val, map_inv₀, hz'_val, inv_one])⟩,
       Subtype.ext (congrArg Units.val (mul_inv_cancel _)),
       Subtype.ext (congrArg Units.val (inv_mul_cancel _))⟩
    have hz_eq : Units.map (New.LocInt u).subtype.toMonoidHom z = localNormAt hw_u y' :=
      Units.ext rfl
    have hzH : Units.map (New.LocInt u).subtype.toMonoidHom z ∈ H :=
      hz_eq ▸ (hnorm_eq ▸ ⟨y', rfl⟩)
    have hval : χ_L y = χ z := by
      change ω (Units.map (New.adeleNorm E L) (New.locIdele w_u y')) = ω (New.locIdele u (Units.map _ z))
      rw [adeleNorm_locIdele_of_below hw_u y', hz_eq]
    refine ⟨⟨χ z, ⟨z, rfl⟩⟩, ?_, hval.symm⟩
    change (⟨χ z, ⟨z, rfl⟩⟩ : χ.range) ^ (m / p) = 1
    exact Subtype.ext (hH_pow z hzH)
  have : Finite (K₀.map χ.range.subtype) :=
    Finite.of_equiv _ (Subgroup.equivMapOfInjective _ χ.range.subtype χ.range.subtype_injective).toEquiv
  have h_le_card : Nat.card χ_L.range ≤ Nat.card (K₀.map χ.range.subtype : Subgroup ℂˣ) :=
    Subgroup.card_le_of_le hle
  have h_map_card : Nat.card (K₀.map χ.range.subtype : Subgroup ℂˣ) = Nat.card K₀ :=
    Nat.card_congr (Subgroup.equivMapOfInjective _ χ.range.subtype χ.range.subtype_injective).toEquiv.symm
  rw [Subgroup.index_ker χ_L]
  calc Nat.card χ_L.range
      ≤ Nat.card K₀ := h_map_card ▸ h_le_card
    _ = m / p := hcard_K₀
    _ < m := Nat.div_lt_self hm_pos hp.one_lt

end Lib.HilbertGalois.Carayol
