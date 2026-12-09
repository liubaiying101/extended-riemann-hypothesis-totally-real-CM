module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units

/-!
# Compact-subgroup reduced norms and finite projective stabilizers on definite `D`

Round-3 skeleton split from `DefiniteWeightInner.lean`:
* `finIdeleNorm_adelicNrd_eq_one_of_mem_compact`: `|nrd u|_f = 1` for every `u` in a compact
  subgroup `K ≤ D.QuatAdelic`.
* `finite_cosetStab_quot`: finiteness of `Γ_g / (Γ_g ∩ Z_K)` for definite `D` and compact open `K`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private lemma continuous_adelicNrd (D : QuatAlg F) : Continuous D.adelicNrd := by
  let := isTopologicalRing_adelicRing D
  have ⟨h0, h1, h2, h3⟩ := continuous_iff_quat.mp (continuous_id : Continuous (id : D.AdelicRing → _))
  have hnrd : Continuous (quatNrd (R := New.𝔸f F)
      (a := algebraMap F (New.𝔸f F) D.a) (b := algebraMap F (New.𝔸f F) D.b)) := by
    have heq : (quatNrd (R := New.𝔸f F)
        (a := algebraMap F (New.𝔸f F) D.a) (b := algebraMap F (New.𝔸f F) D.b) : D.AdelicRing → _) =
        fun x ↦ x.re * x.re - algebraMap F (New.𝔸f F) D.a * (x.imI * x.imI) -
          algebraMap F (New.𝔸f F) D.b * (x.imJ * x.imJ) +
          (algebraMap F (New.𝔸f F) D.a * algebraMap F (New.𝔸f F) D.b) * (x.imK * x.imK) := by
      ext1 x
      change (x * star x).re = _
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      ring
    rw [heq]; fun_prop
  exact hnrd.units_map

omit [IsTotallyReal F] in
private lemma adelicNrd_mem_idelesUnitOff_of_mem_compact (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {u : D.QuatAdelic} (hu : u ∈ K) :
    D.adelicNrd u ∈ New.idelesUnitOff (∅ : Set (New.FinPlace F)) := by
  let U := New.idelesUnitOff (∅ : Set (New.FinPlace F))
  have : DiscreteTopology ((New.𝔸f F)ˣ ⧸ U) :=
    QuotientGroup.discreteTopology (New.isOpen_idelesUnitOff (K := F) (S := ∅))
  let qmk : (New.𝔸f F)ˣ → (New.𝔸f F)ˣ ⧸ U := QuotientGroup.mk
  have hfin : (qmk '' (D.adelicNrd '' (K : Set D.QuatAdelic))).Finite :=
    ((hcpt.image (continuous_adelicNrd D)).image QuotientGroup.continuous_mk).finite_of_discrete
  let _ : Finite (qmk '' (D.adelicNrd '' (K : Set D.QuatAdelic))) := hfin.to_subtype
  let f : ℕ → qmk '' (D.adelicNrd '' (K : Set D.QuatAdelic)) := fun n ↦
    ⟨qmk (D.adelicNrd (u ^ n)), D.adelicNrd (u ^ n), ⟨u ^ n, K.pow_mem hu n, rfl⟩, rfl⟩
  obtain ⟨m, n, hne, hmn⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpow : ∃ k : ℕ, 0 < k ∧ D.adelicNrd u ^ k ∈ U := by
    have hstep {a b : ℕ} (hab : a < b)
        (h : qmk (D.adelicNrd (u ^ a)) = qmk (D.adelicNrd (u ^ b))) :
        ∃ k : ℕ, 0 < k ∧ D.adelicNrd u ^ k ∈ U := by
      refine ⟨b - a, Nat.sub_pos_of_lt hab, (QuotientGroup.eq_one_iff _).mp ?_⟩
      have h1 : (qmk (D.adelicNrd u)) ^ a = (qmk (D.adelicNrd u)) ^ b := by
        simpa only [qmk, map_pow, QuotientGroup.mk_pow] using h
      have h2 : (qmk (D.adelicNrd u)) ^ a * (qmk (D.adelicNrd u)) ^ (b - a) =
          (qmk (D.adelicNrd u)) ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one, ← h1]
      simpa only [qmk, QuotientGroup.mk_pow] using mul_left_cancel h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hstep hlt (congrArg Subtype.val hmn)
    · exact hstep hlt (congrArg Subtype.val hmn.symm)
  obtain ⟨k, hk, hmem⟩ := hpow
  rw [New.mem_idelesUnitOff]
  intro v _
  rw [← adicOrd_eq_zero_iff]
  have h0 := adicOrd_eq_zero_iff.mpr (New.mem_idelesUnitOff.mp hmem v (Set.notMem_empty v))
  rw [adicOrd_pow] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

/-- Every element `u` of a compact subgroup `K ≤ D.QuatAdelic` has `finIdeleNorm (D.adelicNrd u) = 1`. -/
theorem finIdeleNorm_adelicNrd_eq_one_of_mem_compact (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {u : D.QuatAdelic} (hu : u ∈ K) :
    finIdeleNorm (D.adelicNrd u) = 1 := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hmem := adelicNrd_mem_idelesUnitOff_of_mem_compact D K hcpt hu
  have h1 : toFractionalIdeal (D.adelicNrd u) = 1 :=
    toFractionalIdeal_eq_one_iff.mpr fun v ↦
      adicOrd_eq_zero_iff.mpr (New.mem_idelesUnitOff.mp hmem v (Set.notMem_empty v))
  simp [finIdeleNorm, h1]

omit [IsTotallyReal F] in
private lemma centerUnitsIn_le_cosetStab (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) : D.centerUnitsIn K ≤ D.cosetStab K g := by
  rintro γ ⟨⟨a, rfl⟩, hK⟩
  refine ⟨D.diagEmb (D.centerUnitsHom a), hK, Units.ext ?_⟩
  change g.val * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * g.inv =
      (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing)
  have hcoe : (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
      algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) := by
    ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
  rw [hcoe, ← Algebra.commutes, mul_assoc, Units.val_inv, mul_one]

omit [IsTotallyReal F] in
private lemma finite_ringOfIntegers_units_quot_sq_of_finiteIndex (U : Subgroup (𝓞 F)ˣ)
    [U.FiniteIndex] : Finite ((𝓞 F)ˣ ⧸ U.map (powMonoidHom 2)) := by
  let m : ℕ := U.index
  have hm : m ≠ 0 := U.index_ne_zero
  let n : ℕ := 2 * m
  have hn : n ≠ 0 := mul_ne_zero two_ne_zero hm
  have _ : NeZero n := ⟨hn⟩
  have _ : Fintype ((𝓞 F)ˣ ⧸ U) := Fintype.ofFinite _
  have hpow_mem (x : (𝓞 F)ˣ) : x ^ n ∈ U.map (powMonoidHom 2) := by
    have hxm : x ^ m ∈ U := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow,
        show m = Fintype.card ((𝓞 F)ˣ ⧸ U) from Fintype.card_eq_nat_card.symm]
      exact pow_card_eq_one
    exact ⟨x ^ m, hxm, by dsimp [powMonoidHom]; rw [← pow_mul, mul_comm]⟩
  let φ : NumberField.Units.torsion F × (Fin (NumberField.Units.rank F) → Fin n) →
      (𝓞 F)ˣ ⧸ U.map (powMonoidHom 2) := fun p ↦
    QuotientGroup.mk ((p.1 : (𝓞 F)ˣ) * ∏ j, NumberField.Units.fundSystem F j ^ (p.2 j : ℕ))
  refine Finite.of_surjective φ fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨⟨ζ, k⟩, hx, _⟩ := NumberField.Units.exist_unique_eq_mul_prod F x
  let f : Fin (NumberField.Units.rank F) → Fin n := fun j ↦
    ⟨(k j % (n : ℤ)).toNat, by
      have h1 : 0 ≤ k j % (n : ℤ) := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hn)
      have h2 : k j % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      omega⟩
  refine ⟨(ζ, f), ?_⟩
  rw [eq_comm, QuotientGroup.eq]
  have hdiff : x⁻¹ * ((ζ : (𝓞 F)ˣ) * ∏ j, NumberField.Units.fundSystem F j ^ (f j : ℕ)) =
      ((∏ j, NumberField.Units.fundSystem F j ^ (k j / (n : ℤ))) ^ n)⁻¹ := by
    have hf_coe (j : Fin (NumberField.Units.rank F)) : ((f j : ℕ) : ℤ) = k j % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hn))
    have hprod_eq : (∏ j, NumberField.Units.fundSystem F j ^ (k j))⁻¹ *
        (∏ j, NumberField.Units.fundSystem F j ^ (f j : ℕ)) =
        (∏ j, NumberField.Units.fundSystem F j ^ (k j / (n : ℤ))) ^ (-n : ℤ) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_mul, hf_coe j]
      congr 1
      have hdiv := Int.mul_ediv_add_emod (k j) (n : ℤ)
      linarith
    calc x⁻¹ * ((ζ : (𝓞 F)ˣ) * ∏ j, NumberField.Units.fundSystem F j ^ (f j : ℕ))
        = (∏ j, NumberField.Units.fundSystem F j ^ (k j))⁻¹ * (ζ : (𝓞 F)ˣ)⁻¹ *
            ((ζ : (𝓞 F)ˣ) * ∏ j, NumberField.Units.fundSystem F j ^ (f j : ℕ)) := by
          rw [hx, mul_inv_rev]
      _ = (∏ j, NumberField.Units.fundSystem F j ^ (k j))⁻¹ *
            (∏ j, NumberField.Units.fundSystem F j ^ (f j : ℕ)) := by simp [mul_assoc]
      _ = (∏ j, NumberField.Units.fundSystem F j ^ (k j / (n : ℤ))) ^ (-n : ℤ) := hprod_eq
      _ = ((∏ j, NumberField.Units.fundSystem F j ^ (k j / (n : ℤ))) ^ n)⁻¹ := by
          rw [zpow_neg, zpow_natCast]
  rw [hdiff]
  exact Subgroup.inv_mem _ (hpow_mem _)

omit [IsTotallyReal F] in
private lemma finiteIndex_centerUnits_comap (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) :
    (((K.comap (Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom)).comap
      New.principalIdele).comap (Units.map (algebraMap (𝓞 F) F).toMonoidHom)).FiniteIndex := by
  let _ := isTopologicalRing_adelicRing D
  let i : (New.𝔸f F)ˣ →* D.QuatAdelic :=
    Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom
  have hi_cont : Continuous i := by
    have ha : Continuous (algebraMap (New.𝔸f F) D.AdelicRing) := by
      refine continuous_iff_quat.mpr ⟨?_, ?_, ?_, ?_⟩
      · change Continuous (id : New.𝔸f F → New.𝔸f F); exact continuous_id
      · change Continuous (fun _ : New.𝔸f F ↦ (0 : New.𝔸f F)); exact continuous_const
      · change Continuous (fun _ : New.𝔸f F ↦ (0 : New.𝔸f F)); exact continuous_const
      · change Continuous (fun _ : New.𝔸f F ↦ (0 : New.𝔸f F)); exact continuous_const
    exact ha.units_map
  let U_off := New.idelesUnitOff (∅ : Set (New.FinPlace F))
  have : CompactSpace U_off := isCompact_iff_compactSpace.mp New.isCompact_idelesUnitOff_empty
  have hfin_off : Finite (U_off ⧸ (K.comap i).subgroupOf U_off) :=
    Subgroup.quotient_finite_of_isOpen _ ((hopen.preimage hi_cont).preimage continuous_subtypeVal)
  have hmem_off (a : (𝓞 F)ˣ) :
      New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a) ∈ U_off := by
    rw [New.mem_idelesUnitOff]
    intro v _
    have hle1 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) ≤ 1 := by
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô a.val) v
    have hle2 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a⁻¹)).val v) ≤ 1 := by
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp (New.coe_mem_Ô (a⁻¹).val) v
    rw [map_inv, map_inv, coe_units_inv_apply, map_inv₀] at hle2
    have hge1 : 1 ≤ Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v) := by
      simpa [mul_inv_cancel₀ (valued_coe_units_apply_ne_zero _ v)] using
        mul_le_mul_of_nonneg_left hle2
          (zero_le : 0 ≤ Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)).val v))
    exact le_antisymm hle1 hge1
  let toOff : (𝓞 F)ˣ →* U_off :=
    { toFun a := ⟨New.principalIdele (Units.map (algebraMap (𝓞 F) F).toMonoidHom a), hmem_off a⟩
      map_one' := Subtype.ext (by simp), map_mul' a b := Subtype.ext (by simp [map_mul]) }
  let U := (((K.comap i).comap New.principalIdele).comap (Units.map (algebraMap (𝓞 F) F).toMonoidHom))
  let f : (𝓞 F)ˣ ⧸ U → U_off ⧸ (K.comap i).subgroupOf U_off :=
    QuotientGroup.map U ((K.comap i).subgroupOf U_off) toOff le_rfl
  have hinj : Function.Injective f := fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun a b hq ↦ by
    have hq' : (QuotientGroup.mk (toOff a) : U_off ⧸ (K.comap i).subgroupOf U_off) =
        QuotientGroup.mk (toOff b) := hq
    rw [QuotientGroup.eq] at hq' ⊢
    simpa [U, Subgroup.mem_subgroupOf, toOff, map_mul, map_inv] using hq') hq
  have _ : Finite ((𝓞 F)ˣ ⧸ U) := Finite.of_injective f hinj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Projective stabilizer `Γ_g / (Γ_g ∩ Z_K)` is finite for definite `D` and compact open `K`. -/
theorem finite_cosetStab_quot (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic) :
    Finite (D.cosetStab K g ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K g)) := by
  classical
  let _ := isTopologicalRing_adelicRing D; let _ := continuousSMul_adelicRing D
  let K_g : Subgroup D.QuatAdelic := K.map (MulAut.conj g).toMonoidHom
  have hconj_cont : Continuous (fun x : D.QuatAdelic ↦ g * x * g⁻¹) := by fun_prop
  have hcpt_Kg : IsCompact (K_g : Set D.QuatAdelic) := by
    have : (K_g : Set D.QuatAdelic) = (fun x ↦ g * x * g⁻¹) '' (K : Set D.QuatAdelic) := by
      ext x; simp [K_g, MulAut.conj_apply]
    rw [this]; exact hcpt.image hconj_cont
  let i : (New.𝔸f F)ˣ →* D.QuatAdelic := Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom
  let U : Subgroup (𝓞 F)ˣ :=
    ((K.comap i).comap New.principalIdele).comap (Units.map (algebraMap (𝓞 F) F).toMonoidHom)
  have _ : U.FiniteIndex := finiteIndex_centerUnits_comap D K hopen
  let U_sq : Subgroup (𝓞 F)ˣ := U.map (powMonoidHom 2)
  have _ : Finite ((𝓞 F)ˣ ⧸ U_sq) := finite_ringOfIntegers_units_quot_sq_of_finiteIndex U
  let _ : Fintype ((𝓞 F)ˣ ⧸ U_sq) := Fintype.ofFinite _
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : ((𝓞 F)ˣ ⧸ U_sq) × InfinitePlace F ↦ realEmb p.2 ((p.1.out : (𝓞 F)ˣ) : F))
  let S_set : Set D.Carrierˣ :=
    {γ | D.diagEmb γ ∈ K_g ∧ ∀ τ : InfinitePlace F, realEmb τ (D.nrd γ.val) ≤ M}
  have hS_fin : S_set.Finite := by
    let U_ad : Set D.AdelicRing := quatHomeo D ⁻¹' (Set.univ.pi fun _ : Fin 4 ↦ (New.Ô F : Set (New.𝔸f F)))
    have hU_ad_nhds : U_ad ∈ nhds (0 : D.AdelicRing) := by
      refine (IsOpen.preimage (quatHomeo D).continuous
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô)).mem_nhds fun k _ ↦ ?_
      have hk0 : quatHomeo D (0 : D.AdelicRing) k = 0 := by fin_cases k <;> rfl
      rw [hk0]; exact zero_mem _
    obtain ⟨N, hN, hN_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F
      (hcpt_Kg.image Units.continuous_val) hU_ad_nhds
    have hN_int (γ : D.Carrierˣ) (hγ : D.diagEmb γ ∈ K_g) :
        IsIntegral ℤ ((N : F) * γ.val.re) ∧ IsIntegral ℤ ((N : F) * γ.val.imI) ∧
        IsIntegral ℤ ((N : F) * γ.val.imJ) ∧ IsIntegral ℤ ((N : F) * γ.val.imK) := by
      have hcoord (k : Fin 4) : quatHomeo D ((N : New.𝔸f F) • (D.diagEmb γ : D.AdelicRing)) k ∈ New.Ô F :=
        hN_mem (D.diagEmb γ : D.AdelicRing) ⟨D.diagEmb γ, hγ, rfl⟩ k trivial
      refine ⟨New.algebraMap_mem_Ô.mp ?_, New.algebraMap_mem_Ô.mp ?_,
        New.algebraMap_mem_Ô.mp ?_, New.algebraMap_mem_Ô.mp ?_⟩
      · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hcoord 0
      · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hcoord 1
      · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hcoord 2
      · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hcoord 3
    let c_τ (τ : InfinitePlace F) : ℝ :=
      min 1 (min (-realEmb τ D.a) (min (-realEmb τ D.b) (realEmb τ D.a * realEmb τ D.b)))
    have hc_pos (τ : InfinitePlace F) : 0 < c_τ τ := by
      have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
      have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
      have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
      exact lt_min zero_lt_one (lt_min (neg_pos.mpr ha) (lt_min (neg_pos.mpr hb) (mul_pos_of_neg_of_neg ha hb)))
    let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty c_τ
    have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun τ _ ↦ hc_pos τ
    let B : ℝ := (N : ℝ) * √(max M 0 / c₀)
    let A₀ : Set F := {y : F | IsIntegral ℤ y ∧ ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B}
    have hA₀_fin : A₀.Finite := NumberField.Embeddings.finite_of_norm_le F ℂ B
    have hbd (γ : D.Carrierˣ) (hγ : ∀ τ : InfinitePlace F, realEmb τ (D.nrd γ.val) ≤ M)
        (x : F) (hx : x = γ.val.re ∨ x = γ.val.imI ∨ x = γ.val.imJ ∨ x = γ.val.imK)
        (φ : F →+* ℂ) : ‖φ ((N : F) * x)‖ ≤ B := by
      let τ := InfinitePlace.mk φ
      have hnorm : ‖φ ((N : F) * x)‖ = (N : ℝ) * |realEmb τ x| := by
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
        congr 1
        rw [show ‖φ x‖ = τ x from rfl, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ),
          Real.norm_eq_abs]; rfl
      have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
      have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
      have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
      have ha' : 0 ≤ -realEmb τ D.a := (neg_pos.mpr ha).le
      have hb' : 0 ≤ -realEmb τ D.b := (neg_pos.mpr hb).le
      have hab' : 0 ≤ realEmb τ D.a * realEmb τ D.b := (mul_pos_of_neg_of_neg ha hb).le
      have hre : realEmb τ (D.nrd γ.val) =
          (realEmb τ γ.val.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ γ.val.imI) ^ 2 +
            (-realEmb τ D.b) * (realEmb τ γ.val.imJ) ^ 2 +
            (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ.val.imK) ^ 2 := by
        simp [QuatAlg.nrd, quatNrd]; ring
      have hc₀_le : c₀ ≤ c_τ τ := Finset.inf'_le c_τ (Finset.mem_univ τ)
      have hsq : c₀ * (realEmb τ x) ^ 2 ≤ max M 0 := by
        have hM := (hγ τ).trans (le_max_left M 0)
        rcases hx with rfl | rfl | rfl | rfl
        · have hc : c₀ ≤ 1 := hc₀_le.trans (min_le_left _ _)
          have h1 : (realEmb τ γ.val.re) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by
            rw [hre]; nlinarith [mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)),
              mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.re)]
        · have hc : c₀ ≤ -realEmb τ D.a := hc₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
          have h1 : (-realEmb τ D.a) * (realEmb τ γ.val.imI) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by
            rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re),
              mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imI)]
        · have hc : c₀ ≤ -realEmb τ D.b :=
            hc₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have h1 : (-realEmb τ D.b) * (realEmb τ γ.val.imJ) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by
            rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re),
              mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imJ)]
        · have hc : c₀ ≤ realEmb τ D.a * realEmb τ D.b :=
            hc₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have h1 : (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ.val.imK) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by
            rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re),
              mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imK)]
      have habs : |realEmb τ x| ≤ √(max M 0 / c₀) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_div_iff₀' hc₀_pos).mpr hsq)
      rw [hnorm]; exact mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg N)
    let embed : D.Carrierˣ → F × F × F × F := fun γ ↦
      ((N : F) * γ.val.re, (N : F) * γ.val.imI, (N : F) * γ.val.imJ, (N : F) * γ.val.imK)
    have hinj : Function.Injective embed := fun γ₁ γ₂ h ↦ by
      have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN
      exact Units.ext (QuaternionAlgebra.ext (mul_left_cancel₀ hNF (congrArg Prod.fst h))
        (mul_left_cancel₀ hNF (congrArg (fun p ↦ p.2.1) h))
        (mul_left_cancel₀ hNF (congrArg (fun p ↦ p.2.2.1) h))
        (mul_left_cancel₀ hNF (congrArg (fun p ↦ p.2.2.2) h)))
    refine Set.Finite.of_finite_image ((hA₀_fin.prod (hA₀_fin.prod (hA₀_fin.prod hA₀_fin))).subset ?_) hinj.injOn
    rintro _ ⟨γ, ⟨hK, hM⟩, rfl⟩
    obtain ⟨hi0, hi1, hi2, hi3⟩ := hN_int γ hK
    exact ⟨⟨hi0, hbd γ hM _ (Or.inl rfl)⟩, ⟨hi1, hbd γ hM _ (Or.inr (Or.inl rfl))⟩,
      ⟨hi2, hbd γ hM _ (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨hi3, hbd γ hM _ (Or.inr (Or.inr (Or.inr rfl)))⟩⟩
  have hrep : ∀ c : D.cosetStab K g ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K g),
      ∃ γ : D.cosetStab K g, QuotientGroup.mk γ = c ∧ (γ : D.Carrierˣ) ∈ S_set := by
    intro c
    let γ₀ := c.out
    have hγ₀_Kg : D.diagEmb (γ₀ : D.Carrierˣ) ∈ K_g := γ₀.2
    have hnrd_off := adelicNrd_mem_idelesUnitOff_of_mem_compact D K_g hcpt_Kg hγ₀_Kg
    have hnrd0 : D.nrd (γ₀ : D.Carrierˣ).val ≠ 0 := fun h ↦ by
      obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
      have := (NumberField.isTotallyPositive_iff.mp (D.isTotallyPositive_nrd_of_definite hdef (γ₀ : D.Carrierˣ)))
        τ₀ (IsTotallyReal.isReal τ₀)
      rw [h, map_zero] at this; exact lt_irrefl 0 this
    let ν : Fˣ := Units.mk0 (D.nrd (γ₀ : D.Carrierˣ).val) hnrd0
    have hnrd_eq : D.adelicNrd (D.diagEmb (γ₀ : D.Carrierˣ)) = New.principalIdele ν := by
      apply Units.ext
      change quatNrd (quatMap (algebraMap F (New.𝔸f F)) (γ₀ : D.Carrierˣ).val) =
        algebraMap F (New.𝔸f F) (D.nrd (γ₀ : D.Carrierˣ).val)
      simp [QuatAlg.nrd, quatNrd, quatMap]
    rw [hnrd_eq] at hnrd_off
    have hfrac1 : toFractionalIdeal (New.principalIdele ν) = 1 :=
      toFractionalIdeal_eq_one_iff.mpr fun v ↦
        adicOrd_eq_zero_iff.mpr (New.mem_idelesUnitOff.mp hnrd_off v (Set.notMem_empty v))
    have hspan1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (ν : F) = 1 := by
      have h := congrArg Units.val hfrac1
      rw [show toFractionalIdeal (New.principalIdele ν) = toFractionalIdeal (unitEmbedding (𝓞 F) F ν) from rfl,
        toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal] at h
      exact h
    obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
      (hspan1 ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (ν : F))
    obtain ⟨a₂, ha₂⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (by
      have hspan2 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((ν⁻¹ : Fˣ) : F) = 1 := by
        rw [Units.val_inv_eq_inv_val, ← FractionalIdeal.spanSingleton_inv, hspan1, inv_one]
      exact hspan2 ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((ν⁻¹ : Fˣ) : F))
    let u_γ : (𝓞 F)ˣ :=
      ⟨a₁, a₂, Subtype.ext (by change algebraMap (𝓞 F) F a₁ * algebraMap (𝓞 F) F a₂ = 1; rw [ha₁, ha₂, Units.mul_inv]),
        Subtype.ext (by change algebraMap (𝓞 F) F a₂ * algebraMap (𝓞 F) F a₁ = 1; rw [ha₁, ha₂, Units.inv_mul])⟩
    let q : (𝓞 F)ˣ ⧸ U_sq := QuotientGroup.mk u_γ
    obtain ⟨b, hbU, hb_eq0⟩ := QuotientGroup.eq.mp (Quotient.out_eq q).symm
    have hb_eq : b ^ 2 * u_γ = q.out := by
      have hb2 : b ^ 2 = u_γ⁻¹ * q.out := by simpa [powMonoidHom] using hb_eq0
      rw [hb2, mul_comm u_γ⁻¹ q.out, mul_assoc, inv_mul_cancel, mul_one]
    let z : D.Carrierˣ := D.centerUnitsHom (Units.map (algebraMap (𝓞 F) F).toMonoidHom b)
    have hz_in : z ∈ D.centerUnitsIn K := ⟨⟨_, rfl⟩, hbU⟩
    have hz_stab : z ∈ D.cosetStab K g := centerUnitsIn_le_cosetStab D K g hz_in
    let γ' : D.cosetStab K g := γ₀ * ⟨z, hz_stab⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · conv_rhs => rw [← Quotient.out_eq c]
      rw [show γ' = γ₀ * ⟨z, hz_stab⟩ from rfl, QuotientGroup.eq]
      have hinv : γ'⁻¹ * γ₀ = ⟨z⁻¹, (D.cosetStab K g).inv_mem hz_stab⟩ := by
        ext1; change (γ₀.1 * z)⁻¹ * γ₀.1 = z⁻¹; group
      rw [hinv]; exact (D.centerUnitsIn K).inv_mem hz_in
    · simpa [γ', map_mul] using K_g.mul_mem hγ₀_Kg hz_stab
    · intro τ
      have hnrd_z : D.nrd z.val = (b : F) ^ 2 := by simp [z, QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
      have hnrd_γ' : D.nrd (γ' : D.Carrierˣ).val = ((q.out : (𝓞 F)ˣ) : F) := by
        change D.nrd ((γ₀ : D.Carrierˣ).val * z.val) = _
        rw [map_mul, mul_comm, hnrd_z, show D.nrd (γ₀ : D.Carrierˣ).val = (u_γ : F) from ha₁.symm]
        exact_mod_cast congrArg (fun u : (𝓞 F)ˣ ↦ (u : F)) hb_eq
      rw [hnrd_γ']
      exact Finset.le_sup' (fun p : ((𝓞 F)ˣ ⧸ U_sq) × InfinitePlace F ↦
        realEmb p.2 ((p.1.out : (𝓞 F)ˣ) : F)) (Finset.mem_univ (q, τ))
  let _ : Finite S_set := hS_fin.to_subtype
  refine Finite.of_injective (fun c ↦ (⟨((hrep c).choose : D.Carrierˣ), (hrep c).choose_spec.2⟩ : S_set)) ?_
  intro c₁ c₂ h
  dsimp only at h
  have heq : (hrep c₁).choose = (hrep c₂).choose := Subtype.ext (Subtype.mk.inj h)
  rw [← (hrep c₁).choose_spec.1, ← (hrep c₂).choose_spec.1, heq]

end Lib.HilbertGalois
