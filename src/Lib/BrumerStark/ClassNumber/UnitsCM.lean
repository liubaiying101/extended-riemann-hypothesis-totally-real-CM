module

public import Lib.BrumerStark.ClassNumber.SmoothedClassGroup
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# CM Unit Index, Regulator Ratio, and Maximal Real Subfield

Wraps Mathlib and Tau Ceti's CM unit theory for a CM extension `H / F` of a totally real field `F`:
* Hasse unit index `Q_H = [(𝓞 H)ˣ : μ_H · (𝓞 H⁺)ˣ] ∈ {1, 2}` (`hasseUnitIndex`);
* Regulator ratio `R_H / R_{H⁺} = 2^{g - 1} / Q_H` where `g = [H⁺ : ℚ]`
  (`regulator_div_regulator_maximalRealSubfield`);
* The maximal totally real subfield `H⁺` realized as an `IntermediateField F H`
  (`cmMaximalReal F H`), canonically isomorphic to `NumberField.maximalRealSubfield H`;
* Under Condition (1), `U_{H,T} = U_{H⁺,T}` inside `(𝓞 H)ˣ` and
  `2 * [(𝓞 H)ˣ : U_{H,T}] = Q_H * w_H * [(𝓞 H⁺)ˣ : U_{H⁺,T}]`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

namespace Lib.BrumerStark.ClassNumber

section CMFieldUnits

variable (H : Type*) [Field H] [NumberField H] [NumberField.IsCMField H]

/-- The Hasse unit index `Q_H = [(𝓞 H)ˣ : (𝓞 H⁺)ˣ · μ_H]`. -/
abbrev hasseUnitIndex : ℕ := NumberField.IsCMField.indexRealUnits H

/-- The Hasse unit index `Q_H` is `1` or `2`. -/
theorem hasseUnitIndex_eq_one_or_two : hasseUnitIndex H = 1 ∨ hasseUnitIndex H = 2 :=
  NumberField.IsCMField.indexRealUnits_eq_one_or_two H

/-- The Hasse unit index `Q_H` is positive. -/
theorem hasseUnitIndex_pos : 0 < hasseUnitIndex H := by
  rcases hasseUnitIndex_eq_one_or_two H with h | h <;> omega

/-- The Dirichlet unit rank of a CM field `H` equals `[H⁺ : ℚ] - 1`. -/
theorem rank_eq_finrank_maximalRealSubfield_sub_one :
    NumberField.Units.rank H = Module.finrank ℚ (NumberField.maximalRealSubfield H) - 1 := by
  rw [← NumberField.IsCMField.units_rank_eq_units_rank H, NumberField.Units.rank,
    NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero,
    ← NumberField.IsTotallyReal.finrank]

/-- Regulator ratio of a CM field `H` and its maximal totally real subfield `H⁺`:
`R_H / R_{H⁺} = 2^{[H⁺ : ℚ] - 1} / Q_H`. -/
theorem regulator_div_regulator_maximalRealSubfield :
    NumberField.Units.regulator H /
        NumberField.Units.regulator (NumberField.maximalRealSubfield H) =
      (2 : ℝ) ^ (Module.finrank ℚ (NumberField.maximalRealSubfield H) - 1) /
        (hasseUnitIndex H : ℝ) := by
  rw [NumberField.IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv,
    rank_eq_finrank_maximalRealSubfield_sub_one, div_eq_mul_inv]

/-- The maximal totally real subfield `H⁺` has torsion order `w_{H⁺} = 2` (only `±1`). -/
theorem torsionOrder_maximalRealSubfield :
    NumberField.Units.torsionOrder (NumberField.maximalRealSubfield H) = 2 :=
  have _ := NumberField.IsCMField.isQuadraticExtension H
  TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
    (NumberField.IsTotallyReal.isReal
      (Classical.choice (inferInstance :
        Nonempty (NumberField.InfinitePlace (NumberField.maximalRealSubfield H)))))

end CMFieldUnits

section CMExtension

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H]

/-- The maximal totally real subfield `H⁺` of `H`, realized as an intermediate field of `H / F`
(the fixed field of `⟨cmConjAut F H⟩`). -/
def cmMaximalReal : IntermediateField F H :=
  IntermediateField.fixedField (Subgroup.zpowers (cmConjAut F H))

instance instNumberFieldCmMaximalReal : NumberField (cmMaximalReal F H) :=
  NumberField.of_intermediateField (cmMaximalReal F H)

/-- Membership in `cmMaximalReal F H` coincides with membership in `maximalRealSubfield H`. -/
theorem mem_cmMaximalReal_iff (x : H) :
    x ∈ cmMaximalReal F H ↔ x ∈ NumberField.maximalRealSubfield H := by
  change x ∈ IntermediateField.fixedField (Subgroup.zpowers (cmConjAut F H)) ↔
    x ∈ NumberField.maximalRealSubfield H
  rw [IntermediateField.mem_fixedField_iff, ← NumberField.IsCMField.complexConj_eq_self_iff]
  constructor
  · intro hx
    exact hx (cmConjAut F H) (Subgroup.mem_zpowers _)
  · intro hx σ hσ
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hc : (cmConjAut F H) x = x := hx
    have hpow : ∀ n : ℕ, (cmConjAut F H ^ n) x = x := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, hc]
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      have hinv : (cmConjAut F H)⁻¹ = cmConjAut F H :=
        inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F H)
      rw [zpow_negSucc, ← inv_pow, hinv]
      exact hpow (n + 1)

/-- Canonical ring isomorphism between `cmMaximalReal F H` and `NumberField.maximalRealSubfield H`. -/
def cmMaximalRealEquiv : cmMaximalReal F H ≃+* NumberField.maximalRealSubfield H where
  toFun x := ⟨x.1, (mem_cmMaximalReal_iff F H x.1).mp x.2⟩
  invFun x := ⟨x.1, (mem_cmMaximalReal_iff F H x.1).mpr x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

instance instIsTotallyRealCmMaximalReal : NumberField.IsTotallyReal (cmMaximalReal F H) :=
  NumberField.IsTotallyReal.ofRingEquiv (cmMaximalRealEquiv F H).symm

instance instIsAbelianGaloisCmMaximalReal [IsAbelianGalois F H] :
    IsAbelianGalois F (cmMaximalReal F H) :=
  IsAbelianGalois.tower_bot F (cmMaximalReal F H) H

private theorem regulator_eq_of_ringEquiv {A B : Type*} [Field A] [NumberField A]
    [Field B] [NumberField B] (e : A ≃+* B) :
    NumberField.Units.regulator A = NumberField.Units.regulator B := by
  classical
  let φ : NumberField.InfinitePlace B ≃ NumberField.InfinitePlace A :=
    { toFun := fun w ↦ w.comap e.toRingHom
      invFun := fun w ↦ w.comap e.symm.toRingHom
      left_inv := fun w ↦ by
        ext x
        simp [NumberField.InfinitePlace.comap_apply]
      right_inv := fun w ↦ by
        ext x
        simp [NumberField.InfinitePlace.comap_apply] }
  have hrank : NumberField.Units.rank A = NumberField.Units.rank B := by
    simp only [NumberField.Units.rank, Fintype.card_congr φ]
  let eU : (𝓞 A)ˣ ≃* (𝓞 B)ˣ := Units.mapEquiv (NumberField.RingOfIntegers.mapRingEquiv e)
  let uB : Fin (NumberField.Units.rank B) → (𝓞 B)ˣ :=
    fun i ↦ eU (NumberField.Units.fundSystem A (finCongr hrank.symm i))
  have htor : (NumberField.Units.torsion A).map eU.toMonoidHom =
      NumberField.Units.torsion B := by
    ext y
    simp only [Subgroup.mem_map, NumberField.Units.torsion, CommGroup.mem_torsion]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ eU.toMonoidHom.isOfFinOrder hx, fun hy ↦ ?_⟩
    exact ⟨eU.symm y, eU.symm.toMonoidHom.isOfFinOrder hy, by simp⟩
  have hgen : Subgroup.closure (Set.range uB) ⊔ NumberField.Units.torsion B = ⊤ := by
    have htop := congrArg (Subgroup.map eU.toMonoidHom)
      (NumberField.Units.closure_fundSystem_sup_torsion_eq_top A)
    have hrange : Subgroup.map eU.toMonoidHom ⊤ = ⊤ := by
      ext y
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨eU.symm y, trivial, by simp⟩⟩
    rw [Subgroup.map_sup, htor, MonoidHom.map_closure, hrange] at htop
    convert htop using 3
    ext y
    simp [uB, Equiv.exists_congr_left (finCongr hrank.symm)]
  have hregB : NumberField.Units.regulator B = NumberField.Units.regOfFamily uB :=
    (TauCeti.NumberField.Units.regOfFamily_eq_regulator_iff.mpr hgen).symm
  let w₀B : NumberField.InfinitePlace B := Classical.choice inferInstance
  let w₀A : NumberField.InfinitePlace A := φ w₀B
  let f : {w : NumberField.InfinitePlace B // w ≠ w₀B} ≃
      {w : NumberField.InfinitePlace A // w ≠ w₀A} :=
    φ.subtypeEquiv fun w ↦ by simp [w₀A]
  let eA : {w : NumberField.InfinitePlace A // w ≠ w₀A} ≃ Fin (NumberField.Units.rank A) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_subtype_compl]
      simp [NumberField.Units.rank])
  let eB : {w : NumberField.InfinitePlace B // w ≠ w₀B} ≃ Fin (NumberField.Units.rank B) :=
    (f.trans eA).trans (finCongr hrank)
  rw [NumberField.Units.regulator_eq_det (K := A) w₀A eA, hregB,
    NumberField.Units.regOfFamily_eq_det uB w₀B eB, ← Matrix.det_reindex_self f]
  congr 2
  ext i w
  have hmult : (f.symm w).1.mult = w.1.mult := by
    have hreal : NumberField.InfinitePlace.IsReal (f.symm w).1 ↔
        NumberField.InfinitePlace.IsReal w.1 := by
      simpa [f, φ] using NumberField.InfinitePlace.isReal_comap_iff e.symm (w := w.1)
    simp only [NumberField.InfinitePlace.mult, hreal]
  have hval : (f.symm w).1 (uB (eB (f.symm i)) : B) =
      w.1 (NumberField.Units.fundSystem A (eA i) : A) := by
    have heq : eB (f.symm i) = finCongr hrank (eA i) := by simp [eB]
    rw [heq]
    simp only [uB]
    change (w.1.comap e.symm.toRingHom)
      (e (NumberField.Units.fundSystem A (eA i) : A)) = _
    rw [NumberField.InfinitePlace.comap_apply]
    simp
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, hmult, hval]

/-- The degree `[cmMaximalReal F H : ℚ]` agrees with `[maximalRealSubfield H : ℚ]`. -/
theorem finrank_cmMaximalReal :
    Module.finrank ℚ (cmMaximalReal F H) =
      Module.finrank ℚ (NumberField.maximalRealSubfield H) :=
  LinearEquiv.finrank_eq (cmMaximalRealEquiv F H).toRatAlgEquiv.toLinearEquiv

/-- The regulator ratio written directly with `cmMaximalReal F H`:
`R_H / R_{H⁺} = 2^{[H⁺ : ℚ] - 1} / Q_H`. -/
theorem regulator_div_regulator_cmMaximalReal :
    NumberField.Units.regulator H / NumberField.Units.regulator (cmMaximalReal F H) =
      (2 : ℝ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) / (hasseUnitIndex H : ℝ) := by
  rw [regulator_eq_of_ringEquiv (cmMaximalRealEquiv F H),
    regulator_div_regulator_maximalRealSubfield, finrank_cmMaximalReal]

/-- The torsion order of `cmMaximalReal F H` is `2`. -/
theorem torsionOrder_cmMaximalReal :
    NumberField.Units.torsionOrder (cmMaximalReal F H) = 2 :=
  TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
    (NumberField.IsTotallyReal.isReal
      (Classical.choice (inferInstance :
        Nonempty (NumberField.InfinitePlace (cmMaximalReal F H)))))

/-- Condition (1) descends from `H` to `H⁺ = cmMaximalReal F H`. -/
theorem noRootsOfUnityCongOne_cmMaximalReal (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : NoRootsOfUnityCongOne F H T) :
    NoRootsOfUnityCongOne F (cmMaximalReal F H) T := by
  intro ζ hfin hcong
  let ι : (𝓞 (cmMaximalReal F H)) →+* 𝓞 H := algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)
  have hinj : Function.Injective ι :=
    FaithfulSMul.algebraMap_injective (𝓞 (cmMaximalReal F H)) (𝓞 H)
  let ιU : (𝓞 (cmMaximalReal F H))ˣ →* (𝓞 H)ˣ := Units.map ι.toMonoidHom
  have h1 : ιU ζ = 1 := by
    refine hT (ιU ζ) (ιU.isOfFinOrder hfin) fun v hv W hW ↦ ?_
    have hw : (W.under (𝓞 (cmMaximalReal F H))).under (𝓞 F) = v := by
      ext x
      simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap,
        ← IsScalarTower.algebraMap_apply]
      rw [← Ideal.mem_comap, ← Ideal.under_def, ← HeightOneSpectrum.under_asIdeal, hW]
    have hmem := hcong v hv (W.under (𝓞 (cmMaximalReal F H))) hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap] at hmem
    simpa [ιU, ι] using hmem
  exact Units.map_injective hinj h1

/-- Under Condition (1), every `T`-smoothed unit of `H` is real (`U_{H,T} ≤ realUnits H`), as in
Dasgupta–Kakde §2.1 (`bs-refs/dk.txt` L675–676). -/
theorem smoothUnitsT_le_realUnits (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : NoRootsOfUnityCongOne F H T) :
    smoothUnitsT F H T ≤ NumberField.IsCMField.realUnits H := by
  intro u hu
  rw [← NumberField.IsCMField.unitsComplexConj_eq_self_iff]
  let eO := NumberField.RingOfIntegers.mapRingEquiv (cmConjAut F H).toRingEquiv
  have hconj : NumberField.IsCMField.unitsComplexConj H u = Units.mapEquiv eO u := rfl
  have hmem : NumberField.IsCMField.unitsComplexConj H u ∈ smoothUnitsT F H T := by
    rw [mem_smoothUnitsT_iff] at hu ⊢
    have h1 : eO ((u : 𝓞 H) - 1) ∈
        Ideal.map eO.toRingHom (smoothingModulusT F H T).finitePart :=
      Ideal.mem_map_of_mem eO.toRingHom hu
    rw [map_ringOfIntegers_smoothingModulusT T (cmConjAut F H)] at h1
    change _ ∈ rayIdealT F H T at h1
    simpa [hconj, eO] using h1
  have hprod : (NumberField.IsCMField.unitsMulComplexConjInv H u : (𝓞 H)ˣ) ∈
      smoothUnitsT F H T ⊓ NumberField.Units.torsion H := by
    refine ⟨?_, (NumberField.IsCMField.unitsMulComplexConjInv H u).2⟩
    rw [NumberField.IsCMField.unitsMulComplexConjInv_apply]
    exact (smoothUnitsT F H T).mul_mem hu ((smoothUnitsT F H T).inv_mem hmem)
  rw [smoothUnitsT_inf_torsion_eq_bot F H T hT, Subgroup.mem_bot] at hprod
  exact (mul_inv_eq_one.mp hprod).symm

private theorem map_rayIdealT_cmMaximalReal (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Ideal.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H))
      (rayIdealT F (cmMaximalReal F H) T) = rayIdealT F H T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [rayIdealT, Ideal.one_eq_top, Ideal.map_top]
  | insert v s hv ih =>
    simp only [rayIdealT, Finset.prod_insert hv, Ideal.map_mul]
    rw [show rayIdealT F (cmMaximalReal F H) s = ∏ x ∈ s, rayIdeal F (cmMaximalReal F H) x from rfl] at ih
    rw [show rayIdealT F H s = ∏ x ∈ s, rayIdeal F H x from rfl] at ih
    rw [ih, rayIdeal, rayIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

private theorem comap_map_ideal_cmMaximalReal (I : Ideal (𝓞 (cmMaximalReal F H))) :
    Ideal.comap (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H))
      (Ideal.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)) I) = I :=
  Ideal.comap_map_eq_self_of_faithfullyFlat I

/-- Under Condition (1), `U_{H,T}` equals the image of `U_{H⁺,T}` inside `(𝓞 H)ˣ`. -/
theorem map_smoothUnitsT_cmMaximalReal_eq (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : NoRootsOfUnityCongOne F H T) :
    (smoothUnitsT F (cmMaximalReal F H) T).map
        (Units.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)).toMonoidHom) =
      smoothUnitsT F H T := by
  let ι : (𝓞 (cmMaximalReal F H)) →+* 𝓞 H := algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)
  let ιU : (𝓞 (cmMaximalReal F H))ˣ →* (𝓞 H)ˣ := Units.map ι.toMonoidHom
  ext w
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_smoothUnitsT_iff] at hu ⊢
    rw [← map_rayIdealT_cmMaximalReal F H T]
    simpa [ιU, ι] using Ideal.mem_map_of_mem ι hu
  · intro hw
    have hreal : w ∈ NumberField.IsCMField.realUnits H :=
      smoothUnitsT_le_realUnits F H T hT hw
    obtain ⟨v, hv⟩ := (NumberField.IsCMField.mem_realUnits_iff H w).mp hreal
    let eO := NumberField.RingOfIntegers.mapRingEquiv (cmMaximalRealEquiv F H).symm
    let u : (𝓞 (cmMaximalReal F H))ˣ := Units.map eO.toMonoidHom v
    have huw : ιU u = w := by
      apply Units.ext
      rw [← hv]
      apply NumberField.RingOfIntegers.ext
      rfl
    refine ⟨u, ?_, huw⟩
    rw [mem_smoothUnitsT_iff] at hw ⊢
    rw [← comap_map_ideal_cmMaximalReal F H (rayIdealT F (cmMaximalReal F H) T),
      Ideal.mem_comap, map_rayIdealT_cmMaximalReal F H T]
    simpa [← huw, ιU, ι] using hw

private theorem range_unitsMap_cmMaximalReal :
    (Units.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)).toMonoidHom).range =
      NumberField.IsCMField.realUnits H := by
  let eO := NumberField.RingOfIntegers.mapRingEquiv (cmMaximalRealEquiv F H)
  ext w
  rw [MonoidHom.mem_range, NumberField.IsCMField.mem_realUnits_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Units.map eO.toMonoidHom u, ?_⟩
    rw [← hu]
    apply NumberField.RingOfIntegers.ext
    rfl
  · rintro ⟨v, hv⟩
    refine ⟨Units.map eO.symm.toMonoidHom v, ?_⟩
    apply Units.ext
    rw [← hv]
    apply NumberField.RingOfIntegers.ext
    rfl

/-- Unit-index identity under Condition (1):
`2 * [(𝓞 H)ˣ : U_{H,T}] = Q_H * w_H * [(𝓞 H⁺)ˣ : U_{H⁺,T}]`. -/
theorem two_mul_index_smoothUnitsT_eq (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : NoRootsOfUnityCongOne F H T) :
    2 * (smoothUnitsT F H T).index =
      hasseUnitIndex H * NumberField.Units.torsionOrder H *
        (smoothUnitsT F (cmMaximalReal F H) T).index := by
  let R := NumberField.IsCMField.realUnits H
  let μ := NumberField.Units.torsion H
  let U := smoothUnitsT F H T
  let Uplus := smoothUnitsT F (cmMaximalReal F H) T
  let ιU := Units.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)).toMonoidHom
  have hinj : Function.Injective ιU :=
    Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 (cmMaximalReal F H)) (𝓞 H))
  have hU_rel : U.relIndex R = Uplus.index := by
    rw [← Subgroup.relIndex_top_right Uplus,
      ← Subgroup.relIndex_map_map_of_injective Uplus ⊤ hinj,
      map_smoothUnitsT_cmMaximalReal_eq F H T hT, ← MonoidHom.range_eq_map,
      range_unitsMap_cmMaximalReal F H]
  let ιR := Units.map (algebraMap (𝓞 (NumberField.maximalRealSubfield H)) (𝓞 H)).toMonoidHom
  have hinjR : Function.Injective ιR :=
    Units.map_injective
      (FaithfulSMul.algebraMap_injective (𝓞 (NumberField.maximalRealSubfield H)) (𝓞 H))
  have hinf : R ⊓ μ = (NumberField.Units.torsion (NumberField.maximalRealSubfield H)).map ιR := by
    ext x
    simp only [Subgroup.mem_inf, R, NumberField.IsCMField.mem_realUnits_iff, Subgroup.mem_map,
      NumberField.Units.torsion, CommGroup.mem_torsion]
    constructor
    · rintro ⟨⟨v, hv⟩, hx⟩
      have hvx : ιR v = x := Units.ext hv
      refine ⟨v, ?_, hvx⟩
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hvx ▸ hx)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hinjR (by simpa using hpow)⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, ιR.isOfFinOrder hv⟩
  have hcard_inf : Nat.card ↥(R ⊓ μ) = 2 := by
    rw [hinf, Nat.card_congr ((NumberField.Units.torsion
      (NumberField.maximalRealSubfield H)).equivMapOfInjective ιR hinjR).symm.toEquiv]
    exact torsionOrder_maximalRealSubfield H
  have hR_rel : 2 * R.relIndex (R ⊔ μ) = NumberField.Units.torsionOrder H := by
    rw [Subgroup.relIndex_sup_left, mul_comm, ← hcard_inf, Subgroup.relIndex_mul_card]
    rfl
  have hUR : U ≤ R := smoothUnitsT_le_realUnits F H T hT
  have h1 : U.index = U.relIndex R * R.index := (Subgroup.relIndex_mul_index hUR).symm
  have h2 : R.index = R.relIndex (R ⊔ μ) * (R ⊔ μ).index :=
    (Subgroup.relIndex_mul_index (le_sup_left : R ≤ R ⊔ μ)).symm
  rw [h1, h2, hU_rel]
  change 2 * (Uplus.index * (R.relIndex (R ⊔ μ) * hasseUnitIndex H)) =
    hasseUnitIndex H * NumberField.Units.torsionOrder H * Uplus.index
  calc
    2 * (Uplus.index * (R.relIndex (R ⊔ μ) * hasseUnitIndex H))
      = hasseUnitIndex H * (2 * R.relIndex (R ⊔ μ)) * Uplus.index := by ring
    _ = hasseUnitIndex H * NumberField.Units.torsionOrder H * Uplus.index := by rw [hR_rel]

end CMExtension

end Lib.BrumerStark.ClassNumber
