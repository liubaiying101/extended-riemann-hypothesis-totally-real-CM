module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Formal `q`-Expansion Rings over Arbitrary `ℤ`-Lattices

Generalizes `FormalQSeries F M R` and `FormalRingQ0 M U hU R` from fractional ideals `M` to
arbitrary `ℤ`-submodules `L : Submodule ℤ F` bounded above by a reference fractional ideal
`M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ` (`L ≤ M_hi`), implemented cleanly as `Subring`s of
`FormalQSeries F M_hi R` and `FormalRingQ0 M_hi U hU R`:

- `FormalQSeriesLat L M_hi hL_hi R`: series in `FormalQSeries F M_hi R` supported on `L`.
- `FormalRingQ0Lat L M_hi hL_hi U hU hUL R`: `U`-invariant subring supported on `L`.
- Domain, local ring, `augIdeal` Hausdorffness, `IsIntegrallyClosed` over any DVR (and field),
  functorial inclusions (`L₁ ≤ L₂`), equivalence with `FormalRingQ0` for fractional ideals,
  and the adic cusp-chart criterion `cuspChartIsoLat_of_isGRing`.
-/

@[expose] public section

noncomputable section

open NumberField Ideal
open Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section LatticeQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem one_coeff_ne_zero {R : Type*} [CommRing R] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {ν : PosSupport M} (hν : ν ≠ PosSupport.zero M) :
    (1 : FormalQSeries F M R).coeff ν = 0 := by
  classical
  change (FormalQSeries.oneOp (F := F) (M := M) (R := R)).coeff ν = 0
  dsimp only [FormalQSeries.oneOp]
  split_ifs with h
  · exact absurd h hν
  · rfl

/-- Formal `q`-series supported on `L ∩ (F^+ ∪ {0})`, realized as a `Subring` of
`FormalQSeries F M_hi R` for any bounding fractional ideal `M_hi ≥ L`. -/
def FormalQSeriesLat (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (_hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (R : Type*) [CommRing R] : Subring (FormalQSeries F M_hi R) where
  carrier := {f | ∀ ν : PosSupport M_hi, ν.1 ∉ L → f.coeff ν = 0}
  zero_mem' _ _ := rfl
  one_mem' ν hν := one_coeff_ne_zero fun h ↦ hν (by rw [h]; exact L.zero_mem)
  neg_mem' {f} hf ν hν := by change -(f.coeff ν) = 0; rw [hf ν hν, neg_zero]
  add_mem' {f g} hf hg ν hν := by change f.coeff ν + g.coeff ν = 0; rw [hf ν hν, hg ν hν, add_zero]
  mul_mem' {f g} hf hg ν hν := by
    change ∑ p ∈ posPairs M_hi ν, f.coeff p.1 * g.coeff p.2 = 0
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp
    by_cases h1 : p.1.1 ∈ L
    · have h2 : p.2.1 ∉ L := fun h2 ↦ hν (hsum ▸ L.add_mem h1 h2)
      simp [hg p.2 h2]
    · simp [hf p.1 h1]

/-- `U`-invariant formal `q`-expansion subring supported on `L ∩ (F^+ ∪ {0})`. -/
def FormalRingQ0Lat (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (_hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (_hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (R : Type*) [CommRing R] : Subring (FormalRingQ0 M_hi U hU R) where
  carrier := {f | ∀ ν : PosSupport M_hi, ν.1 ∉ L → f.1.coeff ν = 0}
  zero_mem' _ _ := rfl
  one_mem' ν hν := one_coeff_ne_zero fun h ↦ hν (by rw [h]; exact L.zero_mem)
  neg_mem' {f} hf ν hν := by change -(f.1.coeff ν) = 0; rw [hf ν hν, neg_zero]
  add_mem' {f g} hf hg ν hν := by
    change f.1.coeff ν + g.1.coeff ν = 0; rw [hf ν hν, hg ν hν, add_zero]
  mul_mem' {f g} hf hg ν hν := by
    change ∑ p ∈ posPairs M_hi ν, f.1.coeff p.1 * g.1.coeff p.2 = 0
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp
    by_cases h1 : p.1.1 ∈ L
    · have h2 : p.2.1 ∉ L := fun h2 ↦ hν (hsum ▸ L.add_mem h1 h2)
      simp [hg p.2 h2]
    · simp [hf p.1 h1]

section Helpers

def trPosLat {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M) : ℝ :=
  ∑ w : InfinitePlace F, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) ν.1

private lemma trPosLat_pos {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ν : PosSupport M}
    (hν : ν ≠ PosSupport.zero M) : 0 < trPosLat ν := by
  have hne : ν.1 ≠ 0 := fun h ↦ hν (Subtype.ext h)
  have hpos : NumberField.IsTotallyPositive ν.1 := ν.2.2.resolve_left hne
  have : Nonempty (InfinitePlace F) :=
    Fintype.card_pos_iff.mp (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos)
  exact Finset.sum_pos (fun w _ ↦ NumberField.isTotallyPositive_iff.mp hpos w
    (IsTotallyReal.isReal w)) Finset.univ_nonempty

theorem trPosLat_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (a b : PosSupport M) :
    trPosLat (PosSupport.add a b) = trPosLat a + trPosLat b := by
  simp [trPosLat, PosSupport.add, map_add, Finset.sum_add_distrib]

theorem finite_posSupport_trace_le_lat (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (B : ℝ) :
    {ν : PosSupport M | trPosLat ν ≤ B}.Finite := by
  classical
  obtain ⟨d, hd0, hdmem⟩ := M.val.2
  have hd : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
  let emb (w : NumberField.InfinitePlace F) :=
    NumberField.InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun w : NumberField.InfinitePlace F ↦ |emb w (d : F)| * max B 0
  refine ((Embeddings.finite_of_norm_le F ℂ C).preimage
    (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel₀ hd h))).subset ?_
  rintro ν (hν : trPosLat ν ≤ B)
  refine ⟨?_, fun φ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hdmem ν.1 ν.2.1
    change IsIntegral ℤ ((d : F) * ν.1)
    rw [← Algebra.smul_def, ← ha]
    exact NumberField.RingOfIntegers.isIntegral_coe a
  · let w : NumberField.InfinitePlace F := NumberField.InfinitePlace.mk φ
    have hnn : 0 ≤ emb w ν.1 := ν.2.2.elim (fun h ↦ by simp [h])
      fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (IsTotallyReal.isReal w)).le
    have hle : emb w ν.1 ≤ trPosLat ν := Finset.single_le_sum (fun w' _ ↦
      ν.2.2.elim (fun h ↦ by simp [h])
        fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w' (IsTotallyReal.isReal w')).le)
      (Finset.mem_univ w)
    have hnorm (x : F) : ‖φ x‖ = |emb w x| := by
      change w x = _
      rw [← NumberField.InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w),
        Real.norm_eq_abs]
    change ‖φ ((d : F) * ν.1)‖ ≤ C
    rw [map_mul, norm_mul, hnorm, hnorm, abs_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left (hle.trans (hν.trans (le_max_left _ _)))
      (abs_nonneg _)).trans
      (Finset.le_sup' (fun w : NumberField.InfinitePlace F ↦ |emb w (d : F)| * max B 0)
        (Finset.mem_univ w))

end Helpers

section RingStructure

variable {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Constant-term homomorphism `FormalRingQ0Lat →+* R`. -/
def FormalRingQ0Lat.constCoeffHom (R : Type*) [CommRing R] :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL R →+* R :=
  (FormalQSeries.constCoeffHom.comp (FormalRingQ0 M_hi U hU R).subtype).comp
    (FormalRingQ0Lat L M_hi hL_hi U hU hUL R).subtype

/-- Constant series embedding `R →+* FormalRingQ0Lat`. -/
def FormalRingQ0Lat.constHom (R : Type*) [CommRing R] :
    R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL R where
  toFun r := ⟨⟨FormalQSeries.constHom r, fun u ↦ by
    classical
    ext ν
    have hsm : PosSupport.smulUnit (u.1 : (𝓞 F)ˣ)⁻¹ (inv_mem (hU u.2)) ν =
        PosSupport.zero M_hi ↔ ν = PosSupport.zero M_hi := by
      simp [Subtype.ext_iff, PosSupport.smulUnit, PosSupport.zero]
    change (if PosSupport.smulUnit (u.1 : (𝓞 F)ˣ)⁻¹ (inv_mem (hU u.2)) ν =
        PosSupport.zero M_hi then r else 0) = if ν = PosSupport.zero M_hi then r else 0
    simp only [hsm]⟩,
    fun ν hν ↦ by
      classical
      have h0 : ν ≠ PosSupport.zero M_hi := fun h ↦ hν (by rw [h]; exact L.zero_mem)
      change (if ν = PosSupport.zero M_hi then r else 0) = 0
      split_ifs with h
      · exact absurd h h0
      · rfl⟩
  map_one' := Subtype.ext (Subtype.ext (map_one FormalQSeries.constHom))
  map_zero' := Subtype.ext (Subtype.ext (map_zero FormalQSeries.constHom))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add FormalQSeries.constHom _ _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul FormalQSeries.constHom _ _))

/-- Augmentation ideal `ker(constCoeffHom)` of `FormalRingQ0Lat`. -/
def FormalRingQ0Lat.augIdeal (R : Type*) [CommRing R] :
    Ideal (FormalRingQ0Lat L M_hi hL_hi U hU hUL R) :=
  RingHom.ker (FormalRingQ0Lat.constCoeffHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
    (U := U) (hU := hU) (hUL := hUL) R)

theorem isDomain_formalQSeriesLat {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (FormalQSeriesLat L M_hi hL_hi R) :=
  letI := isDomain_formalQSeries (F := F) (M := M_hi) (R := R)
  inferInstance

theorem isDomain_formalRingQ0Lat {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL R) :=
  letI := isDomain_formalRingQ0 (F := F) (M := M_hi) (U := U) (hU := hU) (R := R)
  inferInstance

theorem isUnit_iff_constCoeff_formalRingQ0Lat {R : Type*} [CommRing R]
    (f : FormalRingQ0Lat L M_hi hL_hi U hU hUL R) :
    IsUnit f ↔ IsUnit (f.1.1.coeff (PosSupport.zero M_hi)) := by
  classical
  refine ⟨fun h ↦ (isUnit_iff_constCoeff_formalRingQ0 f.1).mp
      (h.map (FormalRingQ0Lat L M_hi hL_hi U hU hUL R).subtype), fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := (isUnit_iff_constCoeff_formalRingQ0 f.1).mpr h
  have hmul : f.1.1 * g.inv.1 = 1 := congrArg Subtype.val (hg ▸ g.mul_inv)
  have hinv : g.inv.1 * f.1.1 = 1 := congrArg Subtype.val (hg ▸ g.inv_mul)
  have hg_mem : g.inv ∈ FormalRingQ0Lat L M_hi hL_hi U hU hUL R := by
    by_contra hnot
    change ¬ ∀ ν : PosSupport M_hi, ν.1 ∉ L → g.inv.1.coeff ν = 0 at hnot
    push Not at hnot
    obtain ⟨ν₁, hν₁_not, hν₁_ne⟩ := hnot
    let T : Set (PosSupport M_hi) :=
      {ν | g.inv.1.coeff ν ≠ 0 ∧ ν.1 ∉ L ∧ trPosLat ν ≤ trPosLat ν₁}
    have hT : T.Finite :=
      (finite_posSupport_trace_le_lat M_hi (trPosLat ν₁)).subset fun _ hx ↦ hx.2.2
    obtain ⟨ν₀, hν₀mem, hν₀min⟩ := hT.toFinset.exists_min_image trPosLat
      ⟨ν₁, hT.mem_toFinset.mpr ⟨hν₁_ne, hν₁_not, le_rfl⟩⟩
    have hν₀_prop := hT.mem_toFinset.mp hν₀mem
    have hν₀_ne0 : ν₀ ≠ PosSupport.zero M_hi := fun h0 ↦ hν₀_prop.2.1 (by rw [h0]; exact L.zero_mem)
    have hcoeff0 : (f.1.1 * g.inv.1).coeff ν₀ =
        f.1.1.coeff (PosSupport.zero M_hi) * g.inv.1.coeff ν₀ := by
      refine Finset.sum_eq_single (PosSupport.zero M_hi, ν₀) (fun p hp hne ↦ ?_) (fun hmt ↦
        absurd (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])) hmt)
      have hsum : p.1.1 + p.2.1 = ν₀.1 := FormalQSeries.mem_posPairs.mp hp
      by_cases hp1 : p.1 = PosSupport.zero M_hi
      · exfalso; apply hne
        refine Prod.ext hp1 (Subtype.ext ?_)
        change p.2.1 = ν₀.1; rw [← hsum, hp1]; simp [PosSupport.zero]
      · by_cases hp1L : p.1.1 ∈ L
        · have hp2L : p.2.1 ∉ L := fun hp2L ↦ hν₀_prop.2.1 (hsum ▸ L.add_mem hp1L hp2L)
          have hlt : trPosLat p.2 < trPosLat ν₀ := by
            have hadd : trPosLat p.1 + trPosLat p.2 = trPosLat ν₀ := by
              rw [← trPosLat_add]
              exact congrArg (fun x : F ↦ ∑ w : InfinitePlace F,
                InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) x) hsum
            linarith [trPosLat_pos hp1]
          have hg0 : g.inv.1.coeff p.2 = 0 := by
            by_contra hne2
            exact hlt.not_ge (hν₀min p.2 (hT.mem_toFinset.mpr
              ⟨hne2, hp2L, hlt.le.trans hν₀_prop.2.2⟩))
          change f.1.1.coeff p.1 * g.inv.1.coeff p.2 = 0
          rw [hg0, mul_zero]
        · change f.1.1.coeff p.1 * g.inv.1.coeff p.2 = 0
          rw [f.2 p.1 hp1L, zero_mul]
    have h1ν₀ : (f.1.1 * g.inv.1).coeff ν₀ = 0 := by
      rw [hmul]
      exact one_coeff_ne_zero hν₀_ne0
    have hzero : f.1.1.coeff (PosSupport.zero M_hi) * g.inv.1.coeff ν₀ = 0 :=
      hcoeff0.symm.trans h1ν₀
    exact hν₀_prop.1 (h.mul_right_eq_zero.mp hzero)
  exact ⟨⟨f, ⟨g.inv, hg_mem⟩, Subtype.ext (Subtype.ext hmul), Subtype.ext (Subtype.ext hinv)⟩, rfl⟩

theorem isLocalRing_formalRingQ0Lat {R : Type*} [CommRing R] [IsLocalRing R] :
    IsLocalRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL R) := by
  have : Nontrivial (FormalRingQ0Lat L M_hi hL_hi U hU hUL R) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R)
      (by simpa using congrArg (FormalRingQ0Lat.constCoeffHom R) h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (f.1.1.coeff (PosSupport.zero M_hi)) with h | h
  · exact Or.inl ((isUnit_iff_constCoeff_formalRingQ0Lat f).mpr h)
  · have h1 : (1 - f).1.1.coeff (PosSupport.zero M_hi) = 1 - f.1.1.coeff (PosSupport.zero M_hi) :=
      (map_sub (FormalRingQ0Lat.constCoeffHom R) 1 f).trans (by rw [map_one]; rfl)
    exact Or.inr ((isUnit_iff_constCoeff_formalRingQ0Lat (1 - f)).mpr (h1 ▸ h))

theorem isHausdorff_augIdeal_formalRingQ0Lat {R : Type*} [CommRing R] :
    IsHausdorff (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R) (FormalRingQ0Lat L M_hi hL_hi U hU hUL R) := by
  refine ⟨fun f hf ↦ ?_⟩
  have hsub : f.1 = 0 := by
    refine (isHausdorff_augIdeal_formalRingQ0 (F := F) (M := M_hi) (U := U)
      (hU := hU) (R := R)).haus' f.1 fun n ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hmem := (SModEq.zero.mp (hf n))
    rw [smul_eq_mul, Ideal.mul_top] at hmem
    have hmap : Ideal.map (FormalRingQ0Lat L M_hi hL_hi U hU hUL R).subtype
        (FormalRingQ0Lat.augIdeal R ^ n) ≤ FormalRingQ0.augIdeal M_hi U hU R ^ n := by
      rw [Ideal.map_pow]
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun g hg ↦ ?_) n
      exact hg
    exact hmap (Ideal.mem_map_of_mem _ hmem)
  exact Subtype.ext hsub

end RingStructure

end LatticeQSeries

end Lib.HilbertModularForms.Geometry.Engine
