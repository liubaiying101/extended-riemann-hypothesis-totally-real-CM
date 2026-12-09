module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Normality and Cusp-Chart Isomorphism Criterion for `FormalRingQ0Lat`
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField Ideal TauCeti.Excellence
open Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section LatticeQSeriesNormality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
variable {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

private lemma eq_zero_of_notMem_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {d y n : FormalQSeries F M_hi R} (hd0 : d ≠ 0)
    (hdL : ∀ ν : PosSupport M_hi, ν.1 ∉ L → d.coeff ν = 0)
    (hnL : ∀ ν : PosSupport M_hi, ν.1 ∉ L → n.coeff ν = 0)
    (hmul : d * y = n) :
    ∀ ν : PosSupport M_hi, ν.1 ∉ L → y.coeff ν = 0 := by
  classical
  let e := Fintype.equivFin (InfinitePlace F)
  let vec (ν : PosSupport M_hi) : Fin (Fintype.card (InfinitePlace F) + 1) → ℝ :=
    Fin.cons (trPosLat ν) fun i ↦
      InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm i)) ν.1
  let key (ν : PosSupport M_hi) : Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ) :=
    toLex (vec ν)
  have vec_inj : Function.Injective vec := fun a b hab ↦ by
    have h0 := congrFun hab (Fin.succ 0)
    simp only [vec, Fin.cons_succ] at h0
    exact Subtype.ext
      ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm 0))).injective h0)
  have key_add_lt {a₁ a₂ b₁ b₂ : PosSupport M_hi} (h1 : key a₁ ≤ key a₂) (h2 : key b₁ ≤ key b₂)
      (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
      key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂) := by
    let S := Finset.univ.filter fun i ↦ vec a₁ i ≠ vec a₂ i ∨ vec b₁ i ≠ vec b₂ i
    have hSne : S.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hm (i) : vec a₁ i = vec a₂ i ∧ vec b₁ i = vec b₂ i := by
        simpa [S] using Finset.eq_empty_iff_forall_notMem.mp hmt i
      exact hne.elim (fun h ↦ h (vec_inj (funext fun i ↦ (hm i).1)))
        (fun h ↦ h (vec_inj (funext fun i ↦ (hm i).2)))
    let i₀ := S.min' hSne
    have hi₀ := Finset.mem_filter.mp (S.min'_mem hSne)
    have hlt_eq : ∀ j < i₀, vec a₁ j = vec a₂ j ∧ vec b₁ j = vec b₂ j := fun j hj ↦ by
      by_contra! hnot
      exact (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by tauto⟩)).not_gt hj
    have hle_at {x z : PosSupport M_hi} (hxy : key x ≤ key z)
        (heq : ∀ j < i₀, vec x j = vec z j) : vec x i₀ ≤ vec z i₀ := by
      rcases eq_or_lt_of_le hxy with h | ⟨j, hj1, hj2⟩
      · exact (congrFun (congrArg ofLex h) i₀).le
      · rcases lt_trichotomy j i₀ with hj | rfl | hj
        · exact absurd (heq j hj) hj2.ne
        · exact hj2.le
        · exact (hj1 i₀ hj).le
    have hadd (x z : PosSupport M_hi) (i) : vec (PosSupport.add x z) i = vec x i + vec z i :=
      Fin.cases (trPosLat_add x z) (fun j ↦ by simp [vec, PosSupport.add, map_add]) i
    refine show ∃ i, (∀ j < i, vec (PosSupport.add a₁ b₁) j = vec (PosSupport.add a₂ b₂) j) ∧
        vec (PosSupport.add a₁ b₁) i < vec (PosSupport.add a₂ b₂) i from
      ⟨i₀, fun j hj ↦ by rw [hadd, hadd, (hlt_eq j hj).1, (hlt_eq j hj).2], by
        rw [hadd, hadd]
        rcases hi₀.2 with h | h
        · exact add_lt_add_of_lt_of_le (lt_of_le_of_ne (hle_at h1 fun j hj ↦ (hlt_eq j hj).1) h)
            (hle_at h2 fun j hj ↦ (hlt_eq j hj).2)
        · exact add_lt_add_of_le_of_lt (hle_at h1 fun j hj ↦ (hlt_eq j hj).1)
            (lt_of_le_of_ne (hle_at h2 fun j hj ↦ (hlt_eq j hj).2) h)⟩
  have min_ne (s : FormalQSeries F M_hi R) (P : PosSupport M_hi → Prop)
      (hne : ∃ ν, P ν ∧ s.coeff ν ≠ 0) :
      ∃ ν₀, P ν₀ ∧ s.coeff ν₀ ≠ 0 ∧ ∀ ν, P ν → s.coeff ν ≠ 0 → key ν₀ ≤ key ν := by
    obtain ⟨ν₁, hP₁, hν₁⟩ := hne
    let T : Set (PosSupport M_hi) := {ν | P ν ∧ s.coeff ν ≠ 0 ∧ trPosLat ν ≤ trPosLat ν₁}
    have hT : T.Finite := (finite_posSupport_trace_le_lat M_hi (trPosLat ν₁)).subset fun _ h ↦ h.2.2
    obtain ⟨ν₀, hν₀mem, hν₀min⟩ := hT.toFinset.exists_min_image key
      ⟨ν₁, hT.mem_toFinset.mpr ⟨hP₁, hν₁, le_rfl⟩⟩
    have hν₀p := hT.mem_toFinset.mp hν₀mem
    refine ⟨ν₀, hν₀p.1, hν₀p.2.1, fun ν hP hν ↦ if hle : trPosLat ν ≤ trPosLat ν₁ then
        hν₀min ν (hT.mem_toFinset.mpr ⟨hP, hν, hle⟩)
      else le_of_lt ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
        hν₀p.2.2.trans_lt (not_le.mp hle)⟩⟩
  by_contra! hnot
  obtain ⟨ν₀, hν₀L, hν₀_ne, hmin₀⟩ := min_ne y (fun ν ↦ ν.1 ∉ L) hnot
  obtain ⟨ν₁, _, hν₁_ne, hmin₁⟩ := min_ne d (fun _ ↦ True) (by
    by_contra! h; exact hd0 (FormalQSeries.ext (funext fun ν ↦ h ν trivial)))
  have hν₁L : ν₁.1 ∈ L := by
    by_contra h1; exact hν₁_ne (hdL ν₁ h1)
  have hsumL : (PosSupport.add ν₁ ν₀).1 ∉ L := fun h ↦ hν₀L (by
    have heq : ν₀.1 = (PosSupport.add ν₁ ν₀).1 - ν₁.1 := by
      change ν₀.1 = ν₁.1 + ν₀.1 - ν₁.1; ring
    rw [heq]; exact L.sub_mem h hν₁L)
  have hcoeff : (d * y).coeff (PosSupport.add ν₁ ν₀) = d.coeff ν₁ * y.coeff ν₀ := by
    refine Finset.sum_eq_single (ν₁, ν₀) (fun p hp hne' ↦ ?_)
      (fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr rfl) h)
    by_cases hd0' : d.coeff p.1 = 0; · simp [hd0']
    by_cases hy0' : y.coeff p.2 = 0; · simp [hy0']
    have hp1L : p.1.1 ∈ L := by by_contra h1; exact hd0' (hdL p.1 h1)
    have hp2L : p.2.1 ∉ L := fun h2 ↦ hsumL (by
      have heq := FormalQSeries.mem_posPairs.mp hp
      rw [← heq]; exact L.add_mem hp1L h2)
    have hlt := key_add_lt (hmin₁ p.1 trivial hd0') (hmin₀ p.2 hp2L hy0')
      (by by_contra! h; exact hne' (Prod.ext h.1.symm h.2.symm))
    exact absurd hlt (by
      rw [show PosSupport.add p.1 p.2 = PosSupport.add ν₁ ν₀ from
        Subtype.ext (FormalQSeries.mem_posPairs.mp hp)]
      exact lt_irrefl _)
  have hzero : (d * y).coeff (PosSupport.add ν₁ ν₀) = 0 := by
    rw [hmul]; exact hnL _ hsumL
  exact mul_ne_zero hν₁_ne hν₀_ne (hcoeff.symm.trans hzero)

/-- General transfer of `IsIntegrallyClosed` from `FormalRingQ0 M_hi U hU R` to
`FormalRingQ0Lat L M_hi hL_hi U hU hUL R`. -/
theorem isIntegrallyClosed_formalRingQ0Lat_of {R : Type*} [CommRing R] [IsDomain R]
    (hIC : IsIntegrallyClosed (FormalRingQ0 M_hi U hU R)) :
    IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL R) := by
  let A := FormalRingQ0Lat L M_hi hL_hi U hU hUL R
  let B := FormalRingQ0 M_hi U hU R
  have := isDomain_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
    (U := U) (hU := hU) (hUL := hUL) (R := R)
  have := isDomain_formalRingQ0 (F := F) (M := M_hi) (U := U) (hU := hU) (R := R)
  have := isDomain_formalQSeries (F := F) (M := M_hi) (R := R)
  let g : A →+* FractionRing B := (algebraMap B (FractionRing B)).comp A.subtype
  have hg_inj : Function.Injective g :=
    (IsFractionRing.injective B (FractionRing B)).comp Subtype.coe_injective
  let ι : FractionRing A →+* FractionRing B := IsFractionRing.lift hg_inj
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hι_eq : ι (algebraMap A (FractionRing A) n / algebraMap A (FractionRing A) d) =
        algebraMap B (FractionRing B) n.1 / algebraMap B (FractionRing B) d.1 := by
      rw [map_div₀]
      simp only [ι, IsFractionRing.lift_algebraMap, g, RingHom.comp_apply]; rfl
    rw [hι_eq, div_eq_zero_iff] at hx
    rcases hx with hn0 | hd0'
    · have hnA : n = 0 := Subtype.ext ((injective_iff_map_eq_zero _).mp
        (IsFractionRing.injective B (FractionRing B)) n.1 hn0)
      rw [hnA, map_zero, zero_div]
    · exact absurd (Subtype.ext ((injective_iff_map_eq_zero _).mp
        (IsFractionRing.injective B (FractionRing B)) d.1 hd0')) (nonZeroDivisors.ne_zero hd0)
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  have hxB : IsIntegral B (ι x) := by
    refine ⟨p.map A.subtype, hp_monic.map A.subtype, ?_⟩
    rw [Polynomial.eval₂_map]
    have hev : Polynomial.eval₂ g (ι x) p =
        ι (Polynomial.eval₂ (algebraMap A (FractionRing A)) x p) := by
      rw [Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [ι, g]
    change Polynomial.eval₂ g (ι x) p = 0
    rw [hev, hp_eval, map_zero]
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp hIC hxB
  obtain ⟨n, d, hd0, hx_div⟩ := IsFractionRing.div_surjective (A := A) x
  have hmul_B : d.1 * y = n.1 := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, hy]
    have hdx : algebraMap A (FractionRing A) d * x = algebraMap A (FractionRing A) n := by
      rw [← hx_div, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0)]
    have := congrArg ι hdx
    simpa [ι, g, map_mul] using this
  have hy_mem : y ∈ A := eq_zero_of_notMem_mul_eq
    (fun h ↦ nonZeroDivisors.ne_zero hd0 (Subtype.ext (Subtype.ext h)))
    d.2 n.2 (congrArg Subtype.val hmul_B)
  refine ⟨⟨y, hy_mem⟩, hι_inj ?_⟩
  rw [IsFractionRing.lift_algebraMap]
  exact hy

theorem isIntegrallyClosed_formalRingQ0Lat_of_dvr {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL R) :=
  isIntegrallyClosed_formalRingQ0Lat_of (isIntegrallyClosed_formalRingQ0_of_dvr)

theorem isIntegrallyClosed_formalRingQ0Lat_of_field {K : Type} [Field K] :
    IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL K) :=
  isIntegrallyClosed_formalRingQ0Lat_of (isIntegrallyClosed_formalRingQ0_of_field M_hi U hU K)

/-- Inclusion of `FormalRingQ0Lat L₁` into `FormalRingQ0Lat L₂` when `L₁ ≤ L₂` (for the same
bounding `M_hi`). -/
def formalRingQ0LatIncl {L₁ L₂ : Submodule ℤ F}
    {hL₁ : L₁ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hUL₁ : ∀ u ∈ U, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (h12 : L₁ ≤ L₂) (R : Type*) [CommRing R] :
    FormalRingQ0Lat L₁ M_hi hL₁ U hU hUL₁ R →+* FormalRingQ0Lat L₂ M_hi hL₂ U hU hUL₂ R where
  toFun f := ⟨f.1, fun ν hν ↦ f.2 ν (fun h1 ↦ hν (h12 h1))⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem formalRingQ0LatIncl_injective {L₁ L₂ : Submodule ℤ F}
    {hL₁ : L₁ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hUL₁ : ∀ u ∈ U, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (h12 : L₁ ≤ L₂) (R : Type*) [CommRing R] :
    Function.Injective (formalRingQ0LatIncl (M_hi := M_hi) (hL₁ := hL₁) (hL₂ := hL₂)
      (hU := hU) (hUL₁ := hUL₁) (hUL₂ := hUL₂) h12 R) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : FormalRingQ0Lat L₂ M_hi hL₂ U hU hUL₂ R ↦ z.1) h)

omit [NumberField F] [NumberField.IsTotallyReal F] in
open Classical in
private lemma coeff_mem_pow_maximalIdeal_mvPowerSeries {σ O : Type*} [CommRing O] [IsLocalRing O]
    {f : MvPowerSeries σ O} {n : ℕ} (hf : f ∈ maximalIdeal (MvPowerSeries σ O) ^ n) :
    ∀ α : σ →₀ ℕ, α.degree < n → MvPowerSeries.coeff α f ∈ maximalIdeal O ^ (n - α.degree) := by
  induction n generalizing f with
  | zero => intro α hα; exact absurd hα (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb α hα ↦ ?_)
      (fun x y hx hy α hα ↦ by simpa using add_mem (hx α hα) (hy α hα))
    rw [MvPowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun ⟨p1, p2⟩ hp ↦ ?_
    have hdeg : p1.degree + p2.degree = α.degree := by
      rw [← map_add, (by simpa using hp : p1 + p2 = α)]
    by_cases hp1 : p1 = 0
    · subst hp1; simp only [map_zero, zero_add] at hdeg
      have ha0 : MvPowerSeries.coeff 0 a ∈ maximalIdeal O := by
        simpa [IsLocalRing.mem_maximalIdeal, MvPowerSeries.isUnit_iff_constantCoeff] using ha
      by_cases hαn : α.degree = n
      · rw [show n + 1 - α.degree = 1 by omega, pow_one]; exact Ideal.mul_mem_right _ _ ha0
      · rw [show n + 1 - α.degree = (n - α.degree) + 1 by omega, pow_succ']
        exact Ideal.mul_mem_mul ha0 (hdeg ▸ ih hb p2 (by omega))
    · have : 0 < p1.degree := Nat.pos_of_ne_zero fun h0 ↦ hp1 <| Finsupp.ext fun i ↦
        Nat.eq_zero_of_le_zero <| if hi : i ∈ p1.support then h0 ▸ Finset.single_le_sum
          (fun _ _ ↦ Nat.zero_le _) hi else (Finsupp.notMem_support_iff.mp hi).le
      exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (ih hb p2 (by omega)))

/-- When `L` equals a fractional ideal `M_hi`, `FormalRingQ0Lat L M_hi` is canonically
isomorphic to `FormalRingQ0 M_hi`. -/
def formalRingQ0LatEquiv
    (hEq : L = ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (R : Type*) [CommRing R] :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL R ≃+* FormalRingQ0 M_hi U hU R :=
  { toFun := Subtype.val
    invFun := fun f ↦ ⟨f, fun ν hν ↦ absurd (hEq ▸ ν.2.1) hν⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- Continuous adic lift `AdicCompletion (maximalIdeal R) R →+* FormalRingQ0Lat L ... O`
induced by a local homomorphism `ψ : R →+* FormalRingQ0Lat L ... O`. -/
def formalRingQ0LatAdicLiftHom {R O : Type*}
    [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (ψ : R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) [IsLocalHom ψ] :
    AdicCompletion (maximalIdeal R) R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O :=
  let := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
    (U := U) (hU := hU) (hUL := hUL) (R := O)
  let σ := Fin (Fintype.card (InfinitePlace F))
  let := isAdicComplete_maximalIdeal_mvPowerSeries (σ := σ) (O := O)
  let B : DualPosBasis M_hi := (exists_dualPosBasis M_hi).some
  let emb : FormalRingQ0Lat L M_hi hL_hi U hU hUL O →+* MvPowerSeries σ O :=
    B.embedSeriesHom.comp ((FormalRingQ0 M_hi U hU O).subtype.comp
      (FormalRingQ0Lat L M_hi hL_hi U hU hUL O).subtype)
  have h0 : B.natCoord (PosSupport.zero M_hi).1 = 0 := by
    ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord]
  have hmax : (maximalIdeal R).map (emb.comp ψ) ≤ maximalIdeal (MvPowerSeries _ O) :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      have hr' : ¬ IsUnit (ψ r) := fun hu ↦
        (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hr)) (IsLocalHom.map_nonunit r hu)
      change B.embedSeriesHom (ψ r).1.1 ∈ maximalIdeal _
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
      change ¬ IsUnit (B.embedSeries (ψ r).1.1 0)
      rw [← h0, B.embedSeries_natCoord]
      exact (isUnit_iff_constCoeff_formalRingQ0Lat (ψ r)).not.mp hr'
  let ΦP := adicCompletionLiftHom (maximalIdeal R) _ (emb.comp ψ) hmax
  have happrox (x : AdicCompletion (maximalIdeal R) R) (n : ℕ) :
      ∃ r : R, ΦP x - emb (ψ r) ∈ maximalIdeal (MvPowerSeries _ O) ^ n := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
    refine ⟨r, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    change Ideal.Quotient.mk _ (ΦP x) = Ideal.Quotient.mk _ ((emb.comp ψ) r)
    rw [← adicCompletionLiftHom_of (maximalIdeal R) (maximalIdeal _) (emb.comp ψ) hmax r]
    simp only [ΦP, adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom, RingHom.comp_apply,
      RingHom.coe_coe, AdicCompletion.evalₐ_of, hr]
  let fq (x : AdicCompletion (maximalIdeal R) R) : FormalQSeries F M_hi O :=
    ⟨fun ν ↦ MvPowerSeries.coeff (B.natCoord ν.1) (ΦP x)⟩
  have hfq_emb (x) : B.embedSeriesHom (fq x) = ΦP x := by
    ext α
    by_cases h : ∃ ν : PosSupport M_hi, B.natCoord ν.1 = α
    · obtain ⟨ν, rfl⟩ := h
      change B.embedSeries (fq x) (B.natCoord ν.1) = ΦP x (B.natCoord ν.1)
      rw [B.embedSeries_natCoord]; rfl
    · change B.embedSeries (fq x) α = MvPowerSeries.coeff α (ΦP x)
      rw [B.embedSeries_of_not _ h]; symm
      refine IsHausdorff.haus' (I := maximalIdeal O) _ fun k ↦ SModEq.zero.mpr ?_
      rw [smul_eq_mul, Ideal.mul_top]
      obtain ⟨r, hr⟩ := happrox x (α.degree + 1 + k)
      have h0' : MvPowerSeries.coeff α (emb (ψ r)) = 0 := B.embedSeries_of_not _ h
      exact Ideal.pow_le_pow_right (by omega : k ≤ α.degree + 1 + k - α.degree)
        (by simpa [h0'] using coeff_mem_pow_maximalIdeal_mvPowerSeries hr α (by omega))
  have hfq_inv (x) : fq x ∈ FormalRingQ0 M_hi U hU O := fun u ↦ by
    ext ν
    refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun k ↦ SModEq.sub_mem.mpr ?_
    rw [smul_eq_mul, Ideal.mul_top]
    change (fq x).coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) -
        (fq x).coeff ν ∈ maximalIdeal O ^ k
    dsimp only [fq]
    let α₁ := B.natCoord (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν).1
    let α₂ := B.natCoord ν.1
    obtain ⟨r, hr⟩ := happrox x (max α₁.degree α₂.degree + 1 + k)
    have h1 := coeff_mem_pow_maximalIdeal_mvPowerSeries hr α₁ (by omega)
    have h2 := coeff_mem_pow_maximalIdeal_mvPowerSeries hr α₂ (by omega)
    have heq : MvPowerSeries.coeff α₁ (emb (ψ r)) = MvPowerSeries.coeff α₂ (emb (ψ r)) := by
      change B.embedSeries (ψ r).1.1 _ = B.embedSeries (ψ r).1.1 _
      rw [B.embedSeries_natCoord, B.embedSeries_natCoord]
      exact congrArg (fun s : FormalQSeries F M_hi O ↦ s.coeff ν) ((ψ r).1.2 u)
    simpa [heq] using sub_mem
      (Ideal.pow_le_pow_right (by omega : k ≤ max α₁.degree α₂.degree + 1 + k - α₁.degree) h1)
      (Ideal.pow_le_pow_right (by omega : k ≤ max α₁.degree α₂.degree + 1 + k - α₂.degree) h2)
  have hfq_lat (x) : ∀ ν : PosSupport M_hi, ν.1 ∉ L → (fq x).coeff ν = 0 := fun ν hνL ↦ by
    refine IsHausdorff.haus' (I := maximalIdeal O) _ fun k ↦ SModEq.zero.mpr ?_
    rw [smul_eq_mul, Ideal.mul_top]
    let α := B.natCoord ν.1
    obtain ⟨r, hr⟩ := happrox x (α.degree + 1 + k)
    have h1 := coeff_mem_pow_maximalIdeal_mvPowerSeries hr α (by omega)
    have h0' : MvPowerSeries.coeff α (emb (ψ r)) = 0 := by
      change B.embedSeries (ψ r).1.1 (B.natCoord ν.1) = 0
      rw [B.embedSeries_natCoord]; exact (ψ r).2 ν hνL
    exact Ideal.pow_le_pow_right (by omega : k ≤ α.degree + 1 + k - α.degree)
      (by simpa [h0'] using h1)
  { toFun := fun x ↦ ⟨⟨fq x, hfq_inv x⟩, hfq_lat x⟩
    map_one' := Subtype.ext <| Subtype.ext <| B.embedSeriesHom_injective <| by
      rw [hfq_emb 1, map_one]; exact (map_one B.embedSeriesHom).symm
    map_zero' := Subtype.ext <| Subtype.ext <| B.embedSeriesHom_injective <| by
      rw [hfq_emb 0, map_zero]; exact (map_zero B.embedSeriesHom).symm
    map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <| B.embedSeriesHom_injective <| by
      rw [hfq_emb (x + y), map_add, ← hfq_emb x, ← hfq_emb y]; exact (map_add _ _ _).symm
    map_mul' := fun x y ↦ Subtype.ext <| Subtype.ext <| B.embedSeriesHom_injective <| by
      rw [hfq_emb (x * y), map_mul, ← hfq_emb x, ← hfq_emb y]; exact (map_mul _ _ _).symm }

@[simp]
theorem formalRingQ0LatAdicLiftHom_of {R O : Type*}
    [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (ψ : R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) [IsLocalHom ψ] (r : R) :
    formalRingQ0LatAdicLiftHom ψ (AdicCompletion.of (maximalIdeal R) R r) = ψ r := by
  let := isAdicComplete_maximalIdeal_mvPowerSeries
    (σ := Fin (Fintype.card (InfinitePlace F))) (O := O)
  let B : DualPosBasis M_hi := (exists_dualPosBasis M_hi).some
  refine Subtype.ext <| Subtype.ext <| B.embedSeriesHom_injective ?_
  ext α
  change B.embedSeries (formalRingQ0LatAdicLiftHom ψ (AdicCompletion.of _ R r)).1.1 α =
    B.embedSeries (ψ r).1.1 α
  by_cases h : ∃ ν : PosSupport M_hi, B.natCoord ν.1 = α
  · obtain ⟨ν, rfl⟩ := h
    rw [B.embedSeries_natCoord, B.embedSeries_natCoord]
    change MvPowerSeries.coeff (B.natCoord ν.1)
        (adicCompletionLiftHom _ _ _ _ (AdicCompletion.of _ R r)) = (ψ r).1.1.coeff ν
    rw [adicCompletionLiftHom_of, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      Subring.coe_subtype, Subring.coe_subtype]
    exact B.embedSeries_natCoord (ψ r).1.1 ν
  · rw [B.embedSeries_of_not _ h, B.embedSeries_of_not _ h]

/-- Cusp-chart isomorphism `AdicCompletion (maximalIdeal R) R ≃+* FormalRingQ0Lat ... O`. -/
def cuspChartIsoLat_of_isGRing {R O : Type}
    [CommRing R] [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGRing R]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (ψ : R →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O) [IsLocalHom ψ]
    (hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ))
    (hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral)
    (hfrac : ∀ s : FormalRingQ0Lat L M_hi hL_hi U hU hUL O,
      ∃ a b : AdicCompletion (maximalIdeal R) R,
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a) :
    AdicCompletion (maximalIdeal R) R ≃+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O :=
  letI := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).1
  letI := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).2
  letI := isDomain_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
    (U := U) (hU := hU) (hUL := hUL) (R := O)
  ringEquiv_of_injective_isIntegral_normal_domain_of_frac_surj
    (formalRingQ0LatAdicLiftHom ψ) hinj hint hfrac

end LatticeQSeriesNormality

end Lib.HilbertModularForms.Geometry.Engine
