module

public import Lib.Adelic.Adeles.Basic
public import Lib.BrumerStark.Galois.LocalCyclotomic
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.BrumerStark.Ribet.FiniteIndexIrreducible
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Infinite Cyclotomic Image on Inertia and Projective Infiniteness

Inertia-theoretic results supporting `RibetWrench`:
* `infinite_range_cyclotomicChar_pow_inertia`: for any number field `K ⊆ New.Ω`, any place `A`
  above `v ∣ ℓ`, and any `m > 0`, `g ↦ ε_ℓ(g)^m` takes infinitely many values on `I_A`.
* `isIrreducibleRep_of_no_eigenvector`: converts the vector-level irreducibility predicate into
  `Lib.BrumerStark.Ribet.IsIrreducibleRep`.
* `isProjectivelyInfinite_of_ordinary`: deduces `Lib.BrumerStark.Ribet.IsProjectivelyInfinite`
  for any `ℓ`-ordinary Galois representation of weight `k ≥ 3`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField Matrix

namespace Lib.BrumerStark.Galois

/-- For any number field `K ⊆ New.Ω`, finite place `v ∣ ℓ`, place `A` over `v`, and `m > 0`,
the `m`-th power of the `ℓ`-adic cyclotomic character takes infinitely many values on `I_A`. -/
theorem infinite_range_cyclotomicChar_pow_inertia {ℓ : ℕ} [Fact ℓ.Prime]
    {K : Type} [Field K] [NumberField K] [Algebra K New.Ω]
    {v : New.FinPlace K} (hv : (ℓ : 𝓞 K) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    {m : ℕ} (hm : 0 < m) :
    Set.Infinite (Set.range fun g : New.inertiaGroup Gal(New.Ω/K) A ↦
      (New.cyclotomicChar New.Ω ℓ g.1 : ℤ_[ℓ]) ^ m) := by
  let V := New.LocField (v.below ℚ)
  let W := New.LocField v
  let _ : Algebra V W := (New.locMap (algebraMap ℚ K) rfl).toAlgebra
  obtain ⟨hfin_VW, hnorm_eq⟩ := New.IsPlaceOver.finite_and_localNorm_eq_norm ℚ v
  let d : ℕ := Module.finrank V W
  have hd_pos : 0 < d := Module.finrank_pos
  have hℓ_lt : Valued.v (ℓ : W) < 1 := by
    have h1 : (ℓ : W) = algebraMap K W (algebraMap (𝓞 K) K (ℓ : 𝓞 K)) := by simp
    rw [h1, New.v_algebraMap_eq_intValuation]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mpr hv
  have hunit : ∀ r : ℕ, ∃ g : New.inertiaGroup Gal(New.Ω/K) A,
      ((New.cyclotomicChar New.Ω ℓ g.1 : ℤ_[ℓ]) ^ m : ℚ_[ℓ]) =
        (((1 + (ℓ : ℚ) ^ (r + 1)) ^ (d * m) : ℚ) : ℚ_[ℓ]) := fun r ↦ by
    let q : ℚ := 1 + (ℓ : ℚ) ^ (r + 1)
    have hq_val : Valued.v (q : W) = 1 := by
      have hpow_lt : Valued.v ((ℓ : W) ^ (r + 1)) < 1 := by
        rw [map_pow]
        exact pow_lt_one₀ zero_le hℓ_lt (Nat.succ_ne_zero r)
      have hqW : (q : W) = 1 + (ℓ : W) ^ (r + 1) := by simp [q]
      rw [hqW]
      refine le_antisymm ((Valued.v.map_add_le_max' _ _).trans (max_le (by simp) hpow_lt.le)) ?_
      by_contra hlt
      have h1 : Valued.v (1 : W) ≤ max (Valued.v (1 + (ℓ : W) ^ (r + 1))) (Valued.v (-((ℓ : W) ^ (r + 1)))) := by
        simpa using Valued.v.map_add_le_max' (1 + (ℓ : W) ^ (r + 1)) (-((ℓ : W) ^ (r + 1)))
      rw [Valuation.map_neg, map_one] at h1
      exact (max_lt (not_le.mp hlt) hpow_lt).not_ge h1
    have hq_ne : (q : W) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hq_val; exact zero_ne_one hq_val
    let u : Wˣ := Units.mk0 (q : W) hq_ne
    obtain ⟨g, hg_ine, hg_art⟩ :=
      hA.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(New.Ω/K)) (x := u) hq_val
    refine ⟨⟨g.1, hg_ine⟩, ?_⟩
    have hcyc := cyclotomicChar_artinAt hv u hq_val
    rw [hA.artinAt_eq_of_localArtin_eq hg_art, charLift_mk] at hcyc
    have hloc_norm : (New.localNorm ℚ v u).1 = (q : V) ^ d := by
      have h1 := congrArg Units.val (hnorm_eq u)
      have hqVW : (u : W) = algebraMap V W (q : V) := by
        change (q : W) = (New.locMap (algebraMap ℚ K) rfl) (q : V); rw [map_ratCast]
      rw [h1, Units.coe_map, hqVW, Algebra.norm_algebraMap]
    have hbel := below_rat_eq_placeOfEmb_rat hv
    have hcast_eq : ∀ {v₁ v₂ : New.FinPlace ℚ} (h : v₁ = v₂),
        cast (congrArg New.LocField h) ((q : New.LocField v₁) ^ d) = (q : New.LocField v₂) ^ d := by
      intro v₁ v₂ h; subst h; rfl
    have hcast_norm : cast (congrArg New.LocField hbel) (New.localNorm ℚ v u).1 =
        ((q : New.LocField (New.placeOfEmb (algebraMap ℚ ℚ_[ℓ]))) ^ d) := by
      rw [hloc_norm]; exact hcast_eq hbel
    rw [hcast_norm, map_pow, map_ratCast] at hcyc
    push_cast; rw [hcyc, ← pow_mul]; simp [q]
  choose g hg using hunit
  have hinj : Function.Injective (fun r : ℕ ↦ (New.cyclotomicChar New.Ω ℓ (g r).1 : ℤ_[ℓ]) ^ m) := by
    intro r₁ r₂ heq
    have hQ : (((1 + (ℓ : ℚ) ^ (r₁ + 1)) ^ (d * m) : ℚ) : ℚ_[ℓ]) =
        (((1 + (ℓ : ℚ) ^ (r₂ + 1)) ^ (d * m) : ℚ) : ℚ_[ℓ]) := by
      rw [← hg r₁, ← hg r₂]; exact congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) heq
    have hQ' : (1 + (ℓ : ℚ) ^ (r₁ + 1)) ^ (d * m) = (1 + (ℓ : ℚ) ^ (r₂ + 1)) ^ (d * m) :=
      Rat.cast_injective hQ
    have hstrict : StrictMono (fun r : ℕ ↦ (1 + (ℓ : ℚ) ^ (r + 1)) ^ (d * m)) := fun a b hab ↦ by
      have hℓ1 : (1 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
      have h1 : (1 : ℚ) + (ℓ : ℚ) ^ (a + 1) < 1 + (ℓ : ℚ) ^ (b + 1) := by
        linarith [pow_lt_pow_right₀ hℓ1 (show a + 1 < b + 1 by omega)]
      have hpos : (0 : ℚ) ≤ 1 + (ℓ : ℚ) ^ (a + 1) := by positivity
      exact pow_lt_pow_left₀ h1 hpos (Nat.mul_pos hd_pos hm).ne'
    exact hstrict.injective hQ'
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨r, rfl⟩; exact ⟨g r, rfl⟩)

/-- Vector-level irreducibility of `ρ` implies `Ribet.IsIrreducibleRep` for the `FractionRing O'`
representation `mapGL (algebraMap O' (FractionRing O')) ∘ ρ`. -/
lemma isIrreducibleRep_of_no_eigenvector {F O' : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [CommRing O'] [IsDomain O'] {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}
    (hirr : ∀ w : Fin 2 → FractionRing O', w ≠ 0 →
      ∃ g : Gal(New.Ω/F), ∀ c : FractionRing O', repMatrixK ρ g *ᵥ w ≠ c • w) :
    Ribet.IsIrreducibleRep
      ((Matrix.GeneralLinearGroup.map (algebraMap O' (FractionRing O'))).comp ρ) := by
  let K' := FractionRing O'
  intro W hW
  by_contra hnot
  push Not at hnot
  have hfin2 : Module.finrank K' (Fin 2 → K') = 2 := Module.finrank_fin_fun K'
  have hle : Module.finrank K' W ≤ 2 := by simpa [hfin2] using Submodule.finrank_le W
  have hne0 : Module.finrank K' W ≠ 0 := fun h ↦ hnot.1 (Submodule.finrank_eq_zero.mp h)
  have hne2 : Module.finrank K' W ≠ 2 := fun h ↦
    hnot.2 (Submodule.eq_top_of_finrank_eq (h.trans hfin2.symm))
  have hdim1 : Module.finrank K' W = 1 := by omega
  obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot.1
  have hsp : W = Submodule.span K' {w} := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
    (by rw [hdim1, finrank_span_singleton hw0])).symm
  obtain ⟨g, hg⟩ := hirr w hw0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hW g w hw_mem)
  exact hg c hc.symm

/-- An `ℓ`-ordinary Galois representation of weight `k ≥ 3` with `det(ρ g)^M = ε_ℓ(g)^{(k-1)M}`
has infinite projective image (`Ribet.IsProjectivelyInfinite`). -/
theorem isProjectivelyInfinite_of_ordinary {ℓ : ℕ} [Fact ℓ.Prime]
    {F O' : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {k M : ℕ} (hk : 2 ≤ k) (hM : 0 < M)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}
    (hdet_pow : ∀ g : Gal(New.Ω/F), (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M =
      algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)))
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    {u : O'} {Mat : GL (Fin 2) (FractionRing O')}
    (hord : IsOrdinaryBasisAt ρ A v.q u Mat) :
    Ribet.IsProjectivelyInfinite
      ((Matrix.GeneralLinearGroup.map (algebraMap O' (FractionRing O'))).comp ρ) := by
  let K' := FractionRing O'
  let I := New.inertiaGroup Gal(New.Ω/F) A
  let χ₁ : I →* K'ˣ :=
    { toFun := fun g ↦ Units.map (algebraMap O' K').toMonoidHom (Matrix.GeneralLinearGroup.det (ρ g.1))
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  let χ₂ : I →* K'ˣ := 1
  refine Ribet.isProjectivelyInfinite_of_infinite_eigRatio (I := I) Mat χ₁ χ₂ (fun g ↦ ?_) ?_
  · obtain ⟨h10, h11, -⟩ := hord g.1 g.2.mem_decompGroup
    have h11' : conjByGL Mat (repMatrixK ρ g.1) 1 1 = 1 := h11 g.2
    have hdet : (conjByGL Mat (repMatrixK ρ g.1)).det = (repMatrixK ρ g.1).det := by
      have h1 : (((Mat⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K')).det *
          (Mat : Matrix (Fin 2) (Fin 2) K').det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      simp only [conjByGL, Matrix.det_mul]; rw [mul_right_comm, h1, one_mul]
    have h00 : conjByGL Mat (repMatrixK ρ g.1) 0 0 = (χ₁ g : K') := by
      have hd := hdet
      rw [Matrix.det_fin_two, h10, h11', mul_one, mul_zero, sub_zero] at hd
      rw [hd]; simp [χ₁, repMatrixK, Matrix.det_fin_two]; rfl
    exact ⟨h00, h11', h10⟩
  · have hinf := infinite_range_cyclotomicChar_pow_inertia hv hA (m := (k - 1) * M)
      (Nat.mul_pos (by omega) hM)
    have hφ_inj : Function.Injective ((algebraMap O' K').comp (algebraMap ℤ_[ℓ] O')) :=
      (IsFractionRing.injective O' K').comp Ribet.algebraMap_padicInt_injective_of_dvr
    have hpow_img : Set.Infinite (Set.range fun g : I ↦ (χ₁ g : K') ^ M) := by
      have heq : (fun g : I ↦ (χ₁ g : K') ^ M) =
          ((algebraMap O' K').comp (algebraMap ℤ_[ℓ] O')) ∘
            (fun g : I ↦ (New.cyclotomicChar New.Ω ℓ g.1 : ℤ_[ℓ]) ^ ((k - 1) * M)) := by
        funext g
        change (algebraMap O' K' (ρ g.1 : Matrix (Fin 2) (Fin 2) O').det) ^ M = _
        rw [← map_pow, hdet_pow g.1]; rfl
      rw [heq, Set.range_comp]
      exact hinf.image hφ_inj.injOn
    intro hfin
    have hfin' : (Set.range fun g : I ↦ (χ₁ g : K')).Finite := by
      simpa [χ₂] using hfin
    exact hpow_img ((hfin'.image (· ^ M)).subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩))

end Lib.BrumerStark.Galois
