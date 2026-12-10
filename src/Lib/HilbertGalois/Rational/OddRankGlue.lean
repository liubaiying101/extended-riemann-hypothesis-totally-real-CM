module

public import Lib.GaloisRep.Main.AttachedRepresentations
public import Lib.HilbertGalois.Rational.GlueHelpers
public import Lib.HilbertGalois.Rational.RatTransport
public import Lib.HilbertGalois.Rational.SaitoShintaniDefs
import Lib.GaloisRep.Main.OddRank
import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Gluing `[F : ℚ] ≥ 2` ordinary Galois representations to `F = ℚ` via `OddRank.lean:400`

Consumes `HigherDegreeOrdinaryGaloisRepProp` together with `exists_saitoShintaniLift` and applies
live `New.GaloisRep.exists_attached_of_open_subgroups` (`OddRank.lean:400`) with
`I = New.inertiaGroup Gal(New.Ω/ℚ) A₀` (above `d₀`, unramified in `f` and split in `K_{d_T}` for
`T ≥ d₀`) to glue `{ρ_{K_{d_T}}}` to `Gal(New.Ω/ℚ)` and discharge `RationalOrdinaryGaloisRepProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
  Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Rational

/-- The `[F : ℚ] ≥ 2` ordinary Galois representation pillar (twin of `RationalOrdinaryGaloisRepProp`
for totally real fields `F` with `2 ≤ Module.finrank ℚ F`, discharged by `T-JL + T-SHIM2 + T-BC2`). -/
def HigherDegreeOrdinaryGaloisRepProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ →
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (k : ℕ), Odd k → 3 ≤ k →
    ∀ (𝔫 : (Ideal (𝓞 F))⁰),
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ), Function.Injective ι →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (f : AdelicFn F),
    f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) → f ≠ 0 →
    ∀ (a α : HeightOneSpectrum (𝓞 F) → O'),
    (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) →
    ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) O',
      IsAdicContinuousRep ρ ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
              charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) ∧
      (∀ c : Gal(New.Ω/F), New.IsComplexConj c → (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∃ M : GL (Fin 2) (FractionRing O'), IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) (α v) M)

private lemma rat_absNorm_span_natCast (a : ℕ) : Ideal.absNorm (Ideal.span {(a : 𝓞 ℚ)}) = a := by
  rw [Ideal.absNorm_span_singleton, show Algebra.norm ℤ (a : 𝓞 ℚ) = a from by exact_mod_cast (by rw [Algebra.coe_norm_int]; simp : (Algebra.norm ℤ (a : 𝓞 ℚ) : ℚ) = a), Int.natAbs_natCast]

private lemma rat_absNorm_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  have hp0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot; have hp1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  refine Nat.prime_def_lt'.mpr ⟨by omega, fun a ha2 halt ⟨b, hab⟩ ↦ ?_⟩; rcases v.isPrime.mem_or_mem (by rw [← Nat.cast_mul, ← hab]; exact Ideal.absNorm_mem v.asIdeal : (a : 𝓞 ℚ) * b ∈ v.asIdeal) with hm | hm <;> (have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)); rw [rat_absNorm_span_natCast] at hd) <;> [exact absurd (Nat.le_of_dvd (by omega) hd) (by omega); nlinarith [Nat.le_of_dvd (Nat.pos_of_ne_zero fun hb0 ↦ hp0 (by rw [hab, hb0, mul_zero])) hd]]

private lemma rat_ideal_eq_span_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) : Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 ℚ)} = v.asIdeal :=
  (New.ratPlace (rat_absNorm_prime v)).isMaximal.eq_of_le v.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.absNorm_mem v.asIdeal)))

private lemma continuous_dualGL2 {ℓ : ℕ} [Fact ℓ.Prime] : Continuous (dualGL2 (R := PadicAlgCl ℓ)) := by
  have hf1 : Continuous (fun g : GL (Fin 2) (PadicAlgCl ℓ) ↦ (g⁻¹ : GL (Fin 2) _).val) := Units.continuous_val.comp continuous_inv
  have hf2 : Continuous (Units.val : GL (Fin 2) (PadicAlgCl ℓ) → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := Units.continuous_val
  exact Units.continuous_iff.mpr ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp ((continuous_apply j).comp hf1), continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp ((continuous_apply j).comp hf2)⟩

private lemma dualGL2_charpoly_eq {F : Type*} [Field F] {A B : GL (Fin 2) F} (h : A.val.charpoly = B.val.charpoly) : (dualGL2 A).val.charpoly = (dualGL2 B).val.charpoly := by
  have htr_det (X : GL (Fin 2) F) : (X⁻¹ : GL (Fin 2) F).val.det = (X.val.det)⁻¹ ∧ X.val.det * (X⁻¹ : GL (Fin 2) F).val.trace = X.val.trace := by
    have hdet : X.val.det * (X⁻¹ : GL (Fin 2) F).val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have hch := Matrix.aeval_self_charpoly X.val; rw [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hch
    have hmul := congrArg (· * (X⁻¹ : GL (Fin 2) F).val) hch; simp only [sub_mul, add_mul, zero_mul, sq, Matrix.mul_assoc, Matrix.smul_mul, smul_one_mul] at hmul; rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hmul
    have htr := congrArg Matrix.trace hmul; simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.trace_zero] at htr
    exact ⟨eq_inv_of_mul_eq_one_right hdet, by linear_combination htr + (by norm_num; ring : ((2 : ℕ) : F) * X.val.trace = X.val.trace + X.val.trace)⟩
  have htr : A.val.trace = B.val.trace := by simpa [Matrix.charpoly_fin_two] using congrArg (·.coeff 1) h
  have hdet : A.val.det = B.val.det := by simpa [Matrix.charpoly_fin_two] using congrArg (·.coeff 0) h
  have hA0 : A.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit).ne_zero
  change ((A⁻¹ : GL (Fin 2) F).valᵀ).charpoly = ((B⁻¹ : GL (Fin 2) F).valᵀ).charpoly
  rw [Matrix.charpoly_transpose, Matrix.charpoly_transpose, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, mul_left_cancel₀ hA0 ((htr_det A).2.trans (htr.trans (hdet ▸ (htr_det B).2.symm))), (htr_det A).1, (htr_det B).1, hdet]

private lemma isTraceNondeg_dualGL2 {k G : Type} [Field k] [Group G] {r : G →* GL (Fin 2) k} (hr : New.IsTraceNondeg r) : New.IsTraceNondeg (dualGL2.comp r) := by
  intro x hx htr; let T : Matrix (Fin 2) (Fin 2) k →ₗ[k] Matrix (Fin 2) (Fin 2) k := ⟨⟨Matrix.transpose, Matrix.transpose_add⟩, fun c M ↦ Matrix.transpose_smul c M⟩
  have hxT : xᵀ ∈ Submodule.span k (Set.range fun g : G ↦ (r g : Matrix (Fin 2) (Fin 2) k)) := by
    refine Submodule.span_mono ?_ ((Submodule.map_span T _).symm ▸ Submodule.mem_map_of_mem hx)
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g⁻¹, by dsimp [T, dualGL2]; rw [Matrix.transpose_transpose, ← map_inv]⟩
  have hxT0 : xᵀ = 0 := hr xᵀ hxT fun g ↦ by
    have hg : ((dualGL2 (r g⁻¹)).valᵀ * xᵀ).trace = 0 := by rw [← Matrix.transpose_mul, Matrix.trace_transpose]; exact htr g⁻¹
    have h_eq : (dualGL2 (r g⁻¹)).valᵀ = (r g).val := by dsimp [dualGL2]; rw [Matrix.transpose_transpose, ← map_inv, inv_inv]
    rwa [h_eq, Matrix.trace_mul_comm] at hg
  simpa using congrArg Matrix.transpose hxT0

private lemma realQuad_fixingSubgroup_props (d : ℕ) (hd : d.Prime) :
    (realQuadField d).fixingSubgroup.IsOpen ∧ (realQuadField d).fixingSubgroup.Normal ∧ (realQuadField d).fixingSubgroup.index = 2 ∧ Continuous (realQuadField d).fixingSubgroupEquiv := by
  have h_res : Topology.IsOpenEmbedding (AlgEquiv.restrictScalarsHom ℚ : Gal(New.Ω / realQuadField d) →* Gal(New.Ω/ℚ)) := New.isOpenEmbedding_galois_restrict _ fun _ _ ↦ rfl
  have h_rng : (AlgEquiv.restrictScalarsHom ℚ : Gal(New.Ω / realQuadField d) →* Gal(New.Ω/ℚ)).range = (realQuadField d).fixingSubgroup := by
    rw [New.range_eq_fixingSubgroup_of_smul_eq_smul _ fun _ _ ↦ rfl]; ext g
    simp only [_root_.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx ↦ h x ⟨⟨x, hx⟩, rfl⟩, fun h y hy ↦ by obtain ⟨x, rfl⟩ := hy; exact h x.1 x.2⟩
  have h_idx : (realQuadField d).fixingSubgroup.index = 2 := by rw [← h_rng, New.index_range_eq_finrank_of_smul_eq_smul _ fun _ _ ↦ rfl, finrank_realQuadField_of_prime hd]
  exact ⟨h_rng ▸ h_res.isOpen_range, Subgroup.normal_of_index_eq_two h_idx, h_idx, h_res.continuous_iff.2 continuous_subtypeVal⟩

private lemma exists_above_props {d : ℕ} (hd : d.Prime) {v : HeightOneSpectrum (𝓞 ℚ)} {A : ValuationSubring New.Ω} (hA : New.IsPlaceOver A v) :
    ∃ w : HeightOneSpectrum (𝓞 (realQuadField d)), New.IsPlaceOver A w ∧ New.FinPlace.below ℚ w = v ∧
      (∀ (n : ℕ), (n : 𝓞 (realQuadField d)) ∈ w.asIdeal ↔ (n : 𝓞 ℚ) ∈ v.asIdeal) ∧
      (∀ 𝔫 : (Ideal (𝓞 ℚ))⁰, ¬ v.asIdeal ∣ 𝔫.1 → ¬ w.asIdeal ∣ (liftLevel d 𝔫).1) ∧
      (New.decompGroup Gal(New.Ω/ℚ) A ≤ (realQuadField d).fixingSubgroup → Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal) := by
  obtain ⟨w, hw, hw_below⟩ := hA.exists_above (L := realQuadField d)
  refine ⟨w, hw, hw_below, fun n ↦ by rw [← hw_below]; exact Iff.symm (by change algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)) (n : 𝓞 ℚ) ∈ w.asIdeal ↔ _; rw [map_natCast]),
    fun 𝔫 hndvd hdvd ↦ hndvd (Ideal.dvd_iff_le.mpr fun x hx ↦ by have hx' : algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)) x ∈ w.asIdeal := Ideal.dvd_iff_le.mp hdvd (Ideal.mem_map_of_mem _ hx); rwa [← hw_below]),
    fun hdec ↦ ?_⟩
  let U := (realQuadField d).fixingSubgroup; have : Fact U.IsOpen := ⟨(realQuad_fixingSubgroup_props d hd).1⟩; let L := New.fixedFieldOf U; let e : realQuadField d ≃ₐ[ℚ] L := IntermediateField.equivOfEq (New.fixedFieldOf_fixingSubgroup _).symm
  obtain ⟨wL, hwL, -⟩ := hA.exists_above (L := L); let w' := New.FinPlace.comap e.toRingHom wL; have hw' : New.IsPlaceOver A w' := fun x ↦ by change A.valuation (algebraMap L New.Ω (NumberField.RingOfIntegers.mapRingHom e.toRingHom x)) < 1 ↔ _; rw [hwL]; rfl
  change New.FinPlace.q w = New.FinPlace.q v; rw [hw.unique hw', show New.FinPlace.q w' = Ideal.absNorm w'.asIdeal from rfl, Ideal.absNorm_apply, Submodule.cardQuot_apply, ← ((hA.ramification_in_tower U hwL).1 hdec).1]
  let eO := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv; let q : (𝓞 (realQuadField d) ⧸ w'.asIdeal) → (𝓞 L ⧸ wL.asIdeal) := Ideal.quotientMap wL.asIdeal eO.toRingHom fun _ hx ↦ hx
  have hbij : Function.Bijective q := ⟨fun x y hxy ↦ by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y; exact Ideal.Quotient.eq.mpr ((Ideal.Quotient.eq.mp hxy : eO (x - y) ∈ wL.asIdeal)),
    fun y ↦ by obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ (eO.symm y), show Ideal.Quotient.mk wL.asIdeal (eO (eO.symm y)) = Ideal.Quotient.mk wL.asIdeal y from congrArg _ (eO.apply_symm_apply y)⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective q hbij)).trans (by rw [← Submodule.cardQuot_apply wL.asIdeal, ← Ideal.absNorm_apply])

/-- Restricting the contragredient semisimplification of `ρ_d` to `N_d = (realQuadField d).fixingSubgroup`
gives a representation attached to `ratAttachedPoly` along `N_d.subtype`, unramified off `N ℓ d`. -/
theorem exists_attached_on_fixingSubgroup {ℓ d k T : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    (hℓ_odd : Odd ℓ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hsplit : IsSplittingPrime (Ideal.absNorm 𝔫.1) ℓ T d)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (a : HeightOneSpectrum (𝓞 ℚ) → O')
    (hι_compat : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      New.PadicIso.ιℓ (ι (a v)) = j (a v) ∧
      New.PadicIso.ιℓ (ι (charOnIdeal ψ v.asIdeal)) = j (charOnIdeal ψ v.asIdeal))
    (ρ_d : Gal(New.Ω / realQuadField d) →* GL (Fin 2) O') (hcont : IsAdicContinuousRep ρ_d)
    (hunram : ∀ w : HeightOneSpectrum (𝓞 (realQuadField d)),
      ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 → (ℓ : 𝓞 (realQuadField d)) ∉ w.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A w →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω / realQuadField d) A, ρ_d g = 1)
    (htr : ∀ w : HeightOneSpectrum (𝓞 (realQuadField d)),
      ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 → (ℓ : 𝓞 (realQuadField d)) ∉ w.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A w →
        ∀ σ : Gal(New.Ω / realQuadField d), New.IsFrob A (Ideal.absNorm w.asIdeal) σ →
          Matrix.trace (ρ_d σ : Matrix (Fin 2) (Fin 2) O') = liftedEigenvalue k 𝔫 ψ a d w)
    (hdet : ∀ w : HeightOneSpectrum (𝓞 (realQuadField d)),
      ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 → (ℓ : 𝓞 (realQuadField d)) ∉ w.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A w →
        ∀ σ : Gal(New.Ω / realQuadField d), New.IsFrob A (Ideal.absNorm w.asIdeal) σ →
          (ρ_d σ : Matrix (Fin 2) (Fin 2) O').det =
            charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal * (Ideal.absNorm w.asIdeal : O') ^ (k - 1)) :
    ∃ ρ_N : (realQuadField d).fixingSubgroup →* GL (Fin 2) (PadicAlgCl ℓ),
      New.GaloisRep.Attached (ratAttachedPoly k 𝔫 ι ψ a) ρ_N (realQuadField d).fixingSubgroup.subtype ∧
      (∀ g : (realQuadField d).fixingSubgroup,
        (ρ_N g).val.charpoly =
          (dualGL2 (Matrix.GeneralLinearGroup.map j.toRingHom
            (ρ_d ((realQuadField d).fixingSubgroupEquiv g)))).val.charpoly) ∧
      ((∀ g : (realQuadField d).fixingSubgroup,
          ρ_N g = dualGL2 (Matrix.GeneralLinearGroup.map j.toRingHom
            (ρ_d ((realQuadField d).fixingSubgroupEquiv g)))) ∨
        ∃ Q : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : (realQuadField d).fixingSubgroup,
          (Q * ρ_N g * Q⁻¹).val 1 0 = 0 ∧ (Q * ρ_N g * Q⁻¹).val 0 1 = 0) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 ℚ) ∉ v.asIdeal →
        (d : 𝓞 ℚ) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ s (hs : s ∈ (realQuadField d).fixingSubgroup),
            s ∈ New.inertiaGroup Gal(New.Ω/ℚ) A → ρ_N ⟨s, hs⟩ = 1) := by
  have := hℓ_odd; have := hk_odd; have := hk3; obtain ⟨hN_open, -, -, hEq_cont⟩ := realQuad_fixingSubgroup_props d hsplit.1
  let r : (realQuadField d).fixingSubgroup →* GL (Fin 2) (PadicAlgCl ℓ) := (dualGL2.comp (Matrix.GeneralLinearGroup.map j.toRingHom)).comp (ρ_d.comp (realQuadField d).fixingSubgroupEquiv.toMonoidHom)
  obtain ⟨ρ_N, hρ_cont, hρ_nd, hρ_char, hρ_ker, hρ_ss⟩ := exists_semisimplification_2d r (continuous_dualGL2.comp ((continuous_of_isAdicContinuousRep j hcont).comp hEq_cont))
  refine ⟨ρ_N, ⟨hρ_cont, hρ_nd, hN_open.isOpenMap_subtypeVal, fun η hη ↦ ?_⟩, hρ_char, hρ_ss.imp (fun h g ↦ congrArg (· g) h) id, fun v hv_ndvd hv_ℓ hvd A hA s hs hs_in ↦ hρ_ker ⟨s, hs⟩ ?_⟩
  · have h_not_mem (m : ℕ) (hm : m ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite, (m : 𝓞 ℚ) ∉ v.asIdeal :=
      (Ideal.finite_factors (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hm : Ideal.span {(m : 𝓞 ℚ)} ≠ ⊥)).eventually_cofinite_notMem.mono fun v hv hm' ↦ hv (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm')))
    filter_upwards [New.eventually_mostFrobenii ((Ideal.finite_factors (nonZeroDivisors.ne_zero 𝔫.2)).eventually_cofinite_notMem.and ((h_not_mem ℓ (Fact.out : ℓ.Prime).ne_zero).and (h_not_mem d hsplit.1.ne_zero))) fun _ ↦ id] with y ⟨hyN, hyℓ, hyd⟩ x hx i
    change (x : Gal(New.Ω/ℚ)) = y.frob at hx
    have h_iner := inertiaGroup_le_fixingSubgroup_of_ne hsplit.1 hsplit.2.2.1 y.prime_q (fun h ↦ hyd (h ▸ Ideal.absNorm_mem y.place.asIdeal)) (Ideal.absNorm_mem y.place.asIdeal) y.isPlaceOver
    have h_dec := y.isPlaceOver.decompGroup_le y.isFrob_inv hN_open h_iner ((realQuadField d).fixingSubgroup.inv_mem (hx ▸ x.prop))
    obtain ⟨w, hw, hw_below, hw_nat, hw_ndvd, hw_norm⟩ := exists_above_props hsplit.1 y.isPlaceOver; have h_norm_eq := hw_norm h_dec; let g_inv := (realQuadField d).fixingSubgroupEquiv x⁻¹
    have hg_frob : New.IsFrob y.valuationSubring (Ideal.absNorm w.asIdeal) g_inv := by change New.IsFrob y.valuationSubring (Ideal.absNorm w.asIdeal) ((x⁻¹ : (realQuadField d).fixingSubgroup).val); rw [h_norm_eq, Subgroup.coe_inv, hx]; exact y.isFrob_inv
    have h_map (M : GL (Fin 2) O') : (Matrix.GeneralLinearGroup.map j.toRingHom M : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = M.val.map j.toRingHom := rfl
    have hchar_eq : (ρ_N x).val.charpoly = (ratAttachedPoly k 𝔫 ι ψ a y.place).map New.PadicIso.ιℓ.toRingHom := by
      rw [hρ_char x]; change ((Matrix.GeneralLinearGroup.map j.toRingHom (ρ_d ((realQuadField d).fixingSubgroupEquiv x)))⁻¹.valᵀ).charpoly = _
      rw [Matrix.charpoly_transpose, ← map_inv, ← map_inv ρ_d, ← map_inv, h_map, Matrix.charpoly_map, Matrix.charpoly_fin_two,
        htr w (hw_ndvd _ (not_dvd_dLevel hsplit.1.ne_zero hyN hyd)) ((hw_nat ℓ).not.mpr hyℓ) y.valuationSubring hw g_inv hg_frob, hdet w (hw_ndvd _ (not_dvd_dLevel hsplit.1.ne_zero hyN hyd)) ((hw_nat ℓ).not.mpr hyℓ) y.valuationSubring hw g_inv hg_frob,
        show liftedEigenvalue k 𝔫 ψ a d w = a y.place by simp [liftedEigenvalue, hw_below, h_norm_eq], charOnIdeal_liftChar d 𝔫 ψ w (hw_ndvd 𝔫 hyN), h_norm_eq, rat_ideal_eq_span_absNorm]
      simp [ratAttachedPoly, (hι_compat y.place).1, (hι_compat y.place).2]
    rw [hchar_eq, sub_self, coeff_zero, norm_zero]; exact hη.le
  · obtain ⟨w, hw, _, hw_nat, hw_ndvd, _⟩ := exists_above_props hsplit.1 hA
    simp [r, hunram w (hw_ndvd _ (not_dvd_dLevel hsplit.1.ne_zero hv_ndvd hvd)) ((hw_nat ℓ).not.mpr hv_ℓ) A hw ((realQuadField d).fixingSubgroupEquiv ⟨s, hs⟩) ⟨hs_in.1, fun z hz ↦ hs_in.2 z hz⟩]

private structure SplitRepData {ℓ k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (a α : HeightOneSpectrum (𝓞 ℚ) → O') (T : ℕ) where
  (d : ℕ) (hd : IsSplittingPrime (Ideal.absNorm 𝔫.1) ℓ T d) (ρ_d : Gal(New.Ω / realQuadField d) →* GL (Fin 2) O') (ρ_N : (realQuadField d).fixingSubgroup →* GL (Fin 2) (PadicAlgCl ℓ))
  (att : New.GaloisRep.Attached (ratAttachedPoly k 𝔫 ι ψ a) ρ_N (realQuadField d).fixingSubgroup.subtype)
  (char : ∀ g, (ρ_N g).val.charpoly = (dualGL2 (Matrix.GeneralLinearGroup.map j.toRingHom (ρ_d ((realQuadField d).fixingSubgroupEquiv g)))).val.charpoly)
  (ss : (∀ g, ρ_N g = dualGL2 (Matrix.GeneralLinearGroup.map j.toRingHom (ρ_d ((realQuadField d).fixingSubgroupEquiv g)))) ∨ ∃ Q : GL (Fin 2) (PadicAlgCl ℓ), ∀ g, (Q * ρ_N g * Q⁻¹).val 1 0 = 0 ∧ (Q * ρ_N g * Q⁻¹).val 0 1 = 0)
  (unram : ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 ℚ) ∉ v.asIdeal → (d : 𝓞 ℚ) ∉ v.asIdeal → ∀ (A : ValuationSubring New.Ω), New.IsPlaceOver A v → ∀ s (hs : s ∈ (realQuadField d).fixingSubgroup), s ∈ New.inertiaGroup Gal(New.Ω/ℚ) A → ρ_N ⟨s, hs⟩ = 1)
  (frob : ∀ w : HeightOneSpectrum (𝓞 (realQuadField d)), ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 → (ℓ : 𝓞 (realQuadField d)) ∉ w.asIdeal → ∀ (A : ValuationSubring New.Ω), New.IsPlaceOver A w → ∀ σ, New.IsFrob A (Ideal.absNorm w.asIdeal) σ → Matrix.trace (ρ_d σ : Matrix (Fin 2) (Fin 2) O') = liftedEigenvalue k 𝔫 ψ a d w ∧ (ρ_d σ : Matrix (Fin 2) (Fin 2) O').det = charOnIdeal (liftChar d 𝔫 ψ) w.asIdeal * (Ideal.absNorm w.asIdeal : O') ^ (k - 1))
  (odd : ∀ c : Gal(New.Ω / realQuadField d), New.IsComplexConj c → (ρ_d c : Matrix (Fin 2) (Fin 2) O').det = -1)
  (ord : ∀ w : HeightOneSpectrum (𝓞 (realQuadField d)), (ℓ : 𝓞 (realQuadField d)) ∈ w.asIdeal → ∀ (A : ValuationSubring New.Ω), New.IsPlaceOver A w → ∃ M, IsOrdinaryBasisAt ρ_d A (Ideal.absNorm w.asIdeal) (liftedUValue d α w) M)

private lemma exists_splitting_rep (hLift : SaitoShintaniLiftProp) (hHigh : HigherDegreeOrdinaryGaloisRepProp) {ℓ k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    (hℓ_odd : Odd ℓ) (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 ℚ))⁰) (hℓ_dvd : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (f : AdelicFn ℚ)
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0) (a α : HeightOneSpectrum (𝓞 ℚ) → O')
    (hι_compat : ∀ v : HeightOneSpectrum (𝓞 ℚ), New.PadicIso.ιℓ (ι (a v)) = j (a v) ∧ New.PadicIso.ιℓ (ι (charOnIdeal ψ v.asIdeal)) = j (charOnIdeal ψ v.asIdeal))
    (hT : ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hU : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hord : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → IsUnit (α v)) (T : ℕ) : Nonempty (SplitRepData (k := k) 𝔫 ι j ψ a α T) := by
  obtain ⟨d, hd⟩ := exists_splittingPrime (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero 𝔫.2)) (Fact.out : ℓ.Prime) T
  have : NumberField.IsTotallyReal (realQuadField d) := isTotallyReal_realQuadField hd.1.pos
  obtain ⟨f_d, hf_d, hf_d0, hT_d, hU_d⟩ := hLift hℓ_odd hk_odd hk3 𝔫 hℓ_dvd hd ι hι ψ f hf hf0 a α hT hU hord
  have hℓ_rat (w : HeightOneSpectrum (𝓞 (realQuadField d))) (hw : (ℓ : 𝓞 (realQuadField d)) ∈ w.asIdeal) : (ℓ : 𝓞 ℚ) ∈ (New.FinPlace.below ℚ w).asIdeal := by change algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)) (ℓ : 𝓞 ℚ) ∈ w.asIdeal; rwa [map_natCast]
  obtain ⟨ρ_d, hcont, hunram, htr, hdet, hodd, hord_rep⟩ := hHigh ℓ hℓ_odd (realQuadField d) (by rw [finrank_realQuadField_of_prime hd.1]) k hk_odd hk3 (liftLevel d (dLevel d 𝔫))
    (fun w hw ↦ (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (by obtain ⟨K, hK⟩ := hℓ_dvd _ (hℓ_rat w hw); rw [hK]; exact Ideal.mul_le_left))).trans (liftLevel_dvd_liftLevel_dLevel d 𝔫))
    O' ι hι (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ)) f_d hf_d hf_d0 (liftedEigenvalue k 𝔫 ψ a d) (liftedUValue d α) hT_d hU_d (fun w hw ↦ hord _ (hℓ_rat w hw))
  obtain ⟨ρ_N, hAtt, hchar, hss, h_unramN⟩ := exists_attached_on_fixingSubgroup hℓ_odd hk_odd hk3 𝔫 hd ι j ψ a hι_compat ρ_d hcont hunram htr (fun w hw hl A hA σ hσ ↦ by rw [hdet w hw hl A hA σ hσ, charOnIdeal_liftChar_dLevel d 𝔫 ψ w hw])
  exact ⟨⟨d, hd, ρ_d, ρ_N, hAtt, hchar, hss, h_unramN, fun w hn hl A hA σ hσ ↦ ⟨htr w hn hl A hA σ hσ, by rw [hdet w hn hl A hA σ hσ, charOnIdeal_liftChar_dLevel d 𝔫 ψ w hn]⟩, hodd, hord_rep⟩⟩

open scoped Pointwise in
/-- Gluing `{ρ_{K_{d_T}}}` via `New.GaloisRep.exists_attached_of_open_subgroups`
(`OddRank.lean:400`) with `I = inertiaGroup Gal(New.Ω/ℚ) A₀` at `d₀`. -/
theorem exists_glued_padic_rep (hLift : SaitoShintaniLiftProp) (hHigh : HigherDegreeOrdinaryGaloisRepProp)
    {ℓ k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] (hℓ_odd : Odd ℓ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (hℓ_dvd : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (f : AdelicFn ℚ)
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    (a α : HeightOneSpectrum (𝓞 ℚ) → O')
    (hι_compat : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      New.PadicIso.ιℓ (ι (a v)) = j (a v) ∧
      New.PadicIso.ιℓ (ι (charOnIdeal ψ v.asIdeal)) = j (charOnIdeal ψ v.asIdeal))
    (hT : ∀ v : HeightOneSpectrum (𝓞 ℚ), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hU : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hord : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ R : New.GalRep ℓ ℚ (Fin 2), New.GaloisRep.Attached (ratAttachedPoly k 𝔫 ι ψ a) R := by
  have mk_rep := exists_splitting_rep hLift hHigh hℓ_odd hk_odd hk3 𝔫 hℓ_dvd ι hι j ψ f hf hf0 a α hι_compat hT hU hord
  let s₀ := (mk_rep 0).some; let s_data (T : ℕ) := (mk_rep (max T s₀.d)).some; let N₀ := (realQuadField s₀.d).fixingSubgroup
  have : N₀.Normal := (realQuad_fixingSubgroup_props s₀.d s₀.hd.1).2.1; have : ∀ T, (realQuadField (s_data T).d).fixingSubgroup.Normal := fun T ↦ (realQuad_fixingSubgroup_props (s_data T).d (s_data T).hd.1).2.1
  let v₀ := New.ratPlace s₀.hd.1; let A₀ := New.placeOver v₀; have hA₀ := New.FinPlace.isPlaceOver_placeOver v₀
  obtain ⟨i₀, hi₀_in, hi₀_not⟩ := exists_inertia_notMem_fixingSubgroup_at_d s₀.hd.1 s₀.hd.2.2.1 (Ideal.subset_span rfl : (s₀.d : 𝓞 ℚ) ∈ v₀.asIdeal) hA₀
  have h_gen : ∀ H : Subgroup Gal(New.Ω/ℚ), (New.inertiaGroup Gal(New.Ω/ℚ) A₀ : Set Gal(New.Ω/ℚ)) ⊆ H → ∀ g, ∃ h ∈ H, g * h ∈ N₀ := fun H hIH g ↦ by
    by_cases hg : g ∈ N₀; · exact ⟨1, H.one_mem, by simpa using hg⟩
    · refine ⟨i₀, hIH hi₀_in, ?_⟩
      classical
      have hcard : Nat.card (Gal(New.Ω/ℚ) ⧸ N₀) = 2 := (realQuad_fixingSubgroup_props s₀.d s₀.hd.1).2.2.1; let : Fintype (Gal(New.Ω/ℚ) ⧸ N₀) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by omega))
      have hne1 (x y : Gal(New.Ω/ℚ) ⧸ N₀) (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by by_contra hxy; have h3 := Finset.card_le_univ ({1, x, y} : Finset (Gal(New.Ω/ℚ) ⧸ N₀)); rw [Finset.card_insert_of_notMem (by simp [hx.symm, hy.symm]), Finset.card_pair hxy, ← Nat.card_eq_fintype_card, hcard] at h3; omega
      have hsq : (QuotientGroup.mk i₀ : Gal(New.Ω/ℚ) ⧸ N₀) ^ 2 = 1 := by simpa [← Nat.card_eq_fintype_card, hcard] using pow_card_eq_one (x := (QuotientGroup.mk i₀ : Gal(New.Ω/ℚ) ⧸ N₀))
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hne1 _ _ (mt (QuotientGroup.eq_one_iff _).mp hg) (mt (QuotientGroup.eq_one_iff _).mp hi₀_not), ← QuotientGroup.mk_mul, ← sq, QuotientGroup.mk_pow, hsq]
  have h_kill : ∀ s ∈ (New.inertiaGroup Gal(New.Ω/ℚ) A₀ : Set Gal(New.Ω/ℚ)), ∀ (c : Gal(New.Ω/ℚ)) (T : ℕ), ∃ h_mem : c * s * c⁻¹ ∈ (realQuadField (s_data T).d).fixingSubgroup, (s_data T).ρ_N ⟨c * s * c⁻¹, h_mem⟩ = 1 := fun s hs c T ↦ by
    have hne : s₀.d ≠ (s_data T).d := (lt_of_le_of_lt (le_max_right T s₀.d) (s_data T).hd.2.1).ne
    have h_iner := inertiaGroup_le_fixingSubgroup_of_ne (s_data T).hd.1 (s_data T).hd.2.2.1 s₀.hd.1 hne (Ideal.subset_span rfl) (hA₀.smul c)
    have h_not_mem (m : ℕ) (hm : s₀.d ≠ m) (hm_prime : m.Prime) : (m : 𝓞 ℚ) ∉ v₀.asIdeal := fun hmem ↦ by
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)); change New.FinPlace.q v₀ ∣ _ at hdvd; rw [New.q_ratPlace s₀.hd.1, rat_absNorm_span_natCast] at hdvd; exact hm (hm_prime.dvd_iff_eq s₀.hd.1.ne_one |>.mp hdvd).symm
    have hv₀_n : ¬ v₀.asIdeal ∣ 𝔫.1 := fun hdvd ↦ s₀.hd.2.2.2.1 <| by have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd); change New.FinPlace.q v₀ ∣ _ at hd; rwa [New.q_ratPlace s₀.hd.1] at hd
    exact ⟨h_iner (hs.conj c), (s_data T).unram v₀ hv₀_n (h_not_mem ℓ s₀.hd.2.2.2.2.1 Fact.out) (h_not_mem (s_data T).d hne (s_data T).hd.1) (c • A₀) (hA₀.smul c) _ (h_iner (hs.conj c)) (hs.conj c)⟩
  have h_frob : ∀ (y : New.FinPlace ℚ) (A : New.ClosurePlace) (s : Gal(New.Ω/ℚ)), y.q.Prime → New.IsPlaceOver A y → New.IsFrob A y.q s → ∃ T : ℕ, s ∈ (realQuadField (s_data T).d).fixingSubgroup :=
    fun y A s hy hA hs ↦ ⟨y.q, decompGroup_le_fixingSubgroup_of_split (s_data y.q).hd.1 (s_data y.q).hd.2.2.1 hy (lt_of_le_of_lt (le_max_left y.q s₀.d) (s_data y.q).hd.2.1).ne
      (if hy2 : y.q = 2 then Or.inl hy2 else Or.inr ((s_data y.q).hd.2.2.2.2.2.2 y.q hy (hy.odd_of_ne_two hy2) (Or.inl (le_max_left _ _)))) (Ideal.absNorm_mem y.asIdeal) hA hs.mem_decompGroup⟩
  exact New.GaloisRep.exists_attached_of_open_subgroups s₀.att (fun T ↦ (realQuad_fixingSubgroup_props (s_data T).d (s_data T).hd.1).1) (fun T ↦ (s_data T).att) h_gen h_kill h_frob

/-- The `F = ℚ` specialization (`RatOrdinaryGaloisRepProp`) from `SaitoShintaniLiftProp` + `HigherDegreeOrdinaryGaloisRepProp`. -/
theorem rationalOrdinaryGaloisRep_of_rat (hLift : SaitoShintaniLiftProp) (hHigh : HigherDegreeOrdinaryGaloisRepProp) :
    RatOrdinaryGaloisRepProp := by
  intro ℓ _ hℓ_odd k hk_odd hk3 𝔫 hℓ_dvd O' _ _ _ _ _ ι hι ψ f hf hf0 a α hT hU hord; have : New.ThePrime ℓ := ⟨⟩
  have : Countable (HeightOneSpectrum (𝓞 ℚ)) := Function.Injective.countable (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal) fun v w h ↦ by
    have h_eq (u : HeightOneSpectrum (𝓞 ℚ)) : u = New.ratPlace (rat_absNorm_prime u) := u.ext (rat_ideal_eq_span_absNorm u).symm
    rw [h_eq v, h_eq w]; exact HeightOneSpectrum.ext (congrArg (fun n : ℕ ↦ Ideal.span {(n : 𝓞 ℚ)}) h)
  obtain ⟨j, ιp, hj_compat⟩ := exists_padicIso_compatible ι hι (((Set.countable_range a).union (Set.countable_range fun v : HeightOneSpectrum (𝓞 ℚ) ↦ charOnIdeal ψ v.asIdeal)).union (Set.countable_range α))
  let : New.PadicIso ℓ := ιp; have hι_compat (v : HeightOneSpectrum (𝓞 ℚ)) : New.PadicIso.ιℓ (ι (a v)) = j (a v) ∧ New.PadicIso.ιℓ (ι (charOnIdeal ψ v.asIdeal)) = j (charOnIdeal ψ v.asIdeal) := ⟨hj_compat _ (Or.inl (Or.inl ⟨v, rfl⟩)), hj_compat _ (Or.inl (Or.inr ⟨v, rfl⟩))⟩
  obtain ⟨R_geom, hR_geom⟩ := exists_glued_padic_rep hLift hHigh hℓ_odd hk_odd hk3 𝔫 hℓ_dvd ι hι j ψ f hf hf0 a α hι_compat hT hU hord; let R : New.GalRep ℓ ℚ (Fin 2) := dualGL2.comp R_geom
  have hj_inj : Function.Injective j := by
    rw [← RingHom.coe_coe, RingHom.injective_iff_ker_eq_bot]; refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hx0 ↦ ?_
    have hint := (Algebra.IsIntegral.of_finite ℤ_[ℓ] O').isIntegral x; classical
    have hex : ∃ n, ∃ p : ℤ_[ℓ][X], p.Monic ∧ p.natDegree = n ∧ Polynomial.aeval x p = 0 := ⟨hint.choose.natDegree, hint.choose, hint.choose_spec.1, rfl, hint.choose_spec.2⟩
    obtain ⟨p, hp_mon, hp_deg, hp_ev⟩ := Nat.find_spec hex
    have hp0 : p.coeff 0 ≠ 0 := fun hc0 ↦ by
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0; have hq_mon : q.Monic := Polynomial.monic_X.of_mul_monic_left (hq ▸ hp_mon)
      have hmul : Polynomial.aeval x (Polynomial.X * q : ℤ_[ℓ][X]) = 0 := hq ▸ hp_ev; rw [map_mul, Polynomial.aeval_X] at hmul
      have : 0 < p.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by rw [Polynomial.eq_one_of_monic_natDegree_zero hp_mon h0, AddMonoidAlgebra.coeff_one_zero] at hc0; exact one_ne_zero hc0
      exact Nat.find_min hex (by rw [← hp_deg, hq, Polynomial.natDegree_X_mul hq_mon.ne_zero]; omega) ⟨q, hq_mon, rfl, (mul_eq_zero.mp hmul).resolve_left hx0⟩
    have h0 : algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (p.coeff 0) = 0 := by
      have hjx : j x = 0 := RingHom.mem_ker.mp hx; have hev := congrArg j hp_ev
      rw [map_zero, ← Polynomial.aeval_algHom_apply, hjx, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hev; exact hev
    exact hp0 (((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp Subtype.coe_injective) (h0.trans (map_zero _).symm))
  have hj_closed : IsClosed (Set.range j) := by
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := O'); let g_map : (Fin n → ℤ_[ℓ]) → PadicAlgCl ℓ := fun c ↦ ∑ i, algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (c i) * j (s i)
    rw [show Set.range j = Set.range g_map from Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ by obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[ℓ]).mp (hs ▸ Submodule.mem_top : x ∈ _); exact ⟨c, by simp [← hx, ← hc, g_map, map_sum, Algebra.smul_def, map_mul]⟩,
      fun ⟨c, hc⟩ ↦ ⟨∑ i, c i • s i, by simp [← hc, g_map, map_sum, Algebra.smul_def, map_mul]⟩⟩]
    have hsum : ∀ S : Finset (Fin n), Continuous fun c : Fin n → ℤ_[ℓ] ↦ ∑ i ∈ S, algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (c i) * j (s i) :=
      Finset.induction (by simp [continuous_const]) fun a S ha ih ↦ by simp_rw [Finset.sum_insert ha]; exact (((continuous_algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).comp (continuous_apply a)).mul continuous_const).add ih
    exact (isCompact_range (hsum Finset.univ)).isClosed
  have htr_O' (g : Gal(New.Ω/ℚ)) : ∃ t : O', (R g).val.trace = j t := Exists.imp (fun _ h ↦ h.symm) <| hj_closed.mem_of_tendsto (by
    have h1 := hR_geom.tendsto_trace g⁻¹; rw [show (R_geom g⁻¹).val.trace = (R g).val.trace from by rw [map_inv]; exact (Matrix.trace_transpose _).symm] at h1
    refine h1.congr fun (y : New.FrobeniusDatum ℚ) ↦ ?_; rw [ratAttachedPoly]; simp only [Fintype.card_fin, Nat.add_one_sub_one, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]; norm_num; simp [(hι_compat y.place).1]) (Filter.Eventually.of_forall fun (y : New.FrobeniusDatum ℚ) ↦ ⟨a y.place, rfl⟩)
  have mk_conj (T : ℕ) : Σ' S : SplitRepData (k := k) 𝔫 ι j ψ a α T, Σ' Q_d : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : (realQuadField S.d).fixingSubgroup, R_geom g.val = Q_d * S.ρ_N g * Q_d⁻¹ := by
    let S := (exists_splitting_rep hLift hHigh hℓ_odd hk_odd hk3 𝔫 hℓ_dvd ι hι j ψ f hf hf0 a α hι_compat hT hU hord T).some
    have : (realQuadField S.d).fixingSubgroup.Normal := (realQuad_fixingSubgroup_props S.d S.hd.1).2.1
    have hQ := exists_conj_of_trace_eq_2d (hR_geom.isTraceNondeg.comp _ (by rw [Subgroup.range_subtype]; infer_instance)) S.att.isTraceNondeg (fun g ↦ hR_geom.trace_eq S.att g.val rfl)
    exact ⟨S, hQ.choose, hQ.choose_spec⟩
  obtain ⟨S₀, Q₀, hQ₀⟩ := mk_conj 0
  have hc_mem {c : Gal(New.Ω/ℚ)} (hc : New.IsComplexConj c) : c ∈ (realQuadField S₀.d).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx; obtain ⟨emb, hemb⟩ := hc; have : NumberField.IsTotallyReal (realQuadField S₀.d) := isTotallyReal_realQuadField S₀.hd.1.pos
    exact emb.injective (by change emb (c • x) = emb x; rw [hemb]; exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp (NumberField.IsTotallyReal.complexEmbedding_isReal (emb.comp (algebraMap (realQuadField S₀.d) New.Ω)))) ⟨x, hx⟩)
  have h_map (M : GL (Fin 2) O') : (Matrix.GeneralLinearGroup.map j.toRingHom M : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = M.val.map j.toRingHom := rfl
  have hdd (X : GL (Fin 2) (PadicAlgCl ℓ)) : dualGL2 (dualGL2 X) = X := Units.ext (Matrix.transpose_transpose X.val)
  have hdet_geom {c : Gal(New.Ω/ℚ)} (hc : New.IsComplexConj c) : (R_geom c).val.det = -1 := by
    let cN : (realQuadField S₀.d).fixingSubgroup := ⟨c, hc_mem hc⟩
    have hch : (R_geom c).val.charpoly = (dualGL2 (Matrix.GeneralLinearGroup.map j.toRingHom (S₀.ρ_d ((realQuadField S₀.d).fixingSubgroupEquiv cN)))).val.charpoly := by
      rw [show c = cN.val from rfl, hQ₀ cN, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]; exact S₀.char cN
    rw [(by simpa [Matrix.charpoly_fin_two] using congrArg (·.coeff 0) hch : (R_geom c).val.det = _)]
    have hc_d : New.IsComplexConj ((realQuadField S₀.d).fixingSubgroupEquiv cN) := by obtain ⟨emb, hemb⟩ := hc; exact ⟨emb, fun z ↦ hemb z⟩
    change ((Matrix.GeneralLinearGroup.map j.toRingHom _)⁻¹.valᵀ).det = -1; rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, h_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, S₀.odd _ hc_d, map_neg, map_one]; norm_num
  have hodd_R : ∃ c : Gal(New.Ω/ℚ), c ^ 2 = 1 ∧ (R c).val.det = -1 := by
    obtain ⟨c, hc⟩ := New.exists_isComplexConj Gal(New.Ω/ℚ) Rat.isReal_infinitePlace; refine ⟨c, by rw [sq]; exact hc.mul_self, ?_⟩
    change ((R_geom c)⁻¹.valᵀ).det = -1; rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, hdet_geom hc]; norm_num
  obtain ⟨ρ, P, hρ_cont, hρ_P⟩ := exists_integral_model_of_odd_padic hℓ_odd j R (continuous_dualGL2.comp hR_geom.continuous) (isTraceNondeg_dualGL2 hR_geom.isTraceNondeg) htr_O' hodd_R
  have hch_eq {T : ℕ} (S : SplitRepData (k := k) 𝔫 ι j ψ a α T) {Q_d} (hQ : ∀ g, R_geom g.val = Q_d * S.ρ_N g * Q_d⁻¹) (g : (realQuadField S.d).fixingSubgroup) :
      (ρ g.val).val.charpoly = (S.ρ_d ((realQuadField S.d).fixingSubgroupEquiv g)).val.charpoly := by
    have hchj : (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val)).val.charpoly = (Matrix.GeneralLinearGroup.map j.toRingHom (S.ρ_d ((realQuadField S.d).fixingSubgroupEquiv g))).val.charpoly := by
      rw [hρ_P g.val]; change (P * dualGL2 (R_geom g.val) * P⁻¹).val.charpoly = _; rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
      have hsub : (R_geom g.val).val.charpoly = (dualGL2 (Matrix.GeneralLinearGroup.map j.toRingHom (S.ρ_d ((realQuadField S.d).fixingSubgroupEquiv g)))).val.charpoly := by
        rw [hQ g, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]; exact S.char g
      simpa [hdd] using dualGL2_charpoly_eq hsub
    rw [h_map, h_map, Matrix.charpoly_map, Matrix.charpoly_map, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two] at hchj
    have htr := neg_inj.mp (hj_inj (by simpa using congrArg (·.coeff 1) hchj : j (-(ρ g.val).val.trace) = j (-(S.ρ_d _).val.trace))); rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hj_inj (by simpa using congrArg (·.coeff 0) hchj : j (ρ g.val).val.det = j (S.ρ_d _).val.det)]
  have split_dec {v : HeightOneSpectrum (𝓞 ℚ)} {d T : ℕ} (hd : IsSplittingPrime (Ideal.absNorm 𝔫.1) ℓ T d) (hle : Ideal.absNorm v.asIdeal ≤ T) {A : ValuationSubring New.Ω} (hA : New.IsPlaceOver A v) :
      New.decompGroup Gal(New.Ω/ℚ) A ≤ (realQuadField d).fixingSubgroup ∧ (d : 𝓞 ℚ) ∉ v.asIdeal := by
    have hp := rat_absNorm_prime v; have hne : Ideal.absNorm v.asIdeal ≠ d := (lt_of_le_of_lt hle hd.2.1).ne
    refine ⟨decompGroup_le_fixingSubgroup_of_split hd.1 hd.2.2.1 hp hne (if h2 : Ideal.absNorm v.asIdeal = 2 then Or.inl h2 else Or.inr (hd.2.2.2.2.2.2 _ hp (hp.odd_of_ne_two h2) (Or.inl hle)))
      (Ideal.absNorm_mem v.asIdeal) hA, fun hmem ↦ ?_⟩
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)); rw [rat_absNorm_span_natCast] at hdvd; exact hne ((hd.1.dvd_iff_eq hp.ne_one).mp hdvd).symm
  have h_frob_eq (v : HeightOneSpectrum (𝓞 ℚ)) (hvn : ¬ v.asIdeal ∣ 𝔫.1) (hvℓ : (ℓ : 𝓞 ℚ) ∉ v.asIdeal) (A : ValuationSubring New.Ω) (hA : New.IsPlaceOver A v) (σ : Gal(New.Ω/ℚ)) (hσ : New.IsFrob A (Ideal.absNorm v.asIdeal) σ) :
      Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v ∧ (ρ σ : Matrix (Fin 2) (Fin 2) O').det = charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1) := by
    obtain ⟨S, Q_d, hQ_d⟩ := mk_conj (Ideal.absNorm v.asIdeal); obtain ⟨hdec, hvd⟩ := split_dec S.hd le_rfl hA
    let σN : (realQuadField S.d).fixingSubgroup := ⟨σ, hdec hσ.mem_decompGroup⟩; have hch := hch_eq S hQ_d σN
    have htr_eq : Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = Matrix.trace (S.ρ_d ((realQuadField S.d).fixingSubgroupEquiv σN) : Matrix (Fin 2) (Fin 2) O') := by simpa [Matrix.charpoly_fin_two] using congrArg (·.coeff 1) hch
    have hdet_eq : (ρ σ : Matrix (Fin 2) (Fin 2) O').det = (S.ρ_d ((realQuadField S.d).fixingSubgroupEquiv σN) : Matrix (Fin 2) (Fin 2) O').det := by simpa [Matrix.charpoly_fin_two] using congrArg (·.coeff 0) hch
    obtain ⟨w, hw, hw_below, hw_nat, hw_ndvd, hw_norm⟩ := exists_above_props S.hd.1 hA; have hnorm := hw_norm hdec
    have hfr := S.frob w (hw_ndvd _ (not_dvd_dLevel S.hd.1.ne_zero hvn hvd)) ((hw_nat ℓ).not.mpr hvℓ) A hw ((realQuadField S.d).fixingSubgroupEquiv σN) (by change New.IsFrob A (Ideal.absNorm w.asIdeal) σ; rwa [hnorm])
    exact ⟨htr_eq.trans (hfr.1.trans (by simp [liftedEigenvalue, hw_below, hnorm])), hdet_eq.trans (hfr.2.trans (by rw [charOnIdeal_liftChar S.d 𝔫 ψ w (hw_ndvd 𝔫 hvn), hnorm, rat_ideal_eq_span_absNorm]))⟩
  refine ⟨ρ, hρ_cont, fun v hvn hvℓ A hA s hs ↦ ?_, fun v hvn hvℓ A hA σ hσ ↦ (h_frob_eq v hvn hvℓ A hA σ hσ).1, fun v hvn hvℓ A hA σ hσ ↦ (h_frob_eq v hvn hvℓ A hA σ hσ).2, fun c hc ↦ hj_inj ?_, fun v hvℓ A hA ↦ ?_⟩
  · obtain ⟨S, Q_d, hQ_d⟩ := mk_conj (Ideal.absNorm v.asIdeal); obtain ⟨hdec, hvd⟩ := split_dec S.hd le_rfl hA; have hs_N := hdec hs.mem_decompGroup
    have hj1 : Matrix.GeneralLinearGroup.map j.toRingHom (ρ s) = 1 := by
      rw [hρ_P s]; change P * dualGL2 (R_geom s) * P⁻¹ = 1; rw [show s = (⟨s, hs_N⟩ : (realQuadField S.d).fixingSubgroup).val from rfl, hQ_d _, S.unram v hvn hvℓ hvd A hA s hs_N hs, mul_one, mul_inv_cancel, map_one, mul_one, mul_inv_cancel]
    exact Units.ext (Matrix.ext fun i k' ↦ hj_inj (by simpa [h_map, Matrix.one_apply, apply_ite j] using congrArg (fun M : GL (Fin 2) (PadicAlgCl ℓ) ↦ M.val i k') hj1))
  · rw [show j (ρ c).val.det = ((ρ c).val.map j.toRingHom).det from by rw [← AlgHom.coe_toRingHom, RingHom.map_det]; rfl, ← h_map, hρ_P c, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
    change ((R_geom c)⁻¹.valᵀ).det = j (-1); rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, hdet_geom hc, map_neg, map_one]; norm_num
  · have hdec := decompGroup_le_fixingSubgroup_of_split S₀.hd.1 S₀.hd.2.2.1 Fact.out S₀.hd.2.2.2.2.1.symm (Or.inr S₀.hd.2.2.2.2.2.1) hvℓ hA
    obtain ⟨w, hw, hw_below, hw_nat, -, hw_norm⟩ := exists_above_props S₀.hd.1 hA; have hord_d₀ := S₀.ord w ((hw_nat ℓ).mpr hvℓ) A hw; rw [hw_norm hdec, liftedUValue, hw_below] at hord_d₀
    refine isOrdinaryBasisAt_of_semisimp_conj j v A hA hdec (α v) ?_ hord_d₀; rcases S₀.ss with h_eq | ⟨Q, hQ_diag⟩
    · exact Or.inl ⟨P * dualGL2 Q₀, fun g ↦ by rw [hρ_P g.val]; change P * dualGL2 (R_geom g.val) * P⁻¹ = _; rw [hQ₀ g, h_eq g, map_mul, map_mul, map_inv]; simp only [hdd]; group⟩
    · refine Or.inr ⟨hch_eq S₀ hQ₀, dualGL2 (Q * Q₀⁻¹) * P⁻¹, fun g ↦ ?_⟩
      have hconj : dualGL2 (Q * Q₀⁻¹) * P⁻¹ * Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val) * (dualGL2 (Q * Q₀⁻¹) * P⁻¹)⁻¹ = dualGL2 (Q * S₀.ρ_N g * Q⁻¹) := by
        rw [hρ_P g.val, mul_inv_rev, inv_inv]; change dualGL2 (Q * Q₀⁻¹) * P⁻¹ * (P * dualGL2 (R_geom g.val) * P⁻¹) * (P * (dualGL2 (Q * Q₀⁻¹))⁻¹) = _; rw [hQ₀ g]
        have h_mid : dualGL2 (Q * Q₀⁻¹) * P⁻¹ * (P * dualGL2 (Q₀ * S₀.ρ_N g * Q₀⁻¹) * P⁻¹) * (P * (dualGL2 (Q * Q₀⁻¹))⁻¹) = dualGL2 (Q * Q₀⁻¹) * dualGL2 (Q₀ * S₀.ρ_N g * Q₀⁻¹) * (dualGL2 (Q * Q₀⁻¹))⁻¹ := by group
        rw [h_mid, ← map_inv, ← map_mul, ← map_mul]; congr 1; group
      rw [hconj]; let M := Q * S₀.ρ_N g * Q⁻¹; have hM10 : M.val 1 0 = 0 := (hQ_diag g).1; have hM01 : M.val 0 1 = 0 := (hQ_diag g).2
      have hMdet : M.val 0 0 * M.val 1 1 ≠ 0 := by have hd0 := ((Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit).ne_zero; rwa [Matrix.det_fin_two, hM01, hM10, mul_zero, sub_zero] at hd0
      have hmul1 : M.val * (M⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h01 : M.val 0 0 * (M⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)).val 0 1 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two, hM01] using congrArg (fun X : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) ↦ X 0 1) hmul1
      have h10 : M.val 1 1 * (M⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)).val 1 0 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two, hM10] using congrArg (fun X : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) ↦ X 1 0) hmul1
      exact ⟨(mul_eq_zero.mp h01).resolve_left (left_ne_zero_of_mul hMdet), (mul_eq_zero.mp h10).resolve_left (right_ne_zero_of_mul hMdet)⟩

/-- **Seam `G-#5` discharge (`RationalOrdinaryGaloisRepProp`):** conditional on
`SaitoShintaniLiftProp` and `HigherDegreeOrdinaryGaloisRepProp`, transfers `[F : ℚ] = 1` to `ℚ`. -/
theorem rationalOrdinaryGaloisRepProp_of_higherDegree (hLift : SaitoShintaniLiftProp)
    (hHigh : HigherDegreeOrdinaryGaloisRepProp) : RationalOrdinaryGaloisRepProp :=
  rationalOrdinaryGaloisRepProp_of_rat_case (rationalOrdinaryGaloisRep_of_rat hLift hHigh)

end Lib.HilbertGalois.Rational
