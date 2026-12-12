module

public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Interface.WildOrdinarity
public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.ClassField.Global.Chebotarev
import Lib.HilbertGalois.BaseChange.CentralCharExtension
import Lib.HilbertGalois.BaseChange.UniformizerDescent
import Lib.HilbertGalois.Carayol.UniquePlaceBaseChangeGlue

/-!
# Wild and tame `ℓ`-ordinarity for `[F : ℚ] ≥ 2`

Proves `wildOrdinarity_of_seams : HilbertNewformProp → QuaternionJLProp → CarayolSplitPrimeShimuraProp → WildOrdinarityProp`
by reducing arbitrary `[F : ℚ] ≥ 2` to even degree with two distinct places `w_A ≠ v₀` above `ℓ`
via `QuaternionJLProp.split_quadratic_baseChange` and
`Carayol.decompGroup_le_quadFixingSubgroup_of_splits`, then invoking
`CentralCharExtension.quatOrdinaryData_of_cuspForm` and
`UniformizerDescent.exists_ordinaryBasisAt_even_two_places`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Carayol
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

/-- **Main Theorem of Track `T-BC2` (`G-#4`)**: `HilbertNewformProp`, `QuaternionJLProp`, and
`CarayolSplitPrimeShimuraProp` imply `WildOrdinarityProp` for ALL primes `ℓ` (including `ℓ = 2`), all
totally real fields `F` with `[F : ℚ] ≥ 2`, all odd parallel weights `k ≥ 3`, and arbitrary
(possibly wildly ramified) nebentypus `ψ`. -/
theorem wildOrdinarity_of_seams :
    HilbertNewformProp → QuaternionJLProp → CarayolSplitPrimeShimuraProp → WildOrdinarityProp := by
  intro _hNewf hJL hCar ℓ _ F _ _ _ _ hdeg k hk_odd hk3 𝔫 h𝔫 O' _ _ _ _ _ ι hι ψ f hf hf0
    a α ha hα hαu ρ hρ_cont hρ_ss _hρ_unram hρ_tr hρ_det v hv A hA
  classical
  have : CharZero O' :=
    ⟨fun m n h ↦ by simpa [map_natCast] using congrArg ι h⟩
  obtain ⟨F₀, _, _, _, _, _, _, 𝔫₀, ψ₀, f₀, a₀, α₀, h2₀, hsp₀, -, h𝔫₀, _,
      hf₀_mem, hf₀_ne, ha₀, hα₀, hα₀_eq, ha₀_eq⟩ :=
    hJL.split_quadratic_baseChange ℓ F hdeg k hk_odd hk3 𝔫 h𝔫 O' ι hι ψ f hf hf0 a α ha hα hαu ∅
  have hdeg₀ : 2 ≤ Module.finrank ℚ F₀ := by
    rw [← Module.finrank_mul_finrank ℚ F F₀, h2₀]; omega
  have heven₀ : Even (Module.finrank ℚ F₀) := by
    rw [← Module.finrank_mul_finrank ℚ F F₀, h2₀]; exact even_two.mul_left _
  obtain ⟨w₁, w₂, hw₁₂, hw₁_b, hw₂_b⟩ := (hsp₀ v (Or.inl hv)).1
  obtain ⟨w_A, hAw, hwA_b⟩ := hA.exists_above (L := F₀)
  have hwA_q : w_A.q = New.FinPlace.q v := (hsp₀ v (Or.inl hv)).2 w_A hwA_b
  have hwA_ell : (ℓ : 𝓞 F₀) ∈ w_A.asIdeal := by simpa [← hwA_b] using hv
  obtain ⟨v₀, hv₀_ne, hv₀_b⟩ : ∃ v₀ : New.FinPlace F₀, w_A ≠ v₀ ∧ v₀.below F = v := by
    by_cases h1 : w_A = w₁
    · exact ⟨w₂, h1.symm ▸ hw₁₂, hw₂_b⟩
    · exact ⟨w₁, h1, hw₁_b⟩
  have hv₀_ell : (ℓ : 𝓞 F₀) ∈ v₀.asIdeal := by simpa [← hv₀_b] using hv
  have hα₀_u : ∀ w : HeightOneSpectrum (𝓞 F₀), (ℓ : 𝓞 F₀) ∈ w.asIdeal → IsUnit (α₀ w) :=
    fun w hw ↦ hα₀_eq w hw ▸ hαu (New.FinPlace.below F w) (by
      change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hw)
  obtain ⟨Q₀, hQ₀_α, hQ₀_S, hQ₀_a⟩ :=
    quatOrdinaryData_of_cuspForm hJL hdeg₀ heven₀ hk_odd hk3 h𝔫₀ hι hf₀_mem hf₀_ne
      ha₀ hα₀ hα₀_u w_A hwA_ell
  have hdec : New.decompGroup Gal(New.Ω/F) A ≤ quadFixingSubgroup F F₀ :=
    decompGroup_le_quadFixingSubgroup_of_splits h2₀ ⟨w₁, w₂, hw₁₂, hw₁_b, hw₂_b⟩ hA
  let incl : Gal(New.Ω/F₀) →* Gal(New.Ω/F) :=
    (quadFixingSubgroup F F₀).subtype.comp (quadFixingEquiv F F₀).toMonoidHom
  let ρ₀ : Gal(New.Ω/F₀) →* GL (Fin 2) O' := ρ.comp incl
  have hincl_cont : Continuous incl :=
    New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl
  have hρ₀_cont : IsAdicContinuousRep ρ₀ := fun n ↦ (hρ_cont n).preimage hincl_cont
  have hρ₀_ss : IsSemisimpleGalRep ρ₀ := isSemisimpleGalRep_restrict hρ_ss
  have hfin_n : {u : New.FinPlace F₀ | (u.below F).asIdeal ∣ 𝔫.1}.Finite := by
    have hF_fin : {v' : New.FinPlace F | v'.asIdeal ∣ 𝔫.1}.Finite :=
      Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
    have hO_inj : Function.Injective (algebraMap (𝓞 F) (𝓞 F₀)) := fun x y h ↦
      Subtype.ext ((algebraMap F F₀).injective (congrArg Subtype.val h))
    have hfib : ∀ v' : New.FinPlace F, {u : New.FinPlace F₀ | u.below F = v'}.Finite := fun v' ↦
      (Ideal.finite_factors (by
        simpa [Ideal.zero_eq_bot] using (Ideal.map_eq_bot_iff_of_injective hO_inj).not.mpr v'.ne_bot)).subset
        fun u hu ↦ Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (by
          change v'.asIdeal ≤ (New.FinPlace.below F u).asIdeal; rw [hu]))
    simpa [Set.preimage] using hF_fin.preimage' fun v' _ ↦ hfib v'
  let S_bad : Finset (New.FinPlace F₀) := Q₀.S ∪ hfin_n.toFinset
  have hS_le : Q₀.S ⊆ S_bad := Finset.subset_union_left
  have hmatch : ∀ u : New.FinPlace F₀, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F₀) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F₀), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ₀ τ : Matrix (Fin 2) (Fin 2) O')) = Q₀.a_T u ∧
          ι ((ρ₀ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q₀.a_S u := by
    intro u huS hu_pr hu_ell B hBu τ hτ
    have huQ : u ∉ Q₀.S := fun h ↦ huS (Finset.mem_union_left _ h)
    have hub_ndvd : ¬ (u.below F).asIdeal ∣ 𝔫.1 := fun h ↦
      huS (Finset.mem_union_right _ (hfin_n.mem_toFinset.mpr h))
    have hu_ndvd : ¬ u.asIdeal ∣ 𝔫₀.1 := (hQ₀_S u).mp huQ
    have hu_q_eq : u.q = (u.below F).q :=
      (hu_pr.pow_eq_iff.mp ((u.below F).asIdeal.absNorm_pow_inertiaDeg u.asIdeal)).1.symm
    have hub_ell : (ℓ : 𝓞 F) ∉ (u.below F).asIdeal := fun h ↦ hu_ell (by
      change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ u.asIdeal at h; simpa using h)
    have hB_below : New.IsPlaceOver B (u.below F) := fun x ↦ by
      have hx := hBu (RingOfIntegers.mapRingHom (algebraMap F F₀) x)
      simpa [New.FinPlace.below, ← IsScalarTower.algebraMap_apply F F₀ New.Ω] using hx
    have hτ_F : New.IsFrob B (Ideal.absNorm (u.below F).asIdeal) (incl τ) := by
      change New.IsFrob B (u.below F).q (incl τ); rw [← hu_q_eq]; exact hτ
    obtain ⟨ha_eq, hψ_eq⟩ := ha₀_eq u hu_ndvd hub_ndvd hu_q_eq
    obtain ⟨hQaT, hQaS⟩ := hQ₀_a u huQ
    refine ⟨?_, ?_⟩
    · rw [hQaT, ha_eq]; exact congrArg ι (hρ_tr (u.below F) hub_ndvd hub_ell B hB_below (incl τ) hτ_F)
    · rw [hQaS, hψ_eq, show (u.q : ℂ) * (ι (charOnIdeal ψ (u.below F).asIdeal) * (u.q : ℂ) ^ (k - 2)) =
        ι (charOnIdeal ψ (u.below F).asIdeal * (Ideal.absNorm (u.below F).asIdeal : O') ^ (k - 1)) from by
          rw [map_mul, map_pow, map_natCast, ← New.FinPlace.q, ← hu_q_eq, mul_left_comm, ← pow_succ',
            show k - 2 + 1 = k - 1 by omega]]
      exact congrArg ι (hρ_det (u.below F) hub_ndvd hub_ell B hB_below (incl τ) hτ_F)
  obtain ⟨hM_pos, hdet_F⟩ := Lib.BrumerStark.Galois.det_pow_eq_cyclotomic hρ_cont hρ_det
  have hdet_cyc : ∃ M : ℕ, 0 < M ∧ ∀ g : Gal(New.Ω/F₀),
      (ρ₀ g : Matrix (Fin 2) (Fin 2) O').det ^ M =
        algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) := by
    refine ⟨Nat.card (NarrowRayClassGroup 𝔫), hM_pos, fun g ↦ ?_⟩
    have hcyc : New.cyclotomicChar New.Ω ℓ (incl g) = New.cyclotomicChar New.Ω ℓ g :=
      congrArg (cyclotomicCharacter New.Ω ℓ) (RingEquiv.ext fun _ ↦ rfl)
    simpa [ρ₀, hcyc] using hdet_F (incl g)
  obtain ⟨M, hM⟩ := exists_ordinaryBasisAt_even_two_places hJL hCar hdeg₀ heven₀ hk_odd hk3 hι
    hwA_ell hv₀_ell hv₀_ne Q₀ hS_le hρ₀_cont hρ₀_ss hmatch hdet_cyc A hAw
  refine ⟨M, fun g hg ↦ ?_⟩
  let g₀ : Gal(New.Ω/F₀) := (quadFixingEquiv F F₀).symm ⟨g, hdec hg⟩
  have hρ_eq : ρ₀ g₀ = ρ g := congrArg ρ (by
    change (quadFixingSubgroup F F₀).subtype ((quadFixingEquiv F F₀) ((quadFixingEquiv F F₀).symm ⟨g, hdec hg⟩)) = g
    simp)
  have hg₀_dec : g₀ ∈ New.decompGroup Gal(New.Ω/F₀) A := hg
  obtain ⟨h10, hin, hfrob⟩ := hM g₀ hg₀_dec
  have hrep : repMatrixK ρ₀ g₀ = repMatrixK ρ g := by simp [repMatrixK, hρ_eq]
  rw [hrep] at h10 hin hfrob
  refine ⟨h10, fun hgi ↦ hin hgi, fun hgf ↦ ?_⟩
  have hgf₀ : New.IsFrob A (Ideal.absNorm w_A.asIdeal) g₀ := by
    change New.IsFrob A w_A.q g₀; rw [hwA_q]; exact hgf
  have hval := hfrob hgf₀
  rwa [hQ₀_α, hα₀_eq w_A hwA_ell, hwA_b] at hval

end Lib.HilbertGalois.BaseChange
