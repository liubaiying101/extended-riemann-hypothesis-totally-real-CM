module

public import Lib.BrumerStark.RitterWeiss.GlobalDiagram
public import Lib.TateThesis.LocalFieldAtPlace
import Lib.BrumerStark.DyadicRW.CoinflationNormLocal
import Lib.BrumerStark.RitterWeiss.GlobalSmoothCoords

/-!
# Norm surjectivity on `(S, T)`-smoothed ideles away from `S`

For CM fields `F ⊆ K ⊆ H` with `H / F` unramified outside `S`, every `j_K ∈ smoothSIdeles F K S T`
is `N_{H/K}(j_H) · j_S` with `j_H ∈ smoothSIdeles F H S T` and `j_S` supported above `S`
(`smoothSIdeles_norm_away_surjective_aux`).

At an infinite place of `K` (complex, as `K` is CM) every unit is a local norm. At a finite place
of `K` outside `S` the extension `H / K` is unramified, so the norm maps the unit filtration of
`H_w` onto that of `K_v` (`exists_unitFiltration_preimages_of_isUnramifiedAt`); level `1` handles
the places above `T`. The local preimages are assembled with `ideleOfUnits`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped AdicCompletionExtension

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section CoinflationNorm

variable (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H]
  [IsScalarTower F K H] [IsAbelianGalois F K] [IsAbelianGalois F H]

open Classical in
/-- The `T`-level of a finite place of `K`: `1` above `T`, `0` otherwise. -/
def smoothLevel (T : Finset (HeightOneSpectrum (𝓞 F))) (p : HeightOneSpectrum (𝓞 K)) : ℕ :=
  if p.under (𝓞 F) ∈ T then 1 else 0

omit [IsAbelianGalois F K] [IsAbelianGalois F H] in
/-- The coordinate of a smoothed idele at a place outside `S` lies in the `T`-level step of the
unit filtration. -/
theorem ideleFiniteCoord_mem_unitFiltration_smoothLevel {S T : Finset (HeightOneSpectrum (𝓞 F))}
    {x : IdeleGroup (𝓞 K) K} (hx : x ∈ smoothSIdeles F K S T) (p : HeightOneSpectrum (𝓞 K))
    (hpS : p.under (𝓞 F) ∉ S) :
    p.ideleFiniteCoord x ∈ unitFiltration (p.adicCompletion K) (smoothLevel F K T p) := by
  have h1 : Valued.v (p.ideleFiniteCoord x : p.adicCompletion K) = 1 :=
    (GlobalNumberFields.mem_sIdeles_iff.mp hx.1) p hpS
  rw [mem_unitFiltration_adicCompletion_iff]
  refine ⟨h1, ?_⟩
  unfold smoothLevel
  split_ifs with hpT
  · have hdvd : p.asIdeal ∣ (smoothingModulusT F K T).finitePart := by
      change p.asIdeal ∣ ∏ t ∈ T, rayIdeal F K t
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hpT)
      exact Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (under_asIdeal (𝓞 F) p).le)
    have hpos := Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ p).mpr hdvd)
    refine (mem_ideleCongrOneSubgroup_iff.mp hx.2).1 p hdvd |>.trans ?_
    exact WithZero.exp_le_exp.mpr (by omega)
  · simpa using (Valuation.map_sub _ _ _).trans (max_le h1.le (Valuation.map_one _).le)

omit [IsAbelianGalois F K] [IsAbelianGalois F H] in
/-- **Norm surjectivity on `smoothSIdeles` away from `S`**: when `K` and `H` are CM and `H / F`
is unramified outside `S`, every `(S, T)`-smoothed idele `j_K` of `K` equals `N_{H/K}(j_H)` times
an idele of `K` supported solely at primes of `K` above `S`. -/
theorem smoothSIdeles_norm_away_surjective_aux
    [NumberField.IsCMField K] [NumberField.IsCMField H]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (j_K : smoothSIdeles F K S T) :
    ∃ (j_H : smoothSIdeles F H S T) (j_S : IdeleGroup (𝓞 K) K),
      j_K.1 = ideleNormMap K H j_H.1 * j_S ∧
      (∀ u : InfinitePlace K, u.ideleInfiniteCoord j_S = 1) ∧
      (∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) ∉ S → w.ideleFiniteCoord j_S = 1) := by
  classical
  have hfin (p : HeightOneSpectrum (𝓞 K)) : ∃ u : (w : {w : HeightOneSpectrum (𝓞 H) //
      w.asIdeal.LiesOver p.asIdeal}) → (w.val.adicCompletion H)ˣ,
      (p.under (𝓞 F) ∉ S →
        (∏ᶠ w, Algebra.normUnits (p.adicCompletion K) (u w)) = p.ideleFiniteCoord j_K.1) ∧
      (p.under (𝓞 F) ∈ S → ∀ w, u w = 1) ∧
      (p.under (𝓞 F) ∉ S →
        ∀ w, u w ∈ unitFiltration (w.val.adicCompletion H) (smoothLevel F K T p)) := by
    by_cases hpS : p.under (𝓞 F) ∈ S
    · exact ⟨1, fun h ↦ (h hpS).elim, fun _ _ ↦ rfl, fun h ↦ (h hpS).elim⟩
    obtain ⟨P, hP, hPp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 H) p.asIdeal
    have hP0 := Ideal.ne_bot_of_mem_primesOver p.ne_bot ⟨hP.isPrime, hPp⟩
    let w : HeightOneSpectrum (𝓞 H) := ⟨P, hP.isPrime, hP0⟩
    have hwp : w.asIdeal.LiesOver p.asIdeal := hPp
    have hwF : w.asIdeal.LiesOver (p.under (𝓞 F)).asIdeal :=
      Ideal.LiesOver.trans w.asIdeal p.asIdeal _
    have hU : ∃ w : {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver p.asIdeal},
        Algebra.IsUnramifiedAt (𝓞 K) w.val.asIdeal :=
      ⟨⟨w, hwp⟩, isUnramifiedAt_of_isUnramifiedAt_tower (F := F) w
        (hS_ram _ hpS _ w.isPrime hwF)⟩
    obtain ⟨u, hu, hu'⟩ := exists_unitFiltration_preimages_of_isUnramifiedAt K H p _ _
      (ideleFiniteCoord_mem_unitFiltration_smoothLevel F K j_K.2 p hpS) hU
    exact ⟨u, fun _ ↦ hu, fun h ↦ (hpS h).elim, fun _ ↦ hu'⟩
  choose u hu hu1 hu' using hfin
  have hinf (q : InfinitePlace K) : ∃ t : (w : {w : InfinitePlace H // w.LiesOver q}) →
      w.val.Completionˣ,
      (∏ᶠ w, Algebra.normUnits q.Completion (t w)) = q.ideleInfiniteCoord j_K.1 :=
    (mem_range_normUnits_completion_iff K H q _).mp
      (mem_range_normUnits_completion_of_isComplex H (IsTotallyComplex.isComplex q) _)
  choose t ht using hinf
  let z (w : HeightOneSpectrum (𝓞 H)) : (w.adicCompletion H)ˣ :=
    u (w.under (𝓞 K)) ⟨w, inferInstance⟩
  let zi (w : InfinitePlace H) : w.Completionˣ := t (w.comap (algebraMap K H)) ⟨w, inferInstance⟩
  have hzv (w : HeightOneSpectrum (𝓞 H)) : Valued.v (z w : w.adicCompletion H) = 1 := by
    by_cases hS : (w.under (𝓞 K)).under (𝓞 F) ∈ S
    · simp [z, hu1 _ hS]
    · exact ((mem_unitFiltration_adicCompletion_iff w).mp (hu' _ hS ⟨w, inferInstance⟩)).1
  have hz : ∀ᶠ w in Filter.cofinite, z w ∈ (w.adicCompletionIntegers H).units :=
    Filter.Eventually.of_forall fun w ↦
      (adicCompletionIntegers.mem_units_iff_valued_eq_one).mpr (hzv w)
  let y : IdeleGroup (𝓞 H) H := ideleOfUnits zi z hz
  have hy : y ∈ smoothSIdeles F H S T := by
    refine ⟨GlobalNumberFields.mem_sIdeles_iff.2 fun w _ ↦ ?_, mem_ideleCongrOneSubgroup_iff.mpr
      ⟨fun w hw ↦ ?_, fun _ h ↦ by simp [smoothingModulusT] at h⟩⟩
    · rw [ideleFiniteCoord_ideleOfUnits]
      exact hzv w
    · rw [ideleFiniteCoord_ideleOfUnits]
      have hlo : w.asIdeal.LiesOver ((w.under (𝓞 K)).under (𝓞 F)).asIdeal :=
        Ideal.LiesOver.trans w.asIdeal (w.under (𝓞 K)).asIdeal _
      by_cases hS : (w.under (𝓞 K)).under (𝓞 F) ∈ S
      · simp [z, hu1 _ hS]
      have hT : (w.under (𝓞 K)).under (𝓞 F) ∈ T := by
        by_contra hT
        exact not_dvd_smoothingModulusT_of_notMem F H hT hlo hw
      have h1 := hu' _ hS ⟨w, inferInstance⟩
      rw [smoothLevel, ite_eq_left_iff.mpr (fun h ↦ (h hT).elim),
        mem_unitFiltration_adicCompletion_iff] at h1
      refine h1.2.trans (WithZero.exp_le_exp.mpr ?_)
      have := smoothingModulusT_exponent_le_one T (hS_ram _ hS) hlo
      omega
  refine ⟨⟨y, hy⟩, (ideleNormMap K H y)⁻¹ * j_K.1, (mul_inv_cancel_left _ _).symm,
    fun q ↦ ?_, fun p hpS ↦ ?_⟩
  · rw [map_mul, map_inv, ideleInfiniteCoord_ideleNormMap, inv_mul_eq_one]
    have hz' (w : {w : InfinitePlace H // w.LiesOver q}) : w.val.ideleInfiniteCoord y = t q w := by
      obtain ⟨w, hw⟩ := w
      have hwv := InfinitePlace.LiesOver.comap_eq w q
      subst q
      exact ideleInfiniteCoord_ideleOfUnits _ _ _ _
    simp_rw [hz']
    exact ht q
  · rw [map_mul, map_inv, ideleFiniteCoord_ideleNormMap, inv_mul_eq_one]
    have hz' (w : {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver p.asIdeal}) :
        w.val.ideleFiniteCoord y = u p w := by
      obtain ⟨w, hw⟩ := w
      have hwv : w.under (𝓞 K) = p := HeightOneSpectrum.ext hw.over.symm
      subst p
      exact ideleFiniteCoord_ideleOfUnits _ _ _ _
    simp_rw [hz']
    exact hu p hpS

end CoinflationNorm

end Lib.BrumerStark.DyadicRW
