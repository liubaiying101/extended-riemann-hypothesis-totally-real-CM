module

public import Lib.GaloisRep.Main.AttachedRepresentations
public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeBridge
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
import Lib.ClassField.Places.DecompositionCompletion
import Lib.HilbertGalois.BaseChange.IwahoriSphericalLift
import Lib.HilbertGalois.Carayol.CarayolMatsushimaTransfer
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Base case (`ω_u` unramified) and `S`-enlargement for `SplitPrimeBiquadraticBridgeProp`

Proves:
1. `q_eq_below_of_prime`: degree-1 finite places preserve `q` down towers (`w.q = (w.below F₀).q`).
2. `quatOrdinaryData_enlarge_S`: enlarges `Q.S` by any finite set `T` keeping all other fields
   definitionally unchanged.
3. `exists_geom_rep_of_unramified_quat`: when `localUnitChar Q.ω u = 1`, lifts `Q` to a
   `GL₂(𝓞_u)`-spherical parallel-weight-`k` form via `spherical_lift_of_iwahori_ordinary`, transfers
   to `D_{v₀}` via `hJL.definite_to_indefinite_congruence`, and applies `hCar` + the split-prime
   approximating-monoid limit.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
  Lib.HilbertGalois.BaseChange Lib.HilbertModularForms Lib.HilbertGalois.Rational
open scoped NumberField nonZeroDivisors Matrix Pointwise

namespace Lib.HilbertGalois.Carayol

section BiquadBase

/-- A finite place `w` with `w.q` prime has `w.q = (w.below F₀).q` in any tower `F₀ ⊆ E`. -/
lemma q_eq_below_of_prime {F₀ E : Type} [Field F₀] [NumberField F₀] [Field E] [NumberField E]
    [Algebra F₀ E] {w : New.FinPlace E} (hq : w.q.Prime) : w.q = (w.below F₀).q := by
  have : w.asIdeal.LiesOver (w.below F₀).asIdeal := ⟨rfl⟩
  have hpow : (w.below F₀).q ^ w.asIdeal.inertiaDeg (𝓞 F₀) = w.q :=
    (w.below F₀).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
  have hdvd : (w.below F₀).q ∣ w.q := by
    rw [← hpow]
    exact dvd_pow_self _ fun h0 ↦ (New.FinPlace.one_lt_q w).ne' (by rw [← hpow, h0, pow_zero])
  exact ((hq.eq_one_or_self_of_dvd _ hdvd).resolve_left (New.FinPlace.one_lt_q _).ne').symm

/-- Enlarges `Q.S` by a finite set `T` keeping `D, 𝒪, φ, K, ω, f_D, a_T, a_S, α_v, r_v` identical. -/
def quatOrdinaryData_enlarge_S {ℓ : ℕ} [Fact ℓ.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    (Q : QuatOrdinaryData ℓ F k O' ι v) (T : Finset (New.FinPlace F)) :
    QuatOrdinaryData ℓ F k O' ι v :=
  letI := Classical.propDecidable
  { D := Q.D, D_def := Q.D_def, 𝒪 := Q.𝒪, φ := Q.φ, localOrder_at_v := Q.localOrder_at_v,
    K := Q.K, K_open := Q.K_open, K_le := Q.K_le, S := Q.S ∪ T,
    v_mem_S := Finset.mem_union_left _ Q.v_mem_S,
    maxCompact_off := fun w hw ↦ Q.maxCompact_off w fun h ↦ hw (Finset.mem_union_left _ h),
    r_v := Q.r_v, r_v_pos := Q.r_v_pos, level_at_v := Q.level_at_v,
    ω := Q.ω, ω_open := Q.ω_open, ω_principal := Q.ω_principal,
    ω_unit_vals_O' := Q.ω_unit_vals_O', ω_unif_val_O' := Q.ω_unif_val_O',
    f_D := Q.f_D, f_D_mem := Q.f_D_mem, f_D_ne := Q.f_D_ne,
    a_T := Q.a_T, a_S := Q.a_S,
    heckeT_off := fun w hw ↦ Q.heckeT_off w fun h ↦ hw (Finset.mem_union_left _ h),
    heckeS_off := fun w hw ↦ Q.heckeS_off w fun h ↦ hw (Finset.mem_union_left _ h),
    a_S_eq_ω := fun w hw ↦ Q.a_S_eq_ω w fun h ↦ hw (Finset.mem_union_left _ h),
    α_v := Q.α_v, α_v_unit := Q.α_v_unit, heckeU_v := Q.heckeU_v }

lemma quatOrdinaryData_enlarge_S_mem {ℓ : ℕ} [Fact ℓ.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} {v : New.FinPlace F}
    (Q : QuatOrdinaryData ℓ F k O' ι v) (T : Finset (New.FinPlace F)) (w : New.FinPlace F) :
    w ∈ (quatOrdinaryData_enlarge_S Q T).S ↔ w ∈ Q.S ∨ w ∈ T := by
  classical
  change w ∈ Q.S ∪ T ↔ _; exact Finset.mem_union

lemma localUnitChar_eq_one_of_ker_index_eq_one {F : Type} [Field F] [NumberField F]
    {u : New.FinPlace F} {χ : (New.LocInt u)ˣ →* ℂˣ} (h1 : χ.ker.index = 1) : χ = 1 := by
  apply MonoidHom.ext; intro x
  exact MonoidHom.mem_ker.mp ((Subgroup.index_eq_one.mp h1).ge (Subgroup.mem_top x))

/-- **Base case (`localUnitChar Q.ω u = 1`)** via `spherical_lift_of_iwahori_ordinary`,
`definite_to_indefinite_congruence`, `CarayolSplitPrimeShimuraProp`, and the split-prime limit. -/
theorem exists_geom_rep_of_unramified_quat (hJL : QuaternionJLProp) (hCar : CarayolSplitPrimeShimuraProp)
    {ℓ : ℕ} [New.ThePrime ℓ]
    {F₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ New.Ω]
    {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    [Algebra F₀ E] [Algebra E New.Ω] [IsScalarTower F₀ E New.Ω]
    (hdegE : 2 ≤ Module.finrank ℚ E) (hevenE : Even (Module.finrank ℚ E))
    {u v₀ : New.FinPlace E} (hu : (ℓ : 𝓞 E) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 E) ∈ v₀.asIdeal)
    (huv : u ≠ v₀) {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (Q : QuatOrdinaryData ℓ E k O' ι u) (hω_unram : localUnitChar Q.ω u = 1)
    {a_O d_O : New.FinPlace F₀ → O'}
    (h_match : ∀ w : New.FinPlace E, w ∉ Q.S → w.q = (w.below F₀).q →
      Q.a_T w = ι (a_O (w.below F₀)) ∧ (w.q : ℂ) * Q.a_S w = ι (d_O (w.below F₀))) :
    ∃ R : New.GalRep ℓ E (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ w : New.FinPlace E, w ∉ Q.S → (ℓ : 𝓞 E) ∉ w.asIdeal → HasSiblingPlace w →
        w.q = (w.below F₀).q → ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, R g = 1) ∧
          ∀ σ : Gal(New.Ω/E), New.IsFrob A w.q σ⁻¹ →
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a_O (w.below F₀)) ∧
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d_O (w.below F₀)) := by
  classical
  let fg (v : New.FinPlace F₀) : Finset (𝓞 F₀) := (IsNoetherian.noetherian v.asIdeal).choose
  have hfg (v : New.FinPlace F₀) : Submodule.span (𝓞 F₀) (fg v : Set (𝓞 F₀)) = v.asIdeal :=
    (IsNoetherian.noetherian v.asIdeal).choose_spec
  have : Countable (New.FinPlace F₀) := Function.Injective.countable (f := fg) fun v₁ v₂ h ↦
    IsDedekindDomain.HeightOneSpectrum.ext (by rw [← hfg v₁, ← hfg v₂, h])
  obtain ⟨ιp, hιp⟩ := exists_padicIso_for_fixed_algHom j hι
    ((Set.countable_range a_O).union (Set.countable_range d_O))
  let : New.PadicIso ℓ := ιp
  obtain ⟨f_sph, hK_sph_open, hK_sph_le, hK_sph_max, hf_sph_char, hf_sph_ne, hf_sph_T, hf_sph_S,
      hf_sph_Tu, hf_sph_Su⟩ :=
    spherical_lift_of_iwahori_ordinary hk3 hι hu Q hω_unram
  let K_sph := replaceLocalLevel Q.D Q.K u (Q.φ u) (locMaxCompact u)
  let a_T' : New.FinPlace E → ℂ := fun w ↦
    if w = u then ι Q.α_v + (u.q : ℂ) * (Q.ω (New.locIdele u (New.uniformizer u)) : ℂ) / ι Q.α_v
    else Q.a_T w
  let a_S' : New.FinPlace E → ℂ := fun w ↦
    if w = u then (Q.ω (New.locIdele u (New.uniformizer u)) : ℂ) else Q.a_S w
  have ha_T'_off : ∀ w : New.FinPlace E, w ∉ Q.S.erase u →
      quatHeckeT Q.D w (Q.φ w) K_sph f_sph = a_T' w • f_sph := fun w hw ↦ by
    by_cases hwu : w = u
    · subst hwu; simpa [a_T'] using hf_sph_Tu
    · have hwS : w ∉ Q.S := fun h ↦ hw (Finset.mem_erase.mpr ⟨hwu, h⟩)
      simpa [a_T', hwu] using hf_sph_T w hwS
  have ha_S'_off : ∀ w : New.FinPlace E, w ∉ Q.S.erase u →
      quatRightTranslate (Q.D.diagAtPlace w (Q.φ w) (New.uniformizer w) (New.uniformizer w)) f_sph =
        a_S' w • f_sph := fun w hw ↦ by
    by_cases hwu : w = u
    · subst hwu; simpa [a_S'] using hf_sph_Su
    · have hwS : w ∉ Q.S := fun h ↦ hw (Finset.mem_erase.mpr ⟨hwu, h⟩)
      simpa [a_S', hwu] using hf_sph_S w hwS
  have hAu := New.FinPlace.isPlaceOver_placeOver u
  obtain ⟨e, he⟩ := New.exists_comap_intQpBar_eq (p := ℓ) (hAu.valuation_natCast_lt_one_iff.mpr hu)
  let σℂ : E →+* ℂ := New.ιℓ.symm.toRingHom.comp (e.comp (algebraMap E New.Ω))
  let τ₀ : InfinitePlace E := InfinitePlace.mk σℂ
  have hτ₀_u : New.inducedPrime (p := ℓ) τ₀.embedding = u := by
    have hcomp : New.ιℓ.toRingHom.comp τ₀.embedding = e.comp (algebraMap E New.Ω) := by
      rw [InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.mp (NumberField.IsTotallyReal.isReal τ₀))]
      ext z; simp [σℂ]
    exact (show New.IsPlaceOver (New.placeOver u) (New.inducedPrime (p := ℓ) τ₀.embedding) by
      rw [New.inducedPrime, hcomp, ← he]; exact New.isPlaceOver_placeOfEmb (p := ℓ) (j := e)).unique hAu
  obtain ⟨D_v₀, hsplit₀, φ_indef, s, c, N, w_i, 𝒪_i, K_i, f_i, a_T_i, a_S_i,
      hD_indef, hD_ram, h_apx, h_diag, h_i, h_mem_away, -⟩ :=
    hJL.definite_to_indefinite_congruence ℓ E hdegE hevenE k hk_odd hk3 Q.D Q.D_def Q.φ Q.𝒪
      K_sph hK_sph_open hK_sph_le (Q.S.erase u)
      (fun w hw ↦ hK_sph_max w (if h : w = u then .inr h else .inl fun hS ↦ hw (Finset.mem_erase.mpr ⟨h, hS⟩)))
      u v₀ hu hv₀ huv τ₀ hτ₀_u f_sph hf_sph_char.1 hf_sph_ne a_T' a_S' ha_T'_off ha_S'_off
  have hsplit_ne : ∀ w : New.FinPlace E, D_v₀.IsSplitAtFinPlace w → w ≠ v₀ := fun w hw hweq ↦
    (show w ∈ D_v₀.ramFinPlaces from hweq ▸ hD_ram ▸ Set.mem_singleton v₀) hw
  let φ' : ∀ w : New.FinPlace E, D_v₀.IsSplitAtFinPlace w →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w hw ↦ φ_indef w (hsplit_ne w hw)
  have hr_ex (i) : ∃ r : New.GalRep ℓ E (Fin 2), Continuous r ∧
      ∀ w ∉ Q.S.erase u, (ℓ : 𝓞 E) ∉ w.asIdeal → HasSiblingPlace w →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, r g = 1) ∧
          ∀ σ : Gal(New.Ω/E), New.IsFrob A w.q σ⁻¹ →
            (r σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (a_T_i i w) ∧
            (r σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((w.q : ℂ) * a_S_i i w) := by
    obtain ⟨hwt_ge, hdet_i, hwt_u, hKopen_i, hKle_i, hmax_i, hf_i, hf0_i, hT_i, hS_i⟩ := h_i i
    have hwt_τ₀ := hwt_u τ₀ hτ₀_u
    have hu_split : D_v₀.IsSplitAtFinPlace u := by
      by_contra hns; have hmem : u ∈ D_v₀.ramFinPlaces := hns; rw [hD_ram, Set.mem_singleton_iff] at hmem; exact huv hmem
    have hu_sib : HasSiblingPlace u := hasSiblingPlace_of_ne_prime Fact.out huv.symm hu hv₀
    obtain ⟨r, hr_cont, -, hr_away, -⟩ := hCar ℓ E hdegE D_v₀ τ₀ hsplit₀ hD_indef (Or.inr ⟨v₀, hv₀, hD_ram⟩)
      φ' k (by omega) (w_i i) hwt_ge (hwt_τ₀.1.symm ▸ hk3) hdet_i (𝒪_i i) (K_i i) hKopen_i hKle_i
      (Q.S.erase u) (fun w hw hwS ↦ hmax_i w (hsplit_ne w hw) hwS) (f_i i) hf_i hf0_i
      (a_T_i i) (a_S_i i) (fun w hw hwS ↦ hT_i w (hsplit_ne w hw) hwS)
      (fun w hw hwS z ↦ hS_i w (hsplit_ne w hw) hwS z)
      (hτ₀_u.symm ▸ Finset.notMem_erase u Q.S) (hτ₀_u.symm ▸ hu_split) (hτ₀_u.symm ▸ hu_sib) hwt_τ₀.1
    refine ⟨r, hr_cont, fun w hwS hwℓ hws A hA ↦ hr_away w ?_ hwS hwℓ hws A hA⟩
    by_contra hns; have : w ∈ D_v₀.ramFinPlaces := hns; rw [hD_ram, Set.mem_singleton_iff] at this
    exact hwℓ (this ▸ hv₀)
  choose r hr_cont hr_good using hr_ex
  have ha_mem : ∀ w ∉ Q.S, (ℓ : 𝓞 E) ∉ w.asIdeal → HasSiblingPlace w → w.q = (w.below F₀).q →
      (j (a_O (w.below F₀)), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N := fun w hwS hwℓ _ hwq ↦ by
    have hwu : w ≠ u := fun h ↦ hwS (h ▸ Q.v_mem_S)
    have hT_eq : a_T' w = ι (a_O (w.below F₀)) := by
      dsimp [a_T']; simp only [hwu, ↓reduceIte]; exact (h_match w hwS hwq).1
    have h1 := (h_mem_away w (fun h ↦ hwS (Finset.erase_subset u Q.S h)) hwℓ).1
    rw [hT_eq, hιp _ (Or.inl ⟨w.below F₀, rfl⟩)] at h1; exact h1
  have hd_mem : ∀ w ∉ Q.S, (ℓ : 𝓞 E) ∉ w.asIdeal → HasSiblingPlace w → w.q = (w.below F₀).q →
      (j (d_O (w.below F₀)), fun i ↦ New.ιℓ ((w.q : ℂ) * a_S_i i w)) ∈ N := fun w hwS hwℓ _ hwq ↦ by
    have hwu : w ≠ u := fun h ↦ hwS (h ▸ Q.v_mem_S)
    have hq : ‖(w.q : PadicAlgCl ℓ)‖ ≤ 1 := by
      simpa using New.norm_le_one_of_isIntegral (Int.castRingHom (PadicAlgCl ℓ)) (isIntegral_natCast w.q)
    have hS_eq : (w.q : ℂ) * a_S' w = ι (d_O (w.below F₀)) := by
      dsimp [a_S']; simp only [hwu, ↓reduceIte]; exact (h_match w hwS hwq).2
    have hmul := N.mul_mem (h_diag (w.q : PadicAlgCl ℓ) hq)
      (h_mem_away w (fun h ↦ hwS (Finset.erase_subset u Q.S h)) hwℓ).2
    have hfst : (w.q : PadicAlgCl ℓ) * New.ιℓ (a_S' w) = j (d_O (w.below F₀)) := by
      rw [← map_natCast New.ιℓ w.q, ← map_mul, hS_eq]; exact hιp _ (Or.inr ⟨w.below F₀, rfl⟩)
    have hsnd : (fun _ ↦ (w.q : PadicAlgCl ℓ)) * (fun i ↦ New.ιℓ (a_S_i i w)) =
        fun i ↦ New.ιℓ ((w.q : ℂ) * a_S_i i w) :=
      _root_.funext fun i ↦ by rw [Pi.mul_apply, ← map_natCast New.ιℓ w.q, ← map_mul]
    rwa [Prod.mk_mul_mk, hfst, hsnd] at hmul
  exact exists_rep_of_isApproximatingMonoid_fin2_splitPrime_on hdegE j h_apx hr_cont
    (P := fun w : New.FinPlace E ↦ w.q = (w.below F₀).q)
    (New.eventually_mostFrobenii Filter.univ_mem fun p _ ↦ q_eq_below_of_prime p.prime_q)
    (fun i w hwS ↦ hr_good i w fun h ↦ hwS (Finset.erase_subset u Q.S h)) ha_mem hd_mem

/-- Glues representations `ρ₀` on `N₀` and `ρ T` on `N T` (without requiring prime-norm Frobenius
membership at every single prime) into a global `R : New.GalRep ℓ E (Fin 2)` conjugate to `ρ T`
on every `N T`. -/
theorem exists_locally_conj_of_open_subgroups {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω]
    {P : New.FinPlace E → Polynomial ℂ} {N₀ : Subgroup Gal(New.Ω/E)} [N₀.Normal]
    {ρ₀ : N₀ →* GL (Fin 2) (PadicAlgCl ℓ)} (hρ₀ : New.GaloisRep.Attached P ρ₀ N₀.subtype)
    {N : ℕ → Subgroup Gal(New.Ω/E)} [∀ T : ℕ, (N T).Normal]
    {ρ : (T : ℕ) → N T →* GL (Fin 2) (PadicAlgCl ℓ)}
    (hρ : ∀ T : ℕ, New.GaloisRep.Attached P (ρ T) (N T).subtype)
    {I : Set Gal(New.Ω/E)}
    (h_gen : ∀ H : Subgroup Gal(New.Ω/E), I ⊆ H → ∀ g : Gal(New.Ω/E), ∃ h ∈ H, g * h ∈ N₀)
    (h_kill : ∀ s ∈ I, ∀ (c : Gal(New.Ω/E)) (T : ℕ),
      ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1) :
    ∃ R : New.GalRep ℓ E (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∃ Q : ℕ → GL (Fin 2) (PadicAlgCl ℓ),
        ∀ (T : ℕ) (g : N T), R g.1 = Q T * ρ T g * (Q T)⁻¹ := by
  let K : Subgroup Gal(New.Ω/E) := (⨅ T : ℕ, (ρ T).ker.map (N T).subtype).normalCore
  have h_conj_inf (T : ℕ) : ∃ Q : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : ↥(N₀ ⊓ N T),
      (ρ₀ (Subgroup.inclusion inf_le_left g)).val * Q.val =
        Q.val * (ρ T (Subgroup.inclusion inf_le_right g)).val :=
    exists_conj_on_inf_of_attached hρ₀ (hρ T)
  choose Q hQ using h_conj_inf
  have h_conj (T : ℕ) (g : N T) (y : Gal(New.Ω/E)) (hy : y ∈ K) (hgy : g.val * y ∈ N₀) :
      ρ₀ ⟨g.val * y, hgy⟩ = Q T * ρ T g * (Q T)⁻¹ := by
    obtain ⟨y, hy_ker, rfl⟩ := Subgroup.mem_iInf.mp (Subgroup.normalCore_le _ hy) T
    have h_mul : ρ T g = ρ T (g * y) := by
      rw [(ρ T).map_mul, MonoidHom.mem_ker.mp hy_ker, mul_one]
    rw [h_mul]
    exact eq_mul_inv_of_mul_eq (Units.ext (hQ T ⟨g.val * y, hgy, (g * y).prop⟩))
  have I_subset : I ⊆ (K : Set Gal(New.Ω/E)) := fun s hs c ↦ Subgroup.mem_iInf.mpr fun T ↦ by
    obtain ⟨h_mem, h_one⟩ := h_kill s hs c T
    exact ⟨⟨c * s * c⁻¹, h_mem⟩, h_one, rfl⟩
  choose σ σ_mem mul_σ_mem using h_gen K I_subset
  have ρ₀_kills (y : N₀) (hy : y.val ∈ K) : ρ₀ y = 1 := by
    have h1y : (1 : N 0).val * y.val ∈ N₀ := by rw [OneMemClass.coe_one, one_mul]; exact y.prop
    have h := h_conj 0 1 y hy h1y
    have h_sub : (⟨(1 : N 0).val * y.val, h1y⟩ : N₀) = y := Subtype.ext (one_mul y.val)
    rw [h_sub, (ρ 0).map_one, mul_one, mul_inv_cancel] at h
    exact h
  have ρ₀_congr {x z : N₀} (h : (z.val : Gal(New.Ω/E) ⧸ K) = x.val) : ρ₀ x = ρ₀ z :=
    ρ₀.eq_iff.mpr (ρ₀_kills (z⁻¹ * x) (QuotientGroup.eq.mp h))
  have hq (a : Gal(New.Ω/E)) : ((a * σ a : Gal(New.Ω/E)) : Gal(New.Ω/E) ⧸ K) = a := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (σ_mem a), mul_one]
  have ρ₀_mul (g g' : Gal(New.Ω/E)) : ρ₀ ⟨g * g' * σ (g * g'), mul_σ_mem (g * g')⟩ =
      ρ₀ ⟨g * σ g, mul_σ_mem g⟩ * ρ₀ ⟨g' * σ g', mul_σ_mem g'⟩ := by
    rw [← ρ₀.map_mul]
    exact ρ₀_congr (by rw [Subgroup.coe_mul, QuotientGroup.mk_mul, hq, hq, hq, QuotientGroup.mk_mul])
  let R : New.GalRep ℓ E (Fin 2) := MonoidHom.mk' (fun g ↦ ρ₀ ⟨g * σ g, mul_σ_mem g⟩) ρ₀_mul
  have R_eq (x : N₀) : ρ₀ x = R x := ρ₀_congr (hq x.val)
  have R_cont : Continuous R := by
    have h_cont : Continuous fun x : N₀ ↦ R x := hρ₀.continuous.congr R_eq
    exact continuous_of_continuousAt_one R fun W hW ↦ hρ₀.isOpenMap.nhds_le 1 (h_cont.tendsto 1 hW)
  have R_nondeg : New.IsTraceNondeg R := fun x hx h_zero ↦ by
    have h_range : (Set.range fun g : Gal(New.Ω/E) ↦ (R g).val) ⊆ Set.range fun g : N₀ ↦ (ρ₀ g).val := by
      rintro _ ⟨g, rfl⟩; exact ⟨⟨g * σ g, mul_σ_mem g⟩, rfl⟩
    exact hρ₀.isTraceNondeg x (Submodule.span_mono h_range hx) fun g ↦ by rw [R_eq, h_zero]
  exact ⟨R, R_cont, R_nondeg, Q, fun T g ↦ h_conj T g (σ g.1) (σ_mem g.1) (mul_σ_mem g.1)⟩

end BiquadBase

end Lib.HilbertGalois.Carayol
