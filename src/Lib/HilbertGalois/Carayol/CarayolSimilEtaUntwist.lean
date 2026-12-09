module

public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistAux
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Carayol.HeckeCorrespondence
import Lib.HilbertGalois.Carayol.CarayolKilling2D
import Lib.HilbertGalois.Carayol.CarayolSimilCharExtAux
import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.HilbertGalois.Carayol.CarayolSimilUntwist
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# `η_E`-untwisting and place-level auxiliary ramification removal

Proves:
1. `carayol_etaUntwist_padicRep_to_galRep_at`: extracts a 2-dimensional `r₀` directly from the
   arbitrary-rank Kuga–Sato cohomology `PadicRep` `ρ` (before twisting, so `{0, k - 1}` jumps at
   `cmEmbAt τ₀` hold without requiring `h_wt_u₀`), then twists `r₀` by
   `η_E.avatar` (`η_E = carayolEtaUntwistChar χ_base M_det`), pinning `det` globally and `trace`
   via Cayley–Hamilton on `Good`, and establishing crystallinity + jumps `{0, k - 1}` + `PolyKillsAt`
   at `wE ∣ u₀ ∣ ℓ` under `hu_wt`.
2. `carayol_galRepData_of_forall_avoid_place`: place-level conjugation across `New.mostFrobenii`
   assembling `CarayolSplitPrimeCurveGalRepData` at exact `S` from single-place avoiding realizations.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section EtaUntwistExtraction

/-- Single-sheet/good-set 2D Galois representation output prior to place-level gluing. -/
structure CarayolPartialGalRepData (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (k : ℕ) (w : QuatWeight F)
    (a_T a_S : New.FinPlace F → ℂ) where
  ρ : New.GalRep ℓ (cmCompositum F d) (Fin 2)
  continuous : Continuous ρ
  isTraceNondeg : New.IsTraceNondeg ρ
  S_most : Finset (New.FinPlace F)
  good_most :
    ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S_most → (ℓ : 𝓞 F) ∉ v.asIdeal →
      HasSiblingPlace v → New.chiK d v.q.minFac = 1 →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = v → star wE ≠ wE → wE.q = v.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, ρ g = 1) ∧
          (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            Matrix.trace (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T v) ∧
            (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((v.q : ℂ) * a_S v))

/-- **Extract-then-twist `η_E`-untwisting**: extracts 2D `r₀` directly from Kuga–Sato `ρ` (with
untwisted jumps `{0, k - 1}` at `cmEmbAt τ₀`), twists `r₀` by `η_E.avatar`, pins `det` globally
via `cyclotomicCharIn⁻¹ * avatar (ω_D.baseChange)`, and delivers `good_away` on `Good_E` and
`good_at_ell` at any target `wE ∣ u₀ ∣ ℓ` where `η_E` is unramified under `hu_wt`. -/
theorem carayol_etaUntwist_padicRep_to_galRep_at {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hdeg : 2 ≤ Module.finrank ℚ F)
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {S_most : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    (hk : 2 ≤ k) (hwk : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (hchi : New.chiK d ℓ = 1)
    (ω_D : New.AlgHeckeChar F)
    (hω_unr : ∀ v : New.FinPlace F, v ∉ S_most → New.CharUnramifiedAt ω_D.val.1 v)
    (hω_val : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S_most →
      (ω_D.val.1 (New.locIdele v (New.uniformizer v)) : ℂ) = a_S v)
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (hχ_cm : ∀ τ : InfinitePlace F, χ_base.val.2.toAdd (cmEmbAt F d τ) = 2 - (w.k τ : ℤ) - w.detPow τ)
    (hχ_conj : ∀ τ : InfinitePlace F, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = -w.detPow τ)
    (Good_E : Set (New.FinPlace (cmCompositum F d)))
    (hGood_most : ∀ wE : New.FinPlace (cmCompositum F d),
      D.IsSplitAtFinPlace (wE.below F) → wE.below F ∉ S_most → (ℓ : 𝓞 F) ∉ (wE.below F).asIdeal →
      HasSiblingPlace (wE.below F) → New.chiK d (wE.below F).q.minFac = 1 →
      star wE ≠ wE → wE.q = (wE.below F).q → wE ∈ Good_E)
    (hη_unr : ∀ wE ∈ Good_E,
      New.CharUnramifiedAt (carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)).val.1 wE)
    (ρ : New.Period.PadicRep Gal(New.Ω / cmCompositum F d) ℓ) (hρ : Continuous ρ.rep)
    {ε : New.Ω →+* PadicAlgCl ℓ}
    (hρ_good₀ : New.GaloisRep.IsGoodAt ρ.rep ((New.intQpBar ℓ).comap ε))
    (hρ_jump₀ : New.GaloisRep.JumpsRelAt ρ.rep ((New.intQpBar ℓ).comap ε) New.GaloisRep.OccursIn
      (fun σ ↦ if σ = New.ιℓ.symm.toRingHom.comp (ε.comp (algebraMap (cmCompositum F d) New.Ω))
        then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0))
    (hρ_good : ∀ wE ∈ Good_E, ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
      let η_E := carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)
      let lam_e : ℂ := ((η_E.val.1 (New.locIdele wE (New.uniformizer wE)))⁻¹ : ℂˣ)
      New.GaloisRep.IsGoodAt ρ.rep A ∧
      ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
        New.GaloisRep.PolyKillsAt ρ.rep A s
          (carayolHeckePoly (wE.below F).q (New.ιℓ (lam_e * a_T (wE.below F)))
            (New.ιℓ (lam_e ^ 2 * a_S (wE.below F)))))
    (hρ_ell_occ : ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
      New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u →
      (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u → w.k τ = k ∧ w.detPow τ = 0) →
      ∀ wE ∈ Good_E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
        New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          New.GaloisRep.JumpsRelAt ρ.rep A New.GaloisRep.OccursIn
            (fun σ ↦ if σ = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0)) :
    ∃ G : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S,
      (∀ wE ∈ Good_E, (ℓ : 𝓞 F) ∉ (wE.below F).asIdeal → D.IsSplitAtFinPlace (wE.below F) →
        wE.q = (wE.below F).q → New.CharUnramifiedAt ω_D.val.1 (wE.below F) →
        (ω_D.val.1 (New.locIdele (wE.below F) (New.uniformizer (wE.below F))) : ℂ) = a_S (wE.below F) →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, G.ρ g = 1) ∧
          (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            Matrix.trace (G.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T (wE.below F)) ∧
            (G.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              New.ιℓ (((wE.below F).q : ℂ) * a_S (wE.below F)))) ∧
      (∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
        New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u →
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u → w.k τ = k ∧ w.detPow τ = 0) →
        ∀ wE ∈ Good_E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            New.GaloisRep.IsGoodAt G.ρ A ∧
            (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
              HasJumpsAtEmb G.ρ A (cmEmbAt F d τ₀) ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
            ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
              New.GaloisRep.PolyKillsAt G.ρ A s (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))) := by
  let E := cmCompositum F d
  let M_det : ℤ := ∑ τ : InfinitePlace F, w.detPow τ
  let η_E := carayolEtaUntwistChar χ_base M_det
  let lam_e (wE : New.FinPlace E) : ℂ := ((η_E.val.1 (New.locIdele wE (New.uniformizer wE)))⁻¹ : ℂˣ)
  let P_tw (wE : New.FinPlace E) : Polynomial (PadicAlgCl ℓ) :=
    carayolHeckePoly (wE.below F).q (New.ιℓ (lam_e wE * a_T (wE.below F)))
      (New.ιℓ (lam_e wE ^ 2 * a_S (wE.below F)))
  have hP_mon (wE : New.FinPlace E) : (P_tw wE).IsMonicOfDegree 2 := by
    have hdegP : (P_tw wE).natDegree = 2 := by
      unfold P_tw carayolHeckePoly; compute_degree!
    refine ⟨hdegP, ?_⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegP]
    simp [P_tw, carayolHeckePoly, coeff_X_pow, -map_pow]
  have h_frob : ∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E,
      (ℓ : 𝓞 E) ∉ y.place.asIdeal ∧ (P_tw y.place).IsMonicOfDegree 2 ∧
      New.GaloisRep.IsGoodAt ρ.rep y.valuationSubring ∧
      New.GaloisRep.PolyKillsAt ρ.rep y.valuationSubring y.frob (P_tw y.place) := by
    filter_upwards [carayol_cmSplit_mostFrobenii (ℓ := ℓ) (d := d) hdeg hram S_most] with y
      ⟨hvS, hvℓ, hsp, hsib, hst, hq, hchi_v⟩
    have hℓE : (ℓ : 𝓞 E) ∉ y.place.asIdeal := fun h ↦ hvℓ (by simpa [New.FinPlace.below] using h)
    have hwG : y.place ∈ Good_E := hGood_most y.place hsp hvS hvℓ hsib hchi_v hst hq
    obtain ⟨hAg, hAk⟩ := hρ_good y.place hwG y.valuationSubring y.isPlaceOver
    exact ⟨hℓE, hP_mon y.place, hAg, hAk y.frob y.isFrob_inv⟩
  obtain ⟨r₀, hr₀_cont, hr₀_ss, hr₀_char, hr₀_good, -, hr₀_ell_jumps⟩ :=
    carayol_exists_galRep2_of_goodSet ρ hρ hk h_frob hρ_good₀ hρ_jump₀ Good_E hρ_good
  let μ : Gal(New.Ω / E) →* (PadicAlgCl ℓ)ˣ := New.AlgHeckeChar.avatar η_E
  let r : New.GalRep ℓ E (Fin 2) := New.twistByChar μ r₀
  have hr_cont : Continuous r := Continuous.of_coeHom_comp
    ((Units.continuous_val.comp (New.AlgHeckeChar.continuous_avatar η_E)).smul (Units.continuous_val.comp hr₀_cont))
  have hr_ss : New.IsTraceNondeg r := by
    have hinv_g (g : Gal(New.Ω / E)) : (r₀ g).val = ((μ g)⁻¹ : (PadicAlgCl ℓ)ˣ).val • (r g).val := by
      change (r₀ g).val = ((μ g)⁻¹ : (PadicAlgCl ℓ)ˣ).val • ((μ g).val • (r₀ g).val)
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    have hspan : Submodule.span (PadicAlgCl ℓ) (Set.range fun g ↦ (r g).val) =
        Submodule.span (PadicAlgCl ℓ) (Set.range fun g ↦ (r₀ g).val) :=
      le_antisymm
        (Submodule.span_le.mpr (by
          rintro _ ⟨g, rfl⟩
          exact Submodule.smul_mem _ (μ g).val (Submodule.subset_span ⟨g, rfl⟩)))
        (Submodule.span_le.mpr (by
          rintro _ ⟨g, rfl⟩
          dsimp only; rw [hinv_g g]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)))
    intro x hx htr
    exact hr₀_ss x (hspan ▸ hx) fun g ↦ by
      rw [hinv_g g, Matrix.mul_smul, Matrix.trace_smul, htr g, smul_zero]
  have htw : ∀ g : Gal(New.Ω / E), (r g).val = (μ g).val • (r₀ g).val := fun _ ↦ rfl
  let ω_E : New.AlgHeckeChar E := New.AlgHeckeChar.baseChange (K₀ := F) (E := E) ω_D
  let μ_det : Gal(New.Ω / E) →* (PadicAlgCl ℓ)ˣ :=
    (New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ)⁻¹ * New.AlgHeckeChar.avatar ω_E
  have hμ_det_eval {wE : New.FinPlace E} (hvℓ : (ℓ : 𝓞 F) ∉ (wE.below F).asIdeal)
      (hw_q : wE.q = (wE.below F).q) (hunr_v : New.CharUnramifiedAt ω_D.val.1 (wE.below F))
      (hval_v : (ω_D.val.1 (New.locIdele (wE.below F) (New.uniformizer (wE.below F))) : ℂ) = a_S (wE.below F))
      {A : New.ClosurePlace} (hA : New.IsPlaceOver A wE)
      {s : Gal(New.Ω / E)} (hs : New.IsFrob A wE.q s⁻¹) :
      (μ_det s).val = New.ιℓ (((wE.below F).q : ℂ) * a_S (wE.below F)) := by
    have hℓE : (ℓ : 𝓞 E) ∉ wE.asIdeal := fun h ↦ hvℓ (by simpa [New.FinPlace.below] using h)
    have hωE_unr : New.CharUnramifiedAt ω_E.val.1 wE := fun u hu ↦ by
      change ω_D.val.1 (Units.map (New.adeleNorm F E) (New.locIdele wE u)) = 1
      rw [New.adeleNorm_locIdele]
      exact hunr_v _ (by
        have h1 := New.v_localNorm (K := F) (w := wE) (f := 1) (by rw [pow_one, hw_q]) u
        rw [pow_one, hu] at h1; exact h1)
    have hωE_frob : (New.AlgHeckeChar.avatar ω_E s).val = New.ιℓ (a_S (wE.below F)) := by
      rw [(carayol_avatar_away_from_ell ω_E hℓE hωE_unr hA).2 s hs]
      congr 1; rw [← hval_v]
      change (ω_D.val.1 (Units.map (New.adeleNorm F E) (New.locIdele wE (New.uniformizer wE))) : ℂ) = _
      rw [New.adeleNorm_locIdele]
      have hv_norm : Valued.v (New.localNorm F wE (New.uniformizer wE)).val = WithZero.exp (-1 : ℤ) := by
        have h1 := New.v_localNorm (K := F) (w := wE) (f := 1) (by rw [pow_one, hw_q]) (New.uniformizer wE)
        rw [pow_one, New.v_uniformizer] at h1; exact h1
      have hv_unit : Valued.v (New.localNorm F wE (New.uniformizer wE) * (New.uniformizer (wE.below F))⁻¹).val = 1 := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hv_norm, New.v_uniformizer,
          mul_inv_cancel₀ WithZero.exp_ne_zero]
      have h_eq := hunr_v _ hv_unit
      rw [map_mul, map_inv, map_mul, map_inv] at h_eq
      exact congrArg Units.val (mul_inv_eq_one.mp h_eq)
    have hcyc : ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ)⁻¹ s).val = ((wE.below F).q : PadicAlgCl ℓ) := by
      have hval1 : A.valuation ℓ = 1 := hA.valuation_natCast_eq_one_iff.mpr hℓE
      change ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) s⁻¹).val = _
      rw [show ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) s⁻¹).val =
          algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (New.cyclotomicChar New.Ω ℓ s⁻¹) from rfl,
        hs.cyclotomicChar_eq ℓ hval1, hw_q]; simp
    change ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ)⁻¹ s).val * (New.AlgHeckeChar.avatar ω_E s).val = _
    rw [hcyc, hωE_frob, map_mul, map_natCast]
  have hcont_det : Continuous (fun g : Gal(New.Ω / E) ↦ (r g).val.det) := by
    have hval : Continuous (fun g : Gal(New.Ω / E) ↦ (r g).val) := Units.continuous_val.comp hr_cont
    have hent (i j : Fin 2) : Continuous (fun g : Gal(New.Ω / E) ↦ (r g).val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hval)
    simp only [Matrix.det_fin_two]
    exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
  have hdet_eq : ∀ g : Gal(New.Ω / E), (r g).val.det = (μ_det g).val := by
    have hdense : Dense {g : Gal(New.Ω / E) | (r g).val.det = (μ_det g).val} :=
      New.dense_of_mostFrobenii <| by
        filter_upwards [hr₀_char, carayol_cmSplit_mostFrobenii (ℓ := ℓ) (d := d) hdeg hram S_most] with y
          hch ⟨hvS, hvℓ, hsp, hsib, hst, hq, hchi_v⟩
        have hℓE : (ℓ : 𝓞 E) ∉ y.place.asIdeal := fun h ↦ hvℓ (by simpa [New.FinPlace.below] using h)
        have hwG : y.place ∈ Good_E := hGood_most y.place hsp hvS hvℓ hsib hchi_v hst hq
        rw [hμ_det_eval hvℓ hq (hω_unr _ hvS) (hω_val _ hsp hvS) y.isPlaceOver y.isFrob_inv]
        have h0 := congrArg (fun Q : Polynomial (PadicAlgCl ℓ) ↦ Q.coeff 0) hch
        rw [matrix_fin2_charpoly_eq] at h0
        have hμ_frob : (μ y.frob).val = New.ιℓ ((η_E.val.1 (New.locIdele y.place (New.uniformizer y.place))) : ℂ) :=
          (carayol_avatar_away_from_ell η_E hℓE (hη_unr y.place hwG) y.isPlaceOver).2 y.frob y.isFrob_inv
        have hdet_tw : (r y.frob).val.det = (μ y.frob).val ^ 2 * (r₀ y.frob).val.det := by
          rw [htw, Matrix.det_smul, Fintype.card_fin]
        rw [hdet_tw, hμ_frob]
        have hr0_det : (r₀ y.frob).val.det =
            ((y.place.below F).q : PadicAlgCl ℓ) * New.ιℓ (lam_e y.place ^ 2 * a_S (y.place.below F)) := by
          simpa [P_tw, carayolHeckePoly, -map_pow] using h0
        rw [hr0_det, ← map_pow, mul_left_comm, ← map_mul, ← mul_assoc, ← mul_pow]
        have hcan : (η_E.val.1 (New.locIdele y.place (New.uniformizer y.place)) : ℂ) * lam_e y.place = 1 := by
          simp [lam_e]
        rw [hcan, one_pow, one_mul, map_mul, map_natCast]
    exact congrFun (Continuous.ext_on hdense hcont_det (Units.continuous_val.comp (by fun_prop)) fun _ hg ↦ hg)
  have haway_of : ∀ wE ∈ Good_E, (ℓ : 𝓞 F) ∉ (wE.below F).asIdeal → D.IsSplitAtFinPlace (wE.below F) →
      wE.q = (wE.below F).q → New.CharUnramifiedAt ω_D.val.1 (wE.below F) →
      (ω_D.val.1 (New.locIdele (wE.below F) (New.uniformizer (wE.below F))) : ℂ) = a_S (wE.below F) →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω / E) A, r g = 1) ∧
        (∀ s : Gal(New.Ω / E), New.IsFrob A wE.q s⁻¹ →
          Matrix.trace (r s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T (wE.below F)) ∧
          (r s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
            New.ιℓ (((wE.below F).q : ℂ) * a_S (wE.below F))) := by
    intro wE hwG hvℓ _ hq hunr_v hval_v A hA
    have hℓE : (ℓ : 𝓞 E) ∉ wE.asIdeal := fun h ↦ hvℓ (by simpa [New.FinPlace.below] using h)
    obtain ⟨hAg, hAk⟩ := hr₀_good wE hwG A hA
    obtain ⟨hμ_in, hμ_fr⟩ := carayol_avatar_away_from_ell η_E hℓE (hη_unr wE hwG) hA
    refine ⟨fun g hg ↦ Units.ext ?_, fun s hs ↦ ?_⟩
    · rw [htw, hμ_in g hg, hAg.1 (hA.valuation_natCast_eq_one_iff.mpr hℓE) g hg]; simp
    · have hdet : (r s).val.det = New.ιℓ (((wE.below F).q : ℂ) * a_S (wE.below F)) :=
        (hdet_eq s).trans (hμ_det_eval hvℓ hq hunr_v hval_v hA hs)
      have haev0 : Polynomial.aeval (r₀ s).val (P_tw wE) = 0 :=
        (hAk s hs).1 (hA.valuation_natCast_eq_one_iff.mpr hℓE)
      have hμ_val : (μ s).val = New.ιℓ ((η_E.val.1 (New.locIdele wE (New.uniformizer wE))) : ℂ) := hμ_fr s hs
      have hμ_ne : (μ s).val ≠ 0 := (μ s).ne_zero
      have hcan : (μ s).val * New.ιℓ (lam_e wE) = 1 := by
        rw [hμ_val, ← map_mul]; simp [lam_e]
      have haev : Polynomial.aeval (r s).val
          (X ^ 2 - C (New.ιℓ (a_T (wE.below F))) * X + C (New.ιℓ (((wE.below F).q : ℂ) * a_S (wE.below F)))) = 0 := by
        have hcomp := congrArg (fun M ↦ ((μ s).val ^ 2) • M) haev0
        simp only [P_tw, carayolHeckePoly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
          smul_add, smul_sub, smul_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul] at hcomp ⊢
        have hr_eq : (r s).val = (μ s).val • (r₀ s).val := htw s
        rw [hr_eq, pow_two ((μ s).val • (r₀ s).val), smul_mul_smul_comm, ← sq]
        have h1 : (μ s).val ^ 2 • (New.ιℓ (lam_e wE) • (New.ιℓ (a_T (wE.below F)) • (r₀ s).val)) =
            New.ιℓ (a_T (wE.below F)) • ((μ s).val • (r₀ s).val) := by
          rw [smul_smul, smul_smul, smul_smul]
          congr 1
          calc (μ s).val ^ 2 * New.ιℓ (lam_e wE) * New.ιℓ (a_T (wE.below F))
              = ((μ s).val * New.ιℓ (lam_e wE)) * (New.ιℓ (a_T (wE.below F)) * (μ s).val) := by ring
            _ = New.ιℓ (a_T (wE.below F)) * (μ s).val := by rw [hcan, one_mul]
        have h2 : (μ s).val ^ 2 • (((wE.below F).q : PadicAlgCl ℓ) •
              ((New.ιℓ (lam_e wE) • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ^ 2 *
                (New.ιℓ (a_S (wE.below F)) • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))))) =
            (((wE.below F).q : PadicAlgCl ℓ) • (New.ιℓ (a_S (wE.below F)) •
              (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)))) := by
          rw [pow_two (New.ιℓ (lam_e wE) • _), smul_mul_smul_comm, smul_mul_smul_comm,
            one_mul, one_mul, smul_smul, smul_smul, smul_smul]
          congr 1
          calc (μ s).val ^ 2 * ((wE.below F).q : PadicAlgCl ℓ) * (New.ιℓ (lam_e wE) * New.ιℓ (lam_e wE) * New.ιℓ (a_S (wE.below F)))
              = ((wE.below F).q : PadicAlgCl ℓ) * (((μ s).val * New.ιℓ (lam_e wE)) ^ 2 * New.ιℓ (a_S (wE.below F))) := by ring
            _ = ((wE.below F).q : PadicAlgCl ℓ) * New.ιℓ (a_S (wE.below F)) := by rw [hcan, one_pow, one_mul]
        rw [h1, h2] at hcomp
        simpa [pow_two] using hcomp
      exact ⟨trace_eq_of_det_eq_of_aeval_quad_eq_zero (r s) _ _ haev hdet, hdet⟩
  refine ⟨⟨r, hr_cont, hr_ss, S_most, fun v hsp hvS hvℓ hsib hchi_v wE hw_bel hst hq A hA ↦ by
      subst hw_bel
      exact haway_of wE (hGood_most wE hsp hvS hvℓ hsib hchi_v hst hq) hvℓ hsp hq
        (hω_unr _ hvS) (hω_val _ hsp hvS) A hA⟩, haway_of, ?_⟩
  intro u huℓ hu_sib hu_ind hu_sp hu_wt wE hwG hw_bel hw_st hw_q A hA
  have hℓE : (ℓ : 𝓞 E) ∈ wE.asIdeal := by rw [← hw_bel] at huℓ; simpa [New.FinPlace.below] using huℓ
  have hM_eq : M_det = -∑ τ : InfinitePlace F, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) := by
    simp [M_det, hχ_conj]
  obtain ⟨hAg, hAk⟩ := hr₀_good wE hwG A hA
  obtain ⟨-, hlg, hlj, hlk⟩ := New.GaloisRep.localConditions_twist A htw
  have hμ_loc : New.GaloisRep.IsGoodAt (New.scalarRep μ) A ∧
      (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
        New.GaloisRep.HasJumpsAt (New.scalarRep μ) A (fun _ : E →+* ℂ ↦ {0})) ∧
      ∀ s : Gal(New.Ω / E), New.IsFrob A wE.q s⁻¹ →
        New.GaloisRep.PolyKillsAt (New.scalarRep μ) A s
          (X - C (New.ιℓ (η_E.val.1 (New.locIdele wE (New.uniformizer wE))).val)) := by
    rcases cmCompositum_inducedPrime_cmEmbAt_dichotomy (F := F) hchi hℓE with hsheet | hsheet
    · have htype0 : ∀ σ : E →+* ℂ, New.inducedPrime (p := ℓ) σ = wE → η_E.val.2.toAdd σ = -((0 : ℕ) : ℤ) := by
        intro σ hσ; obtain ⟨τ, rfl⟩ := hsheet σ hσ
        have hτ : New.inducedPrime (p := ℓ) τ.embedding = u :=
          (inducedPrime_below_cmEmbAt (ℓ := ℓ) (Or.inl rfl)).symm.trans ((congrArg (·.below F) hσ).trans hw_bel)
        rw [carayolEtaUntwistChar_type_cmEmbAt χ_base M_det hM_eq τ, hχ_conj τ, (hu_wt τ hτ).2]; simp
      obtain ⟨hg, hj, hk_p⟩ := carayol_avatar_negConstType_local_props η_E 0 (hη_unr wE hwG) htype0 hA
      refine ⟨hg, fun _ ↦ hj.congr hA fun σ hσ ↦ by simp [htype0 σ hσ], hk_p⟩
    · let d_star : ℕ := ∑ τ' : InfinitePlace F, (w.k τ' - 2) - (k - 2)
      have hk_le_sum : k - 2 ≤ ∑ τ' : InfinitePlace F, (w.k τ' - 2) := by
        have hmem : τ₀ ∈ (Finset.univ : Finset (InfinitePlace F)) := Finset.mem_univ τ₀
        have hle := Finset.single_le_sum (f := fun τ' : InfinitePlace F ↦ w.k τ' - 2) (fun _ _ ↦ Nat.zero_le _) hmem
        rwa [(hu_wt τ₀ hu_ind).1] at hle
      have htype_pos : ∀ σ : E →+* ℂ, New.inducedPrime (p := ℓ) σ = wE → η_E.val.2.toAdd σ = (d_star : ℤ) := by
        intro σ hσ; obtain ⟨τ, rfl⟩ := hsheet σ hσ
        have hτ : New.inducedPrime (p := ℓ) τ.embedding = u :=
          (inducedPrime_below_cmEmbAt (ℓ := ℓ) (Or.inr rfl)).symm.trans ((congrArg (·.below F) hσ).trans hw_bel)
        rw [carayolEtaUntwistChar_type_conj χ_base M_det τ]
        have hsum_eq : ∑ τ' : InfinitePlace F, χ_base.val.2.toAdd (cmEmbAt F d τ') =
            -(∑ τ' : InfinitePlace F, ((w.k τ' - 2 : ℕ) : ℤ)) - M_det := by
          have hterm (τ' : InfinitePlace F) :
              χ_base.val.2.toAdd (cmEmbAt F d τ') = -((w.k τ' - 2 : ℕ) : ℤ) - w.detPow τ' := by
            rw [hχ_cm τ']; have := hwk τ'; omega
          simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, M_det]
        rw [hsum_eq, hχ_cm τ, (hu_wt τ hτ).1, (hu_wt τ hτ).2]
        have hd_cast : (d_star : ℤ) = (∑ τ' : InfinitePlace F, ((w.k τ' - 2 : ℕ) : ℤ)) - ((k - 2 : ℕ) : ℤ) := by
          dsimp only [d_star]; rw [Int.ofNat_sub hk_le_sum, Nat.cast_sum]
        rw [hd_cast]; omega
      obtain ⟨hg, -, hk_p⟩ := carayol_avatar_posConstType_local_props η_E d_star (hη_unr wE hwG) htype_pos hA
      refine ⟨hg, fun hcm ↦ ?_, hk_p⟩
      exfalso; obtain ⟨τ, hτ⟩ := hsheet (cmEmbAt F d τ₀) hcm
      exact cmEmbAt_ne_conj_cmEmbAt τ τ₀ hτ.symm
  obtain ⟨hμ_good, hμ_jump, hμ_kill⟩ := hμ_loc
  refine ⟨hlg hAg hμ_good, fun hwE_cm ↦ ?_, fun s hs ↦ ?_⟩
  · have hr0_j : HasJumpsAtEmb r₀ A (cmEmbAt F d τ₀) ({0, (k : ℤ) - 1} : Multiset ℤ) :=
      hr₀_ell_jumps wE hwG A hA (cmEmbAt F d τ₀)
        (hρ_ell_occ u huℓ hu_sib hu_ind hu_sp hu_wt wE hwG hw_bel hw_st hw_q hwE_cm A hA)
    have hocc : New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn
        (fun σ ↦ if σ = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) :=
      (hlj (hasJumpsAtEmb_to_occursIn hr0_j) (hμ_jump hwE_cm)).congr hA fun σ _ ↦ by
        by_cases hσ : σ = cmEmbAt F d τ₀ <;> simp [hσ]
    exact carayol_hasJumpsAtEmb_of_occursIn_fin2 (hlg hAg hμ_good) hk (cmEmbAt F d τ₀) hocc
  · set uη : ℂˣ := η_E.val.1 (New.locIdele wE (New.uniformizer wE))
    have hc_ne : New.ιℓ ((uη⁻¹ : ℂˣ) : ℂ) ≠ 0 := by simp
    have hcomp := carayolHeckePoly_twist_comp (R := PadicAlgCl ℓ) u.q
      (New.ιℓ (a_T u)) (New.ιℓ (a_S u)) hc_ne
    have hinv : (New.ιℓ ((uη⁻¹ : ℂˣ) : ℂ))⁻¹ = New.ιℓ (uη : ℂ) := by
      rw [← map_inv₀]; congr 1; rw [Units.val_inv_eq_inv_val, inv_inv]
    rw [hinv] at hcomp
    refine hlk ?_ (hμ_kill s hs)
    rw [show (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u))).comp (C (New.ιℓ (uη : ℂ)) * X) = _ from hcomp]
    refine (hAk s hs).of_dvd ?_
    have hmul_eq : P_tw wE =
        carayolHeckePoly u.q (New.ιℓ ((uη⁻¹ : ℂˣ) : ℂ) * New.ιℓ (a_T u))
          (New.ιℓ ((uη⁻¹ : ℂˣ) : ℂ) ^ 2 * New.ιℓ (a_S u)) := by
      dsimp only [P_tw, lam_e]; rw [hw_bel]; simp [uη, map_mul, map_pow]
    rw [← hmul_eq]; exact dvd_mul_left _ _

end EtaUntwistExtraction

end Lib.HilbertGalois.Carayol
