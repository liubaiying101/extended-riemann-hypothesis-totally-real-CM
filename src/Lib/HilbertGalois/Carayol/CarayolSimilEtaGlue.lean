module

public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwist
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeGlue
import Lib.HilbertGalois.Carayol.CarayolSimilUntwist
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Place-Level Auxiliary Ramification Removal

Proves `carayol_galRepData_of_forall_avoid_place`: glues single-place avoiding realizations
`CarayolPartialGalRepData` into `CarayolSplitPrimeCurveGalRepData` at exact `S` via conjugation
across `New.mostFrobenii`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Place-level auxiliary ramification removal**: given one base `CarayolPartialGalRepData` `h₀`
and single-place avoiding realizations for every good split `wE` (away from `ℓ` and above `u₀ ∣ ℓ`),
assembles `CarayolSplitPrimeCurveGalRepData` at exact `S`. -/
def carayol_galRepData_of_forall_avoid_place {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hdeg : 2 ≤ Module.finrank ℚ F) (hk : 2 ≤ k) {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F}
    (hram : D.ramFinPlaces = ∅ ∨ ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {S : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    (h₀ : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S)
    (h_away : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
      HasSiblingPlace v → New.chiK d v.q.minFac = 1 →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = v → star wE ≠ wE → wE.q = v.q →
        ∃ h₁ : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S,
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, h₁.ρ g = 1) ∧
            (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
              Matrix.trace (h₁.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T v) ∧
              (h₁.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((v.q : ℂ) * a_S v)))
    (h_ell : ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
      New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u → u ∉ S →
      (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u → w.k τ = k ∧ w.detPow τ = 0) →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = u → star wE ≠ wE → wE.q = u.q →
        ∃ h₁ : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S,
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            New.GaloisRep.IsGoodAt h₁.ρ A ∧
            (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
              HasJumpsAtEmb h₁.ρ A (cmEmbAt F d τ₀) ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
            ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
              New.GaloisRep.PolyKillsAt h₁.ρ A s (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))) :
    CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S a_T a_S := by
  classical
  let E := cmCompositum F d
  have hcont_tr {ρ : New.GalRep ℓ E (Fin 2)} (hρ : Continuous ρ) :
      Continuous (fun g : Gal(New.Ω / E) ↦ (ρ g).val.trace) := by
    have hval : Continuous (fun g : Gal(New.Ω / E) ↦ (ρ g).val) := Units.continuous_val.comp hρ
    have hent (i j : Fin 2) : Continuous (fun g : Gal(New.Ω / E) ↦ (ρ g).val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hval)
    simp only [Matrix.trace_fin_two]; exact (hent 0 0).add (hent 1 1)
  have hconj_of (h₁ : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S) :
      ∃ Q : GL (Fin 2) (PadicAlgCl ℓ),
        ∀ g : Gal(New.Ω / E), (h₁.ρ g).val * Q.val = Q.val * (h₀.ρ g).val := by
    have htr_all : ∀ g : Gal(New.Ω / E), (h₁.ρ g).val.trace = (h₀.ρ g).val.trace := by
      have hdense : Dense {g : Gal(New.Ω / E) | (h₁.ρ g).val.trace = (h₀.ρ g).val.trace} :=
        New.dense_of_mostFrobenii <| by
          filter_upwards [carayol_cmSplit_mostFrobenii (ℓ := ℓ) (d := d) hdeg hram (h₀.S_most ∪ h₁.S_most)] with y
            ⟨hvS, hvℓ, hsp, hsib, hst, hq, hchi_v⟩
          have h1 := (h₁.good_most (y.place.below F) hsp (Finset.notMem_union.mp hvS).2 hvℓ hsib
            hchi_v y.place rfl hst hq y.valuationSubring y.isPlaceOver).2 y.frob y.isFrob_inv
          have h0 := (h₀.good_most (y.place.below F) hsp (Finset.notMem_union.mp hvS).1 hvℓ hsib
            hchi_v y.place rfl hst hq y.valuationSubring y.isPlaceOver).2 y.frob y.isFrob_inv
          exact h1.1.trans h0.1.symm
      exact congrFun (Continuous.ext_on hdense (hcont_tr h₁.continuous) (hcont_tr h₀.continuous) fun _ hg ↦ hg)
    exact New.IsTraceNondeg.exists_conj_of_trace_eq
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))).comp h₀.ρ)
      h₁.isTraceNondeg (AlgHom.id (PadicAlgCl ℓ) _) h₀.isTraceNondeg.hasSemiprimeSpan htr_all
  refine ⟨h₀.ρ, h₀.continuous, h₀.isTraceNondeg, ?_, ?_⟩
  · intro v hsp hvS hvℓ hsib hchi_p wE hw_bel hst hq A hA
    obtain ⟨h₁, hh₁⟩ := h_away v hsp hvS hvℓ hsib hchi_p wE hw_bel hst hq
    obtain ⟨Q, hQ⟩ := hconj_of h₁
    have hρ_eq (g : Gal(New.Ω / E)) : h₀.ρ g = Q⁻¹ * h₁.ρ g * Q := Units.ext <| by
      simpa [Matrix.mul_assoc] using (congrArg (Q.val⁻¹ * ·) (hQ g)).symm
    obtain ⟨h1_in, h1_fr⟩ := hh₁ A hA
    refine ⟨fun g hg ↦ by rw [hρ_eq g, h1_in g hg, mul_one, inv_mul_cancel], fun s hs ↦ ?_⟩
    obtain ⟨htr, hdet⟩ := h1_fr s hs
    rw [show (h₀.ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = Q.val⁻¹ * (h₁.ρ s).val * Q.val by
      simpa using congrArg Units.val (hρ_eq s)]
    exact ⟨by simpa [Matrix.trace_mul_cycle, Q.val_inv] using htr, by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.coe_units_inv,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul, hdet]⟩
  · intro u huℓ hu_sib hu_ind hu_sp huS hu_wt wE hw_bel hst hq A hA
    obtain ⟨h₁, hh₁⟩ := h_ell u huℓ hu_sib hu_ind hu_sp huS hu_wt wE hw_bel hst hq
    obtain ⟨Q, hQ⟩ := hconj_of h₁
    obtain ⟨hgood, hjumps, hkills⟩ := hh₁ A hA
    have h₀_good := isGoodAt_of_conj_on_split_decomp (F := E) (E := E) (MonoidHom.id _)
      (fun _ _ ↦ rfl) (fun g _ ↦ ⟨g, rfl⟩) hQ hgood
    refine ⟨h₀_good, fun hwE_cm ↦ ?_, fun s hs ↦ ?_⟩
    · have h_occ_A : New.GaloisRep.JumpsRelAt h₁.ρ
          (ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω))
          New.GaloisRep.OccursIn
          (fun σ : E →+* ℂ ↦ if σ.comp (RingHom.id E) = cmEmbAt F d τ₀
            then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) := by
        rw [show ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A from by ext; rfl]
        simpa only [RingHom.comp_id] using hasJumpsAtEmb_to_occursIn (hjumps hwE_cm)
      have h_occ : New.GaloisRep.JumpsRelAt h₀.ρ A New.GaloisRep.OccursIn
          (fun σ : E →+* ℂ ↦ if σ = cmEmbAt F d τ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) :=
        New.GaloisRep.jumpsRelAt_of_retract (φ := MonoidHom.id _) (A := A)
          (r := h₀.ρ) (r' := h₁.ρ) (RingEquiv.refl New.Ω) (RingHom.id E)
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) Filter.univ_mem (fun g _ ↦ hQ g) Q.inv_val Q.val_inv h_occ_A
      exact carayol_hasJumpsAtEmb_of_occursIn_fin2 h₀_good hk (cmEmbAt F d τ₀) h_occ
    · have h_kill_A : New.GaloisRep.PolyKillsAt h₁.ρ
          (ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω)) s
          (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u))) := by
        rw [show ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A from by ext; rfl]
        exact hkills s hs
      exact New.GaloisRep.polyKillsAt_of_retract (φ := MonoidHom.id _)
        (r := h₀.ρ) (r' := h₁.ρ) (A := A) (RingEquiv.refl New.Ω) (fun _ _ ↦ rfl) Filter.univ_mem
        (fun g _ ↦ hQ g) Q.inv_val (Set.mem_univ s) h_kill_A

end Lib.HilbertGalois.Carayol
