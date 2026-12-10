module

public import Lib.HilbertGalois.Carayol.CarayolIntSplitGen
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqCore
public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistAux
import Lib.ClassField.Places.TameInertia
import Lib.HilbertGalois.Carayol.CarayolEigenJumpNull
import Lib.HilbertGalois.Carayol.CarayolGaloisCoverInj
import Lib.HilbertGalois.Carayol.CarayolOddRankGlue
import Lib.HilbertGalois.Carayol.CarayolSimilCharExtAux
import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistEval
import Lib.PadicComparison.CrystallineFrobenius
import Lib.Shimura.CongruenceRelation.EichlerShimura
import Lib.Shimura.IntegralModel.TowerExistence
import Mathlib.Algebra.Azumaya.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Carayol WoodsHole Bridge Helpers (Part 2): Good Places, `ε` Embedding & Local Clauses

1. `CarayolIsGoodSplitPlace`: good split-place predicate outside `S_K ∪ {w₁.below F} ∪ {p_neat}`.
2. `carayolIsGoodSplitPlace_inducedPrime_cmEmbAt` & `carayol_exists_closure_embedding_at_cmEmbAt`:
   lifts `ιℓ ∘ cmEmbAt F d τ₀` to `ε : New.Ω →+* PadicAlgCl ℓ` and verifies that its induced place
   `w₀ = New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)` satisfies `CarayolIsGoodSplitPlace`.
3. `carayol_isGoodAt_of_eigenQuotient_at_ell` & `carayol_splitPlace_eigenQuotient_away_and_at_ell`:
   crystallinity and degree-2 Eichler–Shimura `PolyKillsAt` (both away from `ℓ` and at `u ∣ ℓ`)
   for a single `CarayolSimilSplitCoverData` inside an `IsEigenQuotient` of `⨁ₙ H^n(Y_Ω, ℚ_ℓ)`.
4. `carayolIntGenEig_eq_etaUntwist`: equates `carayolIntGenEig w g` with `(lam_e * a_T, lam_e^2 * a_S)`
   under `carayolEtaUntwistChar_apply_uniformizer`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Polynomial ModuleCat.Algebra
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GoodPlaceAndEmb

/-- Split-place goodness predicate for `(D, S_K, w₁, p_neat)` over `E_d`: covers both `Good_E`
and the distinguished place `w₀ = New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)`. -/
def CarayolIsGoodSplitPlace (D : QuatAlg F) (S_K : Finset (New.FinPlace F))
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ)
    (wE : New.FinPlace (cmCompositum F d)) : Prop :=
  D.IsSplitAtFinPlace (wE.below F) ∧
  wE.below F ∉ S_K ∧
  wE.below F ≠ w₁.below F ∧
  (p_neat : 𝓞 F) ∉ (wE.below F).asIdeal ∧
  star wE ≠ wE ∧
  wE.q = (wE.below F).q ∧
  HasSiblingPlace (wE.below F) ∧
  New.chiK d (wE.below F).q.minFac = 1

private noncomputable def liftCMToPadic {ℓ d : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (τ₀ : InfinitePlace F) :
    { ε : New.Ω →+* PadicAlgCl ℓ //
      ε.comp (algebraMap (cmCompositum F d) New.Ω) = New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀) } :=
  let E := cmCompositum F d
  let σ₀ : E →+* PadicAlgCl ℓ := New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀)
  letI : Algebra E (PadicAlgCl ℓ) := σ₀.toAlgebra
  haveI : Module.IsTorsionFree E (PadicAlgCl ℓ) := DivisionSemiring.to_moduleIsTorsionFree
  have : Algebra.IsAlgebraic E New.Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let liftHom : New.Ω →ₐ[E] PadicAlgCl ℓ := IsAlgClosed.lift
  ⟨liftHom.toRingHom, RingHom.ext fun x ↦ liftHom.commutes x⟩

omit [NumberField.IsTotallyReal F] in
/-- Constructs an embedding `ε : New.Ω →+* PadicAlgCl ℓ` restricting to `ιℓ ∘ cmEmbAt F d τ₀`
on `cmCompositum F d`, so `(intQpBar ℓ).comap ε` lies over `New.inducedPrime (cmEmbAt F d τ₀)`. -/
theorem carayol_exists_closure_embedding_at_cmEmbAt {ℓ d : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (τ₀ : InfinitePlace F) :
    ∃ ε : New.Ω →+* PadicAlgCl ℓ,
      New.ιℓ.symm.toRingHom.comp (ε.comp (algebraMap (cmCompositum F d) New.Ω)) =
        cmEmbAt F d τ₀ ∧
      New.IsPlaceOver ((New.intQpBar ℓ).comap ε)
        (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)) := by
  let E := cmCompositum F d
  let σ₀ : E →+* PadicAlgCl ℓ := New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀)
  obtain ⟨ε, hcomp⟩ := liftCMToPadic (F := F) (ℓ := ℓ) (d := d) τ₀
  refine ⟨ε, RingHom.ext fun x ↦ ?_, ?_⟩
  · have hx := congrArg (fun f : E →+* PadicAlgCl ℓ ↦ New.ιℓ.symm (f x)) hcomp
    simpa [σ₀] using hx
  · have hpl : New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) =
        New.placeOfEmb (ε.comp (algebraMap E New.Ω)) := by
      change New.placeOfEmb σ₀ = New.placeOfEmb (ε.comp (algebraMap E New.Ω))
      rw [hcomp]
    rw [hpl]
    exact New.isPlaceOver_placeOfEmb ε

/-- `w₀ = New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)` satisfies `CarayolIsGoodSplitPlace` under
the standard `u₀` hypotheses of `CarayolKugaSatoWoodsHoleProp`. -/
theorem carayolIsGoodSplitPlace_inducedPrime_cmEmbAt {ℓ d : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {D : QuatAlg F} (τ₀ : InfinitePlace F) (S_K : Finset (New.FinPlace F))
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ)
    (hchi : New.chiK d ℓ = 1)
    (hu₀_S : New.inducedPrime (p := ℓ) τ₀.embedding ∉ S_K)
    (hu₀_split : D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (hu₀_sib : HasSiblingPlace (New.inducedPrime (p := ℓ) τ₀.embedding))
    (hu₀_w1 : New.inducedPrime (p := ℓ) τ₀.embedding ≠ w₁.below F)
    (hu₀_p : (p_neat : 𝓞 F) ∉ (New.inducedPrime (p := ℓ) τ₀.embedding).asIdeal) :
    CarayolIsGoodSplitPlace D S_K w₁ p_neat (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)) := by
  let u₀ := New.inducedPrime (p := ℓ) τ₀.embedding
  let w₀ := New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)
  have hw₀_bel : w₀.below F = u₀ := inducedPrime_below_cmEmbAt (ℓ := ℓ) (Or.inl rfl)
  have hℓ_u₀ : (ℓ : 𝓞 F) ∈ u₀.asIdeal :=
    New.natCast_mem_placeOfEmb (New.ιℓ.toRingHom.comp τ₀.embedding)
  have hchi_u₀ : New.chiK d u₀.q.minFac = 1 := by
    rwa [carayol_minFac_eq_of_mem (Fact.out : ℓ.Prime) hℓ_u₀]
  obtain ⟨ε, -, hA₀⟩ := carayol_exists_closure_embedding_at_cmEmbAt (F := F) (ℓ := ℓ) (d := d) τ₀
  have hAu₀ : New.IsPlaceOver ((New.intQpBar ℓ).comap ε) u₀ :=
    hw₀_bel ▸ hA₀.isPlaceOver_below
  obtain ⟨-, wE, hwE, -, hstar, hwE_q⟩ :=
    split_decompGroup_le_galCompositumSubgroup hchi hℓ_u₀ hAu₀
  obtain rfl : w₀ = wE := hA₀.unique hwE
  refine ⟨hw₀_bel ▸ hu₀_split, hw₀_bel ▸ hu₀_S, hw₀_bel ▸ hu₀_w1, hw₀_bel ▸ hu₀_p,
    hstar, hw₀_bel ▸ hwE_q, hw₀_bel ▸ hu₀_sib, hw₀_bel ▸ hchi_u₀⟩

end GoodPlaceAndEmb

section EigenQuotientLocal

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [Algebra F E]
  [Algebra E New.Ω] [IsScalarTower F E New.Ω] {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] [NumberField E] [Algebra F E] [IsScalarTower F E New.Ω] in
/-- Any `IsEigenQuotient` on `⨁ᵢ H^{deg i}(Y_Ω, ℚ_ℓ)` is `IsGoodAt` at any `A` over `ℓ`
whenever `R ⊆ A`. -/
theorem carayol_isGoodAt_of_eigenQuotient_at_ell
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {ι σ : Type*} (deg : ι → ℕ)
    {T : ∀ i : ι, σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y))}
    {θ : σ → PadicAlgCl ℓ} {N : ℕ} {r : New.GalRep ℓ E (Fin N)}
    {Fmap : ∀ i : ι, (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun i : ι ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) Y (deg i))
      T θ r Fmap)
    {wE : New.FinPlace E} (hℓE : (ℓ : 𝓞 E) ∈ wE.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A wE)
    (hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) :
    New.GaloisRep.IsGoodAt r A := by
  have hℓ_lt : A.valuation ℓ < 1 := hA.valuation_natCast_lt_one_iff.mpr hℓE
  have h_cut := carayol_isEigenQuotient_decomp deg h_eig A
  refine ⟨fun hℓ ↦ absurd hℓ hℓ_lt.ne, fun [New.GaloisRep.PadicPlaceEmbedding E A ℓ] ↦
    h_cut.isCrystalline fun i ↦ ?_⟩
  exact (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel E hR (deg i) (W := Y)
    (ι := Empty) Empty.elim Empty.elim Empty.elim Empty.elim
    (fun _ _ _ _ _ ↦ Fintype.sum_empty _) (fun j ↦ Empty.elim j)).1

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] [NumberField E] [Algebra F E]
  [IsScalarTower F E New.Ω] in
private lemma carayol_isCrystalline_decomp'
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding E A ℓ]
    (hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) (n : ℕ) :
    New.Period.IsCrystalline (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ)
      (CommRingCat.of R) New.Ω (New.decompGroup Gal(New.Ω/E) A) Y n) :=
  (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel E hR n (W := Y)
    (ι := Empty) Empty.elim Empty.elim Empty.elim Empty.elim
    (fun _ _ _ _ _ ↦ Fintype.sum_empty _) (fun j ↦ Empty.elim j)).1

omit [NumberField.IsTotallyReal F] in
/-- Away-from-`ℓ` and at-`ℓ` `IsGoodAt` + `PolyKillsAt` for a single split cover `cov` whose
correspondence operators `(T_w, S_w)` act on `(r, Fmap)` by `(New.ιℓ aT, New.ιℓ aS)`. -/
theorem carayol_splitPlace_eigenQuotient_away_and_at_ell [New.PadicIso ℓ]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom]
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    {dY : ℕ} [SmoothOfRelativeDimension dY Y.hom]
    {ι σ : Type*} (deg : ι → ℕ)
    {T : ∀ i : ι, σ → Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y))}
    {θ : σ → PadicAlgCl ℓ} {N : ℕ} {r : New.GalRep ℓ E (Fin N)}
    {Fmap : ∀ i : ι, (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun i : ι ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        Gal(New.Ω/E) Y (deg i))
      T θ r Fmap)
    {wE : New.FinPlace E}
    (cov : CarayolSimilSplitCoverDataAt (F := F) R Y E (wE.below F)) (hcov : cov.wE = wE)
    (sT sS : σ) (aT aS : ℂ)
    (hT_corr : ∀ i : ι, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)
      cov.π₁ cov.uT (T i sT))
    (hS_corr : ∀ i : ι, IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)
      cov.π₁ cov.uS (T i sS))
    (hθ_T : θ sT = New.ιℓ aT) (hθ_S : θ sS = New.ιℓ aS)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A wE)
    (hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A) :
    New.GaloisRep.IsGoodAt r A ∧
    ∀ s : Gal(New.Ω / E), New.IsFrob A wE.q s⁻¹ →
      New.GaloisRep.PolyKillsAt r A s
        (carayolHeckePoly (wE.below F).q (New.ιℓ aT) (New.ιℓ aS)) := by
  have : FaithfulSMul (CommRingCat.of R) New.Ω :=
    (faithfulSMul_iff_algebraMap_injective (CommRingCat.of R) New.Ω).mpr
      (New.Variety.injective_of_subalgebra_of_charZero R New.Ω (algebraMap R New.Ω))
  have : IsSeparated Y.hom := inferInstance
  obtain ⟨_, hW_charted⟩ :=
    carayol_galoisCover_charted_over_Omega (R := CommRingCat.of R) (d := dY) cov.hG
  have : New.Variety.IsCharted cov.W (CommRingCat.of New.Ω) := hW_charted
  have h_inj (i : ι) : Function.Injective
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).map cov.π₁.op).hom :=
    carayol_galoisCover_ellAdicCohom_injective (ℓ := ℓ) cov.hG (deg i)
  have h_cut := carayol_isEigenQuotient_decomp deg h_eig A
  by_cases hℓ_mem : (ℓ : 𝓞 F) ∈ (wE.below F).asIdeal
  · have hℓE : (ℓ : 𝓞 E) ∈ wE.asIdeal := by
      simpa [New.FinPlace.mem_comap] using hℓ_mem
    have hℓ_lt : A.valuation ℓ < 1 := hA.valuation_natCast_lt_one_iff.mpr hℓE
    refine ⟨⟨fun hℓ ↦ absurd hℓ hℓ_lt.ne, fun [New.GaloisRep.PadicPlaceEmbedding E A ℓ] ↦
        h_cut.isCrystalline fun i ↦ carayol_isCrystalline_decomp' (Y := Y) hR (deg i)⟩,
      fun s hs ↦ ⟨fun hℓ ↦ absurd hℓ hℓ_lt.ne, fun {L hs' f} h_weil ↦ ?_⟩⟩
    have hf : wE.q = ℓ ^ f := h_weil.eq_pow_of_isFrob (by rw [← map_inv]; exact L.isFrob_iff.mpr hs)
    let m : ℕ → ℤ := fun k ↦ match k with | 0 => ((wE.below F).q : ℤ) | 1 => -1 | _ => 1
    let t_slot : ℕ → Option σ := fun k ↦ match k with | 0 => some sS | 1 => some sT | _ => none
    let T' : ∀ i : ι, Option σ → Module.End ℚ_[ℓ]
        ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω (deg i)).obj (.op Y)) :=
      fun i o ↦ match o with | some s' => T i s' | none => 1
    let θ' : Option σ → PadicAlgCl ℓ := fun o ↦ match o with | some s' => θ s' | none => 1
    have h_cut' : New.Variety.IsEigenQuotient
        (fun i : ι ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
          (New.decompGroup Gal(New.Ω/E) A) Y (deg i))
        T' θ' (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype) Fmap :=
      { map_equivariant := h_cut.map_equivariant
        span_range_eq_top := h_cut.span_range_eq_top
        map_T_eq_smul := fun i o x ↦ by
          cases o with
          | none => simp [T', θ']
          | some s' => exact h_cut.map_T_eq_smul i s' x
        exists_factor := fun M _ _ _ _ f' hf' ↦
          h_cut.exists_factor M f' (fun i s' x ↦ hf' i (some s') x) }
    have h_poly :
        carayolHeckePoly (wE.below F).q (New.ιℓ aT) (New.ιℓ aS) =
          ∑ k ∈ Finset.range 3, Polynomial.C (m k * θ' (t_slot k)) * Polynomial.X ^ k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp [carayolHeckePoly, m, t_slot, θ', hθ_T, hθ_S]; ring
    rw [h_poly]
    change New.Period.IsKilledBy
      (New.Period.matrixRep (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype)) ⟨s, hs'⟩ f _
    refine h_cut'.isKilledBy t_slot (fun i ↦ carayol_isCrystalline_decomp' (Y := Y) hR (deg i))
      h_weil fun i y ↦ ?_
    have h_cong : New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
        {r' : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r') < 1}
        ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap cov.π₁ cov.uT cov.uS) := by
      rw [← hcov] at hA hf
      exact cov.h_cong_at_ell ℓ A hA hR f hf
    have h_es := carayol_eichler_shimura_at_ell E hR cov.π₁ cov.uT cov.uS (deg i) (h_inj i)
      (T i sT) (T i sS) (hT_corr i) (hS_corr i) h_cong h_weil y
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [zero_add, m, t_slot, T', pow_zero, zero_mul, pow_one, one_mul, one_smul,
      neg_smul, Module.End.one_eq_id, LinearMap.restrictScalars_id, LinearMap.baseChange_id,
      LinearMap.id_apply]
    rw [← cov.hwE_q, hcov, hf, ← h_es]; abel_nf
  · have hℓE : (ℓ : 𝓞 E) ∉ wE.asIdeal := fun h ↦
      hℓ_mem (by simpa [New.FinPlace.mem_comap] using h)
    have hℓ_unit : IsUnit (ℓ : A) := isUnit_iff_exists_inv.mpr
      ⟨⟨(ℓ : New.Ω)⁻¹, (ValuationSubring.valuation_le_one_iff A _).mp
        (by rw [map_inv₀, hA.valuation_natCast_eq_one_iff.mpr hℓE, inv_one])⟩,
       Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))⟩
    obtain ⟨p, f, _, hp_memF, hp, hqf⟩ := (wE.below F).asIdeal.exists_prime_and_absNorm_eq_pow
    have : Fact p.Prime := ⟨hp⟩
    have hp_memE : (p : 𝓞 E) ∈ wE.asIdeal := by simpa [New.FinPlace.mem_comap] using hp_memF
    have hp_lt : A.valuation p < 1 := hA.valuation_natCast_lt_one_iff.mpr hp_memE
    have hq_eq : (wE.below F).q = p ^ f := hqf
    have h_cong := cov.h_cong_away p f A (hcov.symm ▸ hA) hR hp_lt hq_eq
    have h_iner : ∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, r g = 1 := fun g hg ↦ by
      refine Units.ext (Matrix.toLinAlgEquiv'.injective
        (LinearMap.ext_on_range h_eig.span_range_eq_top fun ⟨i, x⟩ ↦ ?_))
      have h_act := New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia
        (ℓ := ℓ) (R := CommRingCat.of R) (Γ := Gal(New.Ω/E)) (Y := Y) (n := deg i) hR hℓ_unit hp_lt hg
      change Matrix.toLinAlgEquiv' (r g : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) (Fmap i x) =
        Matrix.toLinAlgEquiv' ((1 : GL (Fin N) (PadicAlgCl ℓ)) : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) (Fmap i x)
      have h1 : Matrix.toLinAlgEquiv'
          ((1 : GL (Fin N) (PadicAlgCl ℓ)) : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) (Fmap i x) =
          Fmap i x := by
        rw [Units.val_one, map_one, Module.End.one_eq_id, LinearMap.id_apply]
      rw [h1]
      exact (h_eig.map_equivariant i g x).trans
        (by rw [h_act, Module.End.one_eq_id, LinearMap.id_apply])
    refine ⟨⟨fun _ ↦ h_iner, fun [New.GaloisRep.PadicPlaceEmbedding E A ℓ] ↦
        h_cut.isCrystalline fun i ↦ carayol_isCrystalline_decomp' (Y := Y) hR (deg i)⟩,
      fun s hs ↦ ⟨fun _ ↦ ?_, fun {L _ _} _ ↦ False.elim ?_⟩⟩
    · refine Matrix.toLinAlgEquiv'.injective
        (LinearMap.ext_on_range h_eig.span_range_eq_top fun ⟨i, x⟩ ↦ ?_)
      have h_rep (g : Gal(New.Ω/E)) :
          Matrix.toLinAlgEquiv' (r g : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) =
            New.Period.matrixRep r g := rfl
      rw [carayolHeckePoly]
      simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, AlgEquiv.commutes, map_pow, h_rep s,
        LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
        map_zero, LinearMap.zero_apply]
      rw [← map_pow (New.Period.matrixRep r) s 2, h_eig.map_equivariant, h_eig.map_equivariant]
      have hT_eq : New.ιℓ aT • Fmap i (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ)
            (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) s x) =
          Fmap i (T i sT (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ)
            (CommRingCat.of R) New.Ω Gal(New.Ω/E) Y (deg i) s x)) := by
        rw [← hθ_T]; exact (h_eig.map_T_eq_smul i sT _).symm
      have hS_eq : (((wE.below F).q : ℕ) : PadicAlgCl ℓ) • New.ιℓ aS • Fmap i x =
          Fmap i ((((wE.below F).q : ℕ) : ℚ_[ℓ]) • T i sS x) := by
        have hS0 : New.ιℓ aS • Fmap i x = Fmap i (T i sS x) := by
          rw [← hθ_S]; exact (h_eig.map_T_eq_smul i sS x).symm
        rw [hS0, Nat.cast_smul_eq_nsmul (PadicAlgCl ℓ) (wE.below F).q,
          Nat.cast_smul_eq_nsmul ℚ_[ℓ] (wE.below F).q, map_nsmul]
      have h_es := carayol_eichler_shimura_away hR hℓ_unit hp_lt cov.π₁ cov.uT cov.uS (deg i)
        (h_inj i) (T i sT) (T i sS) (hT_corr i) (hS_corr i) h_cong
        (by rw [← hq_eq, ← cov.hwE_q, hcov]; exact hs) x
      rw [← hq_eq] at h_es
      rw [hT_eq, hS_eq, ← map_sub, ← map_add, h_es, map_zero]
    · have hℓ_lt : A.valuation ℓ < 1 := L.inducesPlace.1.1 ▸
        (New.isPlaceOver_placeOfEmb (K := E) L.e).valuation_natCast_lt_one_iff.mpr
          (New.natCast_mem_placeOfEmb (L.e.comp (algebraMap E New.Ω)))
      exact (hA.valuation_natCast_eq_one_iff.mpr hℓE).not_lt hℓ_lt

end EigenQuotientLocal

section EigMatch

/-- Under `hχ_sheet` (unramifiedness of `χ_base` on `carayolStarHalfPlaces`), `carayolIntGenEig w g`
equals `lam_e * a_T` (if `g.gen.isT`) or `lam_e^2 * a_S` (if `¬ g.gen.isT`), where
`lam_e = (η_E (locIdele w ϖ_w))⁻¹`. -/
theorem carayolIntGenEig_eq_etaUntwist {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {v₁ : New.FinPlace F} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {χ_base : New.AlgHeckeChar (cmCompositum F d)} {a_T a_S : New.FinPlace F → ℂ}
    (w : QuatWeight F) (g : CarayolIntSplitGen D K v₁ d χ_base.val.1 a_T a_S)
    (hw_q : g.gen.w.q = (g.gen.w.below F).q)
    (hχ_sheet : ∀ w' ∈ carayolStarHalfPlaces (F := F) (d := d) g.p g.b,
      New.CharUnramifiedAt χ_base.val.1 w') :
    let η_E := carayolEtaUntwistChar χ_base (∑ τ : InfinitePlace F, w.detPow τ)
    let lam_e : ℂ := ((η_E.val.1 (New.locIdele g.gen.w (New.uniformizer g.gen.w)))⁻¹ : ℂˣ)
    carayolIntGenEig w g =
      if g.gen.isT then lam_e * a_T (g.gen.w.below F)
      else lam_e ^ 2 * a_S (g.gen.w.below F) := by
  intro η_E lam_e
  have hgp_memF : (g.p : 𝓞 F) ∈ (g.gen.w.below F).asIdeal := by
    have hmem_norm : ((g.gen.w.below F).q : 𝓞 F) ∈ (g.gen.w.below F).asIdeal :=
      Ideal.absNorm_mem (g.gen.w.below F).asIdeal
    rw [g.hq, Nat.cast_pow] at hmem_norm
    exact (g.gen.w.below F).isPrime.mem_of_pow_mem g.f hmem_norm
  have hgp_memE : (g.p : 𝓞 (cmCompositum F d)) ∈ g.gen.w.asIdeal := by
    simpa [New.FinPlace.mem_comap] using hgp_memF
  have heta := carayolEtaUntwistChar_apply_uniformizer χ_base
    (∑ τ : InfinitePlace F, w.detPow τ) g.hp g.hdvd g.hcop
    (hw_q.trans g.hq) hgp_memE g.hmem g.gen.hunr hχ_sheet
  have hlam_e : lam_e =
      ((g.p ^ g.f : ℂ) ^ (-(∑ τ : InfinitePlace F, w.detPow τ))) *
        (χ_base.val.1 (carayolCentralIdele (F := F) (d := d) g.hp g.b (g.p ^ g.f)
          (pow_pos g.hp.pos g.f)) : ℂ) *
        ((χ_base.val.1 (New.locIdele (star g.gen.w) (New.uniformizer (star g.gen.w))))⁻¹ : ℂˣ) := by
    have h1 : (lam_e : ℂ) =
        ((η_E.val.1 (New.locIdele g.gen.w (New.uniformizer g.gen.w)) : ℂˣ) : ℂ)⁻¹ := by
      simp [lam_e]
    rw [h1, heta, inv_inv]
  dsimp only [carayolIntGenEig]
  rw [hlam_e]

end EigMatch

end Lib.HilbertGalois.Carayol
