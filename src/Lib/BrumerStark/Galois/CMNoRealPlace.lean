module

public import Lib.BrumerStark.Galois.DirichletRecip
public import Lib.BrumerStark.Galois.InertiaCyclotomic
public import Lib.BrumerStark.Galois.PrimitiveEigenvector
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.BrumerStark.Ribet.FiniteIndexIrreducible
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.BrumerStark.Galois.DirichletConst
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Absence of Real Places on the Inducing CM Quadratic Field

Shows that if an `ℓ`-ordinary Galois representation `ρ` of parallel weight `k ≥ 3` over a number
field `F` is induced from an open index-2 subgroup `K_grp = subspaceStabilizer ρK (K' ∙ w)`, then
its fixed field `L := New.fixedFieldOf K_grp` has no real places (`∀ c, New.IsComplexConj c → c ∉ K_grp`),
using `exists_dirichlet_unit_prod_eq_one_of_local_cyc` and `dirichlet_eq_at_realPlaces`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertModularForms Pointwise
open scoped NumberField Matrix nonZeroDivisors

namespace Lib.BrumerStark.Galois

/-- In `K'²`, if `w ∈ L`, `w' ∈ L'` with `L ⊓ L' = ⊥`, `w ≠ 0`, `w' ≠ 0`, then the `2 × 2` matrix
with columns `w, w'` is invertible, and any matrix acting by scalars `a, b` on `w, w'` has trace
`a + b`. -/
lemma trace_eq_add_of_eigenvectors {K' : Type*} [Field K']
    {L L' : Submodule K' (Fin 2 → K')} (hinf : L ⊓ L' = ⊥)
    {w w' : Fin 2 → K'} (hwL : w ∈ L) (hw'L' : w' ∈ L') (hw0 : w ≠ 0) (hw'0 : w' ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) K'} {a b : K'}
    (hAw : A *ᵥ w = a • w) (hAw' : A *ᵥ w' = b • w') :
    Matrix.trace A = a + b := by
  let Q : Matrix (Fin 2) (Fin 2) K' := Matrix.of fun i j ↦ if j = 0 then w i else w' i
  have hQ_det : Q.det ≠ 0 := by
    intro hdet0
    rw [Matrix.det_fin_two] at hdet0
    have hrel : w 0 * w' 1 = w' 0 * w 1 := sub_eq_zero.mp (by simpa [Q] using hdet0)
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := fun h1 ↦ hw0 (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      have hprod0 : w' 0 * w 1 = 0 := by rw [← hrel, h0, zero_mul]
      have hw'0_zero : w' 0 = 0 := (mul_eq_zero.mp hprod0).resolve_right h1
      have hsm : w' = (w' 1 / w 1) • w := funext fun i ↦ by
        fin_cases i
        · simp [h0, hw'0_zero]
        · simp [div_mul_cancel₀ _ h1]
      exact hw'0 ((Submodule.mem_bot K').mp (hinf ▸ ⟨hsm ▸ L.smul_mem _ hwL, hw'L'⟩))
    · have hsm : w' = (w' 0 / w 0) • w := funext fun i ↦ by
        fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · change w' 1 = (w' 0 / w 0) * w 1; field_simp [h0]; rw [mul_comm (w' 1), hrel]
      exact hw'0 ((Submodule.mem_bot K').mp (hinf ▸ ⟨hsm ▸ L.smul_mem _ hwL, hw'L'⟩))
  let Qg : GL (Fin 2) K' := Matrix.nonsingInvUnit Q (isUnit_iff_ne_zero.mpr hQ_det)
  have hAQ : A * Q = Q * Matrix.diagonal ![a, b] := by
    ext i j; fin_cases j
    · have h1 := congrFun hAw i
      simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
    · have h1 := congrFun hAw' i
      simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
  have hconj : ((Qg⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') * A * Q = Matrix.diagonal ![a, b] := by
    rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc]
    have hinv : ((Qg⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') * Q = 1 := by
      change ((Qg⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') *
        (Qg : Matrix (Fin 2) (Fin 2) K') = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hinv, Matrix.one_mul]
  have htr : Matrix.trace (((Qg⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') * A * Q) = Matrix.trace A := by
    have h1 : Q * ((Qg⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') = 1 := by
      change (Qg : Matrix (Fin 2) (Fin 2) K') *
        ((Qg⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K') = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc Q, h1, Matrix.one_mul]
  rw [← htr, hconj, Matrix.trace_diagonal, Fin.sum_univ_two]; rfl

/-- Given an open index-2 subgroup `K_grp = subspaceStabilizer ρK (K' ∙ w)` with `g₀ ∉ K_grp` and
`L' = ρK(g₀) • (K' ∙ w)` (`(K' ∙ w) ⊓ L' = ⊥`), no complex conjugation lies in `K_grp`. -/
theorem complexConj_not_mem_index_two_stab {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {k : ℕ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}
    (hcont : IsAdicContinuousRep ρ)
    (hunram : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1)
    {M : ℕ} (hM_pos : 0 < M)
    (hdet_pow : ∀ g : Gal(New.Ω/F), (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M =
      algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)))
    (hord : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
        ∃ (u : O') (Mat : GL (Fin 2) (FractionRing O')),
          IsOrdinaryBasisAt ρ A (Ideal.absNorm v.asIdeal) u Mat)
    {w : Fin 2 → FractionRing O'} (hw0 : w ≠ 0)
    (K_grp : Subgroup Gal(New.Ω/F)) [Fact (IsOpen (K_grp : Set Gal(New.Ω/F)))]
    (hK_eq : K_grp = Ribet.subspaceStabilizer
      ((Matrix.GeneralLinearGroup.map (algebraMap O' (FractionRing O'))).comp ρ)
      (Submodule.span (FractionRing O') {w}))
    (hK_norm : K_grp.Normal) {g₀ : Gal(New.Ω/F)}
    {L' : Submodule (FractionRing O') (Fin 2 → FractionRing O')}
    (hL' : L' = (Submodule.span (FractionRing O') {w}).map (Matrix.toLin' (repMatrixK ρ g₀)))
    (hinf : Submodule.span (FractionRing O') {w} ⊓ L' = ⊥) :
    ∀ c : Gal(New.Ω/F), New.IsComplexConj c → c ∉ K_grp := by
  classical
  let K' := FractionRing O'
  let L_sub : Submodule K' (Fin 2 → K') := Submodule.span K' {w}
  let L : IntermediateField F New.Ω := New.fixedFieldOf K_grp
  let embK : Gal(New.Ω/L) →* Gal(New.Ω/F) :=
    { toFun := AlgEquiv.restrictScalars F, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hemb_cont : Continuous embK :=
    (New.isClosedEmbedding_galois_restrict (K := F) (L := L) embK fun _ _ ↦ rfl).1.continuous
  have hemb_mem : ∀ h : Gal(New.Ω/L), embK h ∈ K_grp := fun h ↦ by
    have hfix : embK h ∈ fixingSubgroup Gal(New.Ω/F) (L : Set New.Ω) :=
      (mem_fixingSubgroup_iff _).mpr fun x hx ↦ h.commutes ⟨x, hx⟩
    rwa [New.fixingSubgroup_fixedFieldOf K_grp] at hfix
  have hemb_inj : Function.Injective embK := fun h₁ h₂ h ↦
    AlgEquiv.ext fun x ↦ AlgEquiv.ext_iff.mp h x
  have hofK : ∀ g ∈ K_grp, ∃ h : Gal(New.Ω/L), embK h = g := fun g hg ↦
    ⟨{ toRingEquiv := g.toRingEquiv
       commutes' := fun ⟨x, hx⟩ ↦ hx ⟨g, hg⟩ }, AlgEquiv.ext fun _ ↦ rfl⟩
  let ρL : Gal(New.Ω/L) →* GL (Fin 2) O' := ρ.comp embK
  have hρL_cont : IsAdicContinuousRep ρL := fun n ↦ (hcont n).preimage hemb_cont
  have heig_L : ∀ h : Gal(New.Ω/L), ∃ c : K', repMatrixK ρL h *ᵥ w = c • w := fun h ↦ by
    have hmem : embK h ∈ Ribet.subspaceStabilizer
        ((Matrix.GeneralLinearGroup.map (algebraMap O' K')).comp ρ) L_sub := hK_eq ▸ hemb_mem h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hmem w (Submodule.subset_span (Set.mem_singleton w)))
    exact ⟨c, hc.symm⟩
  obtain ⟨χ₁, χ₂, hχ₁_cont, _, htr_L, hdet_L, hone_L, heig_χ₁⟩ :=
    exists_primitive_eigenvector_chars hρL_cont hw0 heig_L
  -- Conjugation by `g₀` swaps `χ₁` and `χ₂`
  choose conj_g₀ hconj_g₀ using fun h : Gal(New.Ω/L) ↦
    hofK (g₀⁻¹ * embK h * g₀) (hK_norm.conj_mem' (embK h) (hemb_mem h) g₀)
  have hχ₂_eq : ∀ h : Gal(New.Ω/L), χ₂ h = χ₁ (conj_g₀ h) := fun h ↦ by
    let w' : Fin 2 → K' := repMatrixK ρ g₀ *ᵥ w
    have hw'0 : w' ≠ 0 := fun h0 ↦ hw0 <| by
      have h1 := congrArg (repMatrixK ρ g₀⁻¹ *ᵥ ·) h0
      have hinv : repMatrixK ρ g₀⁻¹ * repMatrixK ρ g₀ = 1 := by
        simp only [repMatrixK, ← Matrix.map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel,
          map_one, Units.val_one]
        exact Matrix.map_one (algebraMap O' K') (map_zero _) (map_one _)
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hw'L' : w' ∈ L' := hL' ▸ Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton w))
    have hAw' : repMatrixK ρL h *ᵥ w' = algebraMap O' K' (χ₁ (conj_g₀ h) : O') • w' := by
      have hcomm : repMatrixK ρL h * repMatrixK ρ g₀ = repMatrixK ρ g₀ * repMatrixK ρL (conj_g₀ h) := by
        simp only [ρL, MonoidHom.comp_apply, repMatrixK, ← Matrix.map_mul, ← Units.val_mul,
          ← map_mul, hconj_g₀ h]; group
      rw [show repMatrixK ρL h *ᵥ w' = (repMatrixK ρL h * repMatrixK ρ g₀) *ᵥ w by
            rw [Matrix.mulVec_mulVec],
        hcomm, ← Matrix.mulVec_mulVec, heig_χ₁ (conj_g₀ h), Matrix.mulVec_smul]
    have htrK := trace_eq_add_of_eigenvectors hinf (Submodule.subset_span (Set.mem_singleton w))
      hw'L' hw0 hw'0 (heig_χ₁ h) hAw'
    have htrO : (χ₁ h : O') + (χ₂ h : O') = (χ₁ h : O') + (χ₁ (conj_g₀ h) : O') := by
      apply IsFractionRing.injective O' K'
      rw [map_add, map_add, ← map_add, ← htr_L h]
      simpa [repMatrixK, Matrix.trace_fin_two] using htrK
    exact Units.ext (add_left_cancel htrO)
  -- At each `u ∣ ℓ` of `L`, exactly one of `χ₁, χ₂` is trivial on `I_{placeOver u}`
  have h_dich_L : ∀ u : New.FinPlace L, (ℓ : 𝓞 L) ∈ u.asIdeal →
      ((∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver u), χ₁ h = 1) ∨
       (∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver u), χ₂ h = 1)) ∧
      ¬ ((∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver u), χ₁ h = 1) ∧
         (∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver u), χ₂ h = 1)) := fun u huℓ ↦ by
    have hvℓ : (ℓ : 𝓞 F) ∈ (u.below F).asIdeal := by
      change algebraMap (𝓞 F) (𝓞 L) (ℓ : 𝓞 F) ∈ u.asIdeal; simpa using huℓ
    have hAu : New.IsPlaceOver (New.placeOver u) (u.below F) := u.isPlaceOver_placeOver.isPlaceOver_below
    obtain ⟨uVal, Mat, hMat⟩ := hord (u.below F) hvℓ (New.placeOver u) hAu
    let I := New.inertiaGroup Gal(New.Ω/L) (New.placeOver u)
    have hor : (∀ h ∈ I, χ₁ h = 1) ∨ (∀ h ∈ I, χ₂ h = 1) := by
      have hpt : ∀ h : I, h ∈ (χ₁.comp I.subtype).ker ∨ h ∈ (χ₂.comp I.subtype).ker := fun h ↦ by
        have hgI : embK h.1 ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver u) := h.2
        set X : Matrix (Fin 2) (Fin 2) K' := conjByGL Mat (repMatrixK ρL h.1)
        obtain ⟨h10, h11, -⟩ := hMat (embK h.1) hgI.mem_decompGroup
        have h10' : X 1 0 = 0 := h10
        have h11' : X 1 1 = 1 := h11 hgI
        have htrX : Matrix.trace X = Matrix.trace (repMatrixK ρL h.1) := by
          simp [X, conjByGL, Matrix.trace_mul_cycle]
        have hdetX : X.det = (repMatrixK ρL h.1).det := by
          have h1 : (((Mat⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K')).det *
              (Mat : Matrix (Fin 2) (Fin 2) K').det = 1 := by
            rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
          simp only [X, conjByGL, Matrix.det_mul]; rw [mul_right_comm, h1, one_mul]
        have hrelK : (repMatrixK ρL h.1).det + 1 = Matrix.trace (repMatrixK ρL h.1) := by
          rw [← hdetX, ← htrX, Matrix.det_fin_two, Matrix.trace_fin_two, h10', h11']; ring
        have hrel : (ρL h.1 : Matrix (Fin 2) (Fin 2) O').det + 1 =
            Matrix.trace (ρL h.1 : Matrix (Fin 2) (Fin 2) O') :=
          IsFractionRing.injective O' K' (by
            simpa [repMatrixK, Matrix.trace_fin_two, Matrix.det_fin_two] using hrelK)
        have hprod0 : ((χ₁ h.1 : O') - 1) * ((χ₂ h.1 : O') - 1) = 0 := by
          rw [hdet_L h.1, htr_L h.1] at hrel; linear_combination hrel
        rcases mul_eq_zero.mp hprod0 with h1 | h2
        · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
        · exact Or.inr (Units.ext (sub_eq_zero.mp h2))
      rcases eq_top_or_eq_top_of_union _ _ hpt with h1 | h2
      · exact Or.inl fun h hh ↦ MonoidHom.mem_ker.mp
          (show (⟨h, hh⟩ : I) ∈ (χ₁.comp I.subtype).ker by rw [h1]; trivial)
      · exact Or.inr fun h hh ↦ MonoidHom.mem_ker.mp
          (show (⟨h, hh⟩ : I) ∈ (χ₂.comp I.subtype).ker by rw [h2]; trivial)
    refine ⟨hor, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hinf := infinite_range_cyclotomicChar_pow_inertia huℓ u.isPlaceOver_placeOver
      (m := (k - 1) * M) (Nat.mul_pos (by omega) hM_pos)
    have hconst1 : ∀ h : I, (New.cyclotomicChar New.Ω ℓ h.1 : ℤ_[ℓ]) ^ ((k - 1) * M) = 1 := fun h ↦ by
      apply Ribet.algebraMap_padicInt_injective_of_dvr (O := O')
      rw [map_one]
      have hdet1 : (ρL h.1 : Matrix (Fin 2) (Fin 2) O').det ^ M = 1 := by
        rw [hdet_L h.1, h1 h.1 h.2, h2 h.1 h.2, Units.val_one, one_mul, one_pow]
      have hcyc_eq : New.cyclotomicChar New.Ω ℓ (embK h.1) = New.cyclotomicChar New.Ω ℓ h.1 := rfl
      rw [← hcyc_eq, ← hdet_pow (embK h.1)]; exact hdet1
    exact hinf ((Set.finite_singleton (1 : ℤ_[ℓ])).subset fun _ ⟨h, hh⟩ ↦ by simp [← hh, hconst1 h])
  -- Assume `c ∈ K_grp` is a complex conjugation and derive a real-place contradiction on `L`
  intro c hc hcK
  obtain ⟨φC, hφC⟩ := hc
  let σ₁ : L →+* ℂ := φC.comp (algebraMap L New.Ω)
  let σ₂ : L →+* ℂ := φC.comp (g₀.toRingHom.comp (algebraMap L New.Ω))
  have hreal₁ : (InfinitePlace.mk σ₁).IsReal :=
    (InfinitePlace.isReal_mk_iff).mpr <| ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦ by
      change star (φC x.1) = φC x.1
      rw [← hφC x.1, show c • x.1 = x.1 from x.2 ⟨c, hcK⟩]
  have hreal₂ : (InfinitePlace.mk σ₂).IsReal :=
    (InfinitePlace.isReal_mk_iff).mpr <| ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x ↦ by
      change star (φC (g₀ x.1)) = φC (g₀ x.1)
      have hc' : g₀⁻¹ * c * g₀ ∈ K_grp := hK_norm.conj_mem' c hcK g₀
      have hfix : (g₀⁻¹ * c * g₀) • x.1 = x.1 := x.2 ⟨_, hc'⟩
      have hcg : c • g₀ x.1 = g₀ x.1 := by
        calc c • g₀ x.1 = g₀ ((g₀⁻¹ * c * g₀) • x.1) := by simp [AlgEquiv.smul_def]
          _ = g₀ x.1 := by rw [hfix]
      rw [← hφC (g₀ x.1), hcg]
  obtain ⟨ιp⟩ := nonempty_complex_ringEquiv_padicAlgCl ℓ
  let 𝔫L : Ideal (𝓞 L) := Ideal.map (algebraMap (𝓞 F) (𝓞 L)) 𝔫.1
  have h𝔫L_ne : 𝔫L ≠ ⊥ := by
    intro hbot
    have h0 : 𝔫.1 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro a ha
      have hm : algebraMap (𝓞 F) (𝓞 L) a ∈ 𝔫L := Ideal.mem_map_of_mem _ ha
      rw [hbot, Ideal.mem_bot] at hm
      exact FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L) (by simpa using hm)
    exact nonZeroDivisors.ne_zero 𝔫.2 (by simpa [Ideal.zero_eq_bot] using h0)
  let S_tame_L : Finset (New.FinPlace L) :=
    (Ideal.finite_factors h𝔫L_ne).toFinset.filter fun u ↦ (ℓ : 𝓞 L) ∉ u.asIdeal
  let wExp : New.FinPlace L → ℕ := fun u ↦
    if ∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver u), χ₁ h = 1 then 0 else k - 1
  obtain ⟨N, hN_pos, hprod⟩ := exists_dirichlet_unit_prod_eq_one_of_local_cyc ιp hχ₁_cont S_tame_L
    (fun u hu ↦ (Finset.mem_filter.mp hu).2)
    (fun u huℓ hut A hA h hh ↦ by
      have hvℓ : (ℓ : 𝓞 F) ∉ (u.below F).asIdeal := fun hm ↦ huℓ (by simpa using hm)
      have hv𝔫 : ¬ (u.below F).asIdeal ∣ 𝔫.1 := fun hd ↦ hut <| Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Ideal.dvd_iff_le.mpr
          (Ideal.map_le_iff_le_comap.mpr (Ideal.le_of_dvd hd))), huℓ⟩
      exact (hone_L h (hunram (u.below F) hv𝔫 hvℓ A hA.isPlaceOver_below (embK h) hh)).1)
    hM_pos wExp fun u huℓ h hh ↦ by
      dsimp only [wExp]
      split_ifs with h1
      · rw [h1 h hh, Units.val_one, one_pow, zero_mul, pow_zero, map_one]
      · have h2 := (h_dich_L u huℓ).1.resolve_left h1
        have hdet_eq : (χ₁ h : O') = (ρL h : Matrix (Fin 2) (Fin 2) O').det := by
          rw [hdet_L h, h2 h hh, Units.val_one, mul_one]
        rw [hdet_eq]; exact hdet_pow (embK h)
  have heq_real := dirichlet_eq_at_realPlaces
    (fun σ : L →+* ℂ ↦ (wExp (New.placeOfEmb (ιp.toRingHom.comp σ)) : ℤ)) hN_pos hprod hreal₁ hreal₂
  have hemb_eq : ∀ {σ : L →+* ℂ}, (InfinitePlace.mk σ).IsReal → (InfinitePlace.mk σ).embedding = σ := by
    intro σ hsr
    have hcσ : ComplexEmbedding.conjugate σ = σ :=
      ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp hsr)
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ)) with h | h
    · exact h
    · ext x
      have hx := congrArg (fun f : L →+* ℂ ↦ star (f x)) h
      have hcx := congrArg (fun f : L →+* ℂ ↦ f x) hcσ
      simpa [ComplexEmbedding.conjugate] using hx.trans hcx
  rw [hemb_eq hreal₁, hemb_eq hreal₂] at heq_real
  -- Show `wExp v₁ + wExp v₂ = k - 1`, contradicting `wExp v₁ = wExp v₂`
  let v₁ : New.FinPlace L := New.placeOfEmb (ιp.toRingHom.comp σ₁)
  let v₂ : New.FinPlace L := New.placeOfEmb (ιp.toRingHom.comp σ₂)
  have hv₁ℓ : (ℓ : 𝓞 L) ∈ v₁.asIdeal := New.natCast_mem_placeOfEmb (ιp.toRingHom.comp σ₁)
  have hg₀_mem_L : ∀ x : L, g₀ x.1 ∈ L := fun x ⟨g, hg⟩ ↦ by
    have hc' : g₀⁻¹ * g * g₀ ∈ K_grp := hK_norm.conj_mem' g hg g₀
    have hfix : (g₀⁻¹ * g * g₀) • x.1 = x.1 := x.2 ⟨_, hc'⟩
    calc g • g₀ x.1 = g₀ ((g₀⁻¹ * g * g₀) • x.1) := by simp [AlgEquiv.smul_def]
      _ = g₀ x.1 := by rw [hfix]
  have hplace_v₂ : New.IsPlaceOver (g₀⁻¹ • New.placeOver v₁) v₂ := by
    intro a
    have ha_int : IsIntegral ℤ (⟨g₀ (a : L).1, hg₀_mem_L a.1⟩ : L) := by
      have h1 : IsIntegral ℤ (a : L).1 := (a.2).map (IsScalarTower.toAlgHom ℤ L New.Ω)
      have h2 : IsIntegral ℤ (g₀ (a : L).1) := h1.map (g₀.toAlgHom.restrictScalars ℤ)
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L New.Ω)
        (algebraMap L New.Ω).injective).mp h2
    let a' : 𝓞 L := ⟨⟨g₀ (a : L).1, hg₀_mem_L a.1⟩, ha_int⟩
    have ha'_mem : a' ∈ v₁.asIdeal ↔ a ∈ v₂.asIdeal := by
      rw [New.mem_placeOfEmb, New.mem_placeOfEmb]; rfl
    rw [← ha'_mem, ← v₁.isPlaceOver_placeOver a']
    have hsm := New.smul_apply_smul_lt_one_iff (A := New.placeOver v₁) g₀⁻¹ (x := algebraMap L New.Ω a'.1)
    exact (by simpa [a', AlgEquiv.smul_def] using hsm :
      (g₀⁻¹ • New.placeOver v₁).valuation (a : L).1 < 1 ↔
      (New.placeOver v₁).valuation (g₀ (a : L).1) < 1)
  obtain ⟨t, ht⟩ := hplace_v₂.exists_smul (Γ := Gal(New.Ω/L)) v₂.isPlaceOver_placeOver
  have hiff_in : (∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₂), χ₁ h = 1) ↔
      (∀ h' ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₁), χ₂ h' = 1) := by
    choose conj_g₀_inv hconj_g₀_inv using fun h : Gal(New.Ω/L) ↦
      hofK (g₀ * embK h * g₀⁻¹) (hK_norm.conj_mem (embK h) (hemb_mem h) g₀)
    have hconj_cancel : ∀ h : Gal(New.Ω/L), conj_g₀ (conj_g₀_inv h) = h := fun h ↦
      hemb_inj (by rw [hconj_g₀, hconj_g₀_inv]; group)
    have hconj_cancel' : ∀ h : Gal(New.Ω/L), conj_g₀_inv (conj_g₀ h) = h := fun h ↦
      hemb_inj (by rw [hconj_g₀_inv, hconj_g₀]; group)
    have hmem_iff : ∀ h : Gal(New.Ω/L),
        h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₂) ↔
        conj_g₀_inv (t⁻¹ * h * t) ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₁) := fun h ↦ by
      rw [← ht]
      constructor
      · intro hh
        have h1 : New.IsFrob (g₀⁻¹ • New.placeOver v₁) 1 (embK (t⁻¹ * h * t)) := by
          have h2 : New.IsFrob (t⁻¹ • (t • (g₀⁻¹ • New.placeOver v₁))) 1 (t⁻¹ * h * (t⁻¹)⁻¹) :=
            New.IsFrob.conj hh t⁻¹
          have h2' : New.IsFrob (g₀⁻¹ • New.placeOver v₁) 1 (t⁻¹ * h * t) := by
            simpa [inv_inv, mul_assoc] using h2
          exact h2'
        have h3 : New.IsFrob (g₀ • (g₀⁻¹ • New.placeOver v₁)) 1 (g₀ * embK (t⁻¹ * h * t) * g₀⁻¹) :=
          New.IsFrob.conj h1 g₀
        have h4 : New.IsFrob (New.placeOver v₁) 1 (embK (conj_g₀_inv (t⁻¹ * h * t))) := by
          rw [hconj_g₀_inv]; simpa [smul_smul] using h3
        exact h4
      · intro hh
        have h1 : New.IsFrob (New.placeOver v₁) 1 (g₀ * embK (t⁻¹ * h * t) * g₀⁻¹) := by
          rw [← hconj_g₀_inv]; exact hh
        have h2 : New.IsFrob (g₀⁻¹ • New.placeOver v₁) 1 (embK (t⁻¹ * h * t)) := by
          have h3 := New.IsFrob.conj h1 g₀⁻¹
          simpa [inv_inv, mul_assoc] using h3
        have h2' : New.IsFrob (g₀⁻¹ • New.placeOver v₁) 1 (t⁻¹ * h * t) := h2
        have h4 : New.IsFrob (t • (g₀⁻¹ • New.placeOver v₁)) 1 (t * (t⁻¹ * h * t) * t⁻¹) :=
          New.IsFrob.conj (Γ := Gal(New.Ω/L)) h2' t
        exact (by simpa [mul_assoc] using h4 : New.IsFrob (t • (g₀⁻¹ • New.placeOver v₁)) 1 h)
    constructor
    · intro h2 h' hh'
      let h := t * conj_g₀ h' * t⁻¹
      have hh : h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₂) := by
        rw [hmem_iff]; simpa [h, mul_assoc, hconj_cancel'] using hh'
      have h1 := h2 h hh
      rw [hχ₂_eq h']
      have hab : χ₁ h = χ₁ (conj_g₀ h') := by
        simp only [h, map_mul, map_inv]; rw [mul_comm (χ₁ t), mul_assoc, mul_inv_cancel, mul_one]
      exact hab.symm.trans h1
    · intro h1 h hh
      have hh' := (hmem_iff h).mp hh
      have h2 := h1 _ hh'
      rw [hχ₂_eq, hconj_cancel] at h2
      have hab : χ₁ (t⁻¹ * h * t) = χ₁ h := by
        simp only [map_mul, map_inv]; rw [mul_comm (χ₁ t)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      exact hab.symm.trans h2
  have hw_eq_nat : wExp v₁ = wExp v₂ := Int.ofNat.inj heq_real
  by_cases h1 : ∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₁), χ₁ h = 1
  · have hnot2 : ¬ ∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₁), χ₂ h = 1 :=
      fun h2 ↦ (h_dich_L v₁ hv₁ℓ).2 ⟨h1, h2⟩
    have hnot_v₂ : ¬ ∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₂), χ₁ h = 1 :=
      fun hv2 ↦ hnot2 (hiff_in.mp hv2)
    have hv1_0 : wExp v₁ = 0 := by dsimp only [wExp]; split_ifs; rfl
    have hv2_k : wExp v₂ = k - 1 := by dsimp only [wExp]; split_ifs; rfl
    omega
  · have h2 : ∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₁), χ₂ h = 1 :=
      (h_dich_L v₁ hv₁ℓ).1.resolve_left h1
    have hv2 : ∀ h ∈ New.inertiaGroup Gal(New.Ω/L) (New.placeOver v₂), χ₁ h = 1 :=
      hiff_in.mpr h2
    have hv1_k : wExp v₁ = k - 1 := by dsimp only [wExp]; split_ifs; rfl
    have hv2_0 : wExp v₂ = 0 := by dsimp only [wExp]; split_ifs; rfl
    omega

end Lib.BrumerStark.Galois
