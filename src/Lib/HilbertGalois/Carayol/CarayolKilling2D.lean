module

public import Lib.HilbertGalois.Carayol.ExistsCarayolHodgeTate
import Lib.GaloisRep.KillingPolynomials
import Lib.GaloisRep.Main.CuspidalTypes
import Lib.HilbertGalois.Carayol.MatsushimaPoincare
import Lib.PadicHodge.Characters
import Lib.PadicHodge.Limit.TraceLimit
import Mathlib.RingTheory.PicardGroup

/-!
# Two-dimensional Killing-polynomial rank extraction

Applies `Lib.GaloisRep.KillingPolynomials` and `SemisimpleRepresentations` to reduce an
arbitrary-rank continuous `ℓ`-adic representation `ρ` (from PEL cohomology) to a 2-dimensional
continuous, trace-nondegenerate Galois representation `r : New.GalRep ℓ E (Fin 2)`:
1. `carayol_hasNoSmallRelations_pair`: `{0, k - 1}` (`k ≥ 2`) satisfies `New.HasNoSmallRelations`.
2. `trace_eq_of_det_eq_of_aeval_quad_eq_zero`: 2×2 Cayley–Hamilton trace pinning from `det` and
   annihilation by `X² - t X + c`.
3. `carayol_exists_galRep2_of_eigenRep_and_jumps`: extracts a 2-dimensional continuous,
   trace-nondegenerate `r : New.GalRep ℓ E (Fin 2)` with `charpoly (r frob) = P w` along
   `mostFrobenii E`, transferring `IsGoodAt`, `PolyKillsAt`, and exact `HasJumpsAt {0, k - 1}`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial Filter Submodule Metric
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

section FreeWeightsAndCayleyHamilton

/-- Every pair `{0, k - 1}` with `k ≥ 2` has `New.HasNoSmallRelations`. -/
theorem carayol_hasNoSmallRelations_pair {k : ℕ} (hk : 2 ≤ k) :
    New.HasNoSmallRelations ![(0 : ℤ), (k : ℤ) - 1] := by
  intro d _ α hα β hβ hw
  have hk1 : (k : ℤ) - 1 ≠ 0 := by omega
  have hαd : α 0 + α 1 = d := by
    have h : α.sum (fun _ n ↦ n) = d := hα
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    exact h
  have hβd : β 0 + β 1 = d := by
    have h : β.sum (fun _ n ↦ n) = d := hβ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    exact h
  have hw' : (α 1 : ℤ) * ((k : ℤ) - 1) = (β 1 : ℤ) * ((k : ℤ) - 1) := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype,
      Fin.sum_univ_two] using hw
  have h1 : α 1 = β 1 := Int.ofNat.inj (mul_right_cancel₀ hk1 hw')
  have h0 : α 0 = β 0 := by omega
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Over a field `K`, if `M : GL (Fin 2) K` satisfies `(X² - C t * X + C c)(M) = 0` and
`M.det = c`, then `M.trace = t`. -/
theorem trace_eq_of_det_eq_of_aeval_quad_eq_zero {K : Type*} [Field K]
    (M : GL (Fin 2) K) (t c : K)
    (hkill : Polynomial.aeval M.val (X ^ 2 - C t * X + C c) = 0)
    (hdet : M.val.det = c) :
    M.val.trace = t :=
  (trace_and_charpoly_of_det_and_aeval_quadratic M t c hdet hkill).1

end FreeWeightsAndCayleyHamilton

section RankTwoExtraction

/-- Multiplicity-free semisimple retract of a single continuous `PadicRep`: extracts a continuous,
trace-nondegenerate representation `r` whose image spans all diagonal matrices and which inherits
polynomial annihilation on `Gal(Ω/E)` as well as `IsGoodAt`, `PolyKillsAt`, and `OccursIn` jumps
at every good place `A`. -/
private lemma exists_multFree_retract_of_padicRep {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E]
    (ρ : New.Period.PadicRep Gal(New.Ω / E) ℓ) (hρ : Continuous ρ.rep) :
    ∃ (b : ℕ) (r : New.GalRep ℓ E (Fin b)),
      Continuous r ∧
      New.IsTraceNondeg r ∧
      (∀ v : Fin b → PadicAlgCl ℓ,
        Matrix.diagonal v ∈ Submodule.span (PadicAlgCl ℓ)
          (Set.range fun g : Gal(New.Ω / E) ↦ (r g).val)) ∧
      (∀ (s : Gal(New.Ω / E)) (Q : Polynomial (PadicAlgCl ℓ)),
        Polynomial.aeval (ρ.rep s).val Q = 0 → Polynomial.aeval (r s).val Q = 0) ∧
      (∀ A : New.ClosurePlace, New.GaloisRep.IsGoodAt ρ.rep A →
        New.GaloisRep.IsGoodAt r A ∧
        (∀ (s : Gal(New.Ω / E)) (Q : Polynomial (PadicAlgCl ℓ)),
          New.GaloisRep.PolyKillsAt ρ.rep A s Q → New.GaloisRep.PolyKillsAt r A s Q) ∧
        (∀ (J : (E →+* ℂ) → Multiset ℤ),
          New.GaloisRep.JumpsRelAt ρ.rep A New.GaloisRep.OccursIn J →
          New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn J)) := by
  classical
  obtain ⟨σ, σ_cont, σ_ss, σ_trace⟩ :=
    New.GaloisRep.exists_continuous_isTraceNondeg_trace_eq_sum
      (ι := Unit) (fun _ ↦ ρ) (fun _ ↦ hρ)
  replace σ_trace (g : Gal(New.Ω / E)) : (σ g).val.trace = (ρ.rep g).val.trace := by
    simpa using σ_trace g
  obtain ⟨b, d, d_ne_zero, s, f, f_ne, s_span, hf⟩ :=
    New.exists_wedderburn _ (MonoidHom.id Gal(New.Ω / E)) σ_ss.hasSemiprimeSpan ⟨by simp⟩
  let f' : New.PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ]
      Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) (PadicAlgCl ℓ) :=
    (Matrix.reindexAlgEquiv _ (PadicAlgCl ℓ) (finSigmaFinEquiv (n := d))).toAlgHom.comp
      New.blockDiagonalAlgHom
  have f'_trace (i : Fin b) : Matrix.trace (f' (New.piMatrixUnit i)) = 1 := by
    simp +contextual [f', -Matrix.coe_reindexAlgEquiv, Fintype.sum_eq_single i,
      Matrix.trace_blockDiagonal']
  obtain ⟨incl, proj, h_proj_incl, h_incl⟩ :=
    New.exists_retract_of_trace_map_piMatrixUnit_eq_one f f' f_ne f'_trace
  let r : New.GalRep ℓ E (Fin (∑ i, d i)) := MonoidHom.toHomUnits (.comp f' s)
  have intertwine (g : Gal(New.Ω / E)) : (σ g).val * incl = incl * (r g).val :=
    (congrArg (· * incl) (hf g).symm).trans (h_incl (s g))
  have hr_cont : Continuous r := by
    refine .of_coeHom_comp ?_
    refine .congr (f := fun g ↦ proj * ((σ g).val * incl)) (by fun_prop) fun g ↦ ?_
    simp [intertwine, ← proj.mul_assoc, h_proj_incl]
  have hr_ss : New.IsTraceNondeg r := New.IsTraceNondeg.of_span_piMatrix f' s_span (by simp [r])
  have hr_diag : ∀ v : Fin (∑ i, d i) → PadicAlgCl ℓ,
      Matrix.diagonal v ∈ Submodule.span (PadicAlgCl ℓ)
        (Set.range fun g : Gal(New.Ω / E) ↦ (r g).val) :=
    New.diagonal_mem_span_range_blockDiagonal s s_span
  have hr_aeval (u : Gal(New.Ω / E)) (Q : Polynomial (PadicAlgCl ℓ))
      (hQ : Polynomial.aeval (ρ.rep u).val Q = 0) : Polynomial.aeval (r u).val Q = 0 := by
    have h_mem : Polynomial.aeval (σ u).val Q ∈
        Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(New.Ω / E) ↦ (σ g).val) := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨u ^ i, ?_⟩
      simp [map_pow]
    have hσQ : Polynomial.aeval (σ u).val Q = 0 := by
      refine σ_ss _ h_mem fun g ↦ ?_
      have h_tr_eq : (Polynomial.aeval (σ u).val Q * (σ g).val).trace =
          (Polynomial.aeval (ρ.rep u).val Q * (ρ.rep g).val).trace := by
        simp only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Algebra.smul_def,
          Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsm {ι : Type} [Fintype ι] [DecidableEq ι] (c : PadicAlgCl ℓ)
            (M : Matrix ι ι (PadicAlgCl ℓ)) :
            (algebraMap (PadicAlgCl ℓ) (Matrix ι ι (PadicAlgCl ℓ)) c * M).trace = c * M.trace := by
          simp [Matrix.algebraMap_eq_diagonal, Matrix.trace, Finset.mul_sum]
        have hpow_σ : ((σ u).val ^ i * (σ g).val).trace = (σ (u ^ i * g)).val.trace := by
          simp [map_pow, map_mul]
        have hpow_ρ : ((ρ.rep u).val ^ i * (ρ.rep g).val).trace =
            (ρ.rep (u ^ i * g)).val.trace := by
          simp [map_pow, map_mul]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hsm, hsm, hpow_σ, hpow_ρ, σ_trace]
      rw [h_tr_eq, hQ, Matrix.zero_mul, Matrix.trace_zero]
    calc Polynomial.aeval (r u).val Q
        = proj * (incl * Polynomial.aeval (r u).val Q) := by
          rw [← Matrix.mul_assoc, h_proj_incl, Matrix.one_mul]
      _ = proj * (Polynomial.aeval (σ u).val Q * incl) := by
          rw [New.aeval_semiconj (intertwine u).symm Q]
      _ = 0 := by rw [hσQ, Matrix.zero_mul, Matrix.mul_zero]
  refine ⟨∑ i, d i, r, hr_cont, hr_ss, hr_diag, hr_aeval, fun A hA_good ↦ ?_⟩
  have σ_limit : New.GaloisRep.IsTraceLimit σ A (pure ()) (1 : Unit → Unit → PadicAlgCl ℓ)
      (fun _ _ ↦ ρ) :=
    { continuous_limit := σ_cont
      isTraceNondeg := σ_ss
      continuous_approx := fun _ _ ↦ hρ
      isGoodAt_approx := fun _ _ ↦ hA_good
      finite_or_hasJumpsAt := .inl inferInstance
      tendstoUniformly_trace := by simp [σ_trace, tendstoUniformly_iff] }
  obtain ⟨(r_finite : New.GaloisRep.IsFiniteTypeAt σ A → New.GaloisRep.IsFiniteTypeAt r A), -,
      r_poly_ret⟩ :=
    New.GaloisRep.local_clauses_of_retract (A := A) (c := 1) (i := 1) (φ := .id _)
      (hi := by simp) (hφ := by simp) (hφ_open := .id) (hS := Filter.univ_mem)
      (h_comm := fun g _ ↦ intertwine g) (hP := h_proj_incl)
  replace r_poly_ret (s : Gal(New.Ω / E)) (Q : Polynomial (PadicAlgCl ℓ)) :
      New.GaloisRep.PolyKillsAt σ A s Q → New.GaloisRep.PolyKillsAt r A s Q :=
    r_poly_ret s ⟨⟩
  have hr_good : New.GaloisRep.IsGoodAt r A := by
    obtain ⟨σ_finite, σ_inertia⟩ := (New.GaloisRep.isGoodAt_iff ..).mp σ_limit.isGoodAt
    exact (New.GaloisRep.isGoodAt_iff ..).mpr
      ⟨r_finite σ_finite, fun s hs ↦ r_poly_ret s _ (σ_inertia s hs)⟩
  have hr_poly (u : Gal(New.Ω / E)) (Q : Polynomial (PadicAlgCl ℓ))
      (hQ : New.GaloisRep.PolyKillsAt ρ.rep A u Q) : New.GaloisRep.PolyKillsAt r A u Q := by
    refine r_poly_ret u Q (σ_limit.polyKillsAt (n := Q.natDegree + 1)
      (Nat.lt_succ_self _) (fun _ _ ↦ Nat.lt_succ_self _) (fun _ _ ↦ hQ) fun l ↦ ?_)
    simp [σ_trace, tendstoUniformly_iff]
  have hr_jump (J : (E →+* ℂ) → Multiset ℤ)
      (hJ : New.GaloisRep.JumpsRelAt ρ.rep A New.GaloisRep.OccursIn J) :
      New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn J := by
    have σ_jump : New.GaloisRep.JumpsRelAt σ A New.GaloisRep.OccursIn J := by
      refine σ_limit.jumpsRelAt (fun _ _ ↦ hJ) fun τ u x n h_occ h_tend hu_count ↦ ?_
      have hx_eq : x () () = n := by
        have h_const : (fun η : Unit ↦ ∑ i : Unit, (1 : Unit → Unit → PadicAlgCl ℓ) η i *
            (x η i : PadicAlgCl ℓ)) = fun _ ↦ (x () () : PadicAlgCl ℓ) :=
          funext fun η ↦ by cases η; simp
        rw [h_const, tendsto_const_nhds_iff] at h_tend
        exact Nat.cast_injective h_tend
      exact hx_eq ▸ h_occ () () hu_count
    intro L γ g hg u hu
    exact mt (New.GaloisRep.jump_eq_zero_of_jump_eq_zero_of_trace_eq_one f f' hf f'_trace)
      (σ_jump hg u hu)
  exact ⟨hr_good, hr_poly, hr_jump⟩

/-- **2D `KillingPolynomials` bridge (`W3c4f`)**: given an arbitrary-rank continuous
`ρ : New.Period.PadicRep Gal(New.Ω / E) ℓ` that is killed on `mostFrobenii E` by monic degree-2
polynomials `P w` and is good at `A₀ = (intQpBar ℓ).comap ε` with `{0, k - 1}` (`k ≥ 2`) among
its Hodge–Tate jumps, produces a **2-dimensional** continuous, trace-nondegenerate representation
`r : New.GalRep ℓ E (Fin 2)` such that:
1. `(r y.frob).val.charpoly = P y.place` along `mostFrobenii E`,
2. at every place `A` where `ρ` is `IsGoodAt`, `r` inherits `IsGoodAt` and all `PolyKillsAt`, and
3. at every place `A` where `ρ` is `IsGoodAt` and has `OccursIn {0, k - 1}`, `r` has **exact**
   Hodge–Tate jumps `HasJumpsAt r A (fun _ ↦ {0, k - 1})`. -/
theorem carayol_exists_galRep2_of_eigenRep_and_jumps {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E]
    (ρ : New.Period.PadicRep Gal(New.Ω / E) ℓ) (hρ : Continuous ρ.rep)
    {k : ℕ} (hk : 2 ≤ k) {P : New.FinPlace E → Polynomial (PadicAlgCl ℓ)}
    (h_frob : ∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E,
      (P y.place).IsMonicOfDegree 2 ∧ Polynomial.aeval (ρ.rep y.frob).val (P y.place) = 0)
    {ε : New.Ω →+* PadicAlgCl ℓ}
    (h_good₀ : New.GaloisRep.IsGoodAt ρ.rep ((New.intQpBar ℓ).comap ε))
    (h_jump₀ : New.GaloisRep.JumpsRelAt ρ.rep ((New.intQpBar ℓ).comap ε)
      New.GaloisRep.OccursIn
      (fun σ ↦ if σ = New.ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E New.Ω))
        then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0)) :
    ∃ r : New.GalRep ℓ E (Fin 2),
      Continuous r ∧
      New.IsTraceNondeg r ∧
      (∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E, (r y.frob).val.charpoly = P y.place) ∧
      (∀ A : New.ClosurePlace, New.GaloisRep.IsGoodAt ρ.rep A →
        New.GaloisRep.IsGoodAt r A ∧
        (∀ (s : Gal(New.Ω / E)) (Q : Polynomial (PadicAlgCl ℓ)),
          New.GaloisRep.PolyKillsAt ρ.rep A s Q → New.GaloisRep.PolyKillsAt r A s Q) ∧
        (∀ σ₀ : E →+* ℂ,
          New.GaloisRep.JumpsRelAt ρ.rep A New.GaloisRep.OccursIn
            (fun σ ↦ if σ = σ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) →
          HasJumpsAtEmb r A σ₀ ({0, (k : ℤ) - 1} : Multiset ℤ))) := by
  obtain ⟨b, r, hr_cont, hr_ss, hr_diag, hr_aeval, hr_local⟩ :=
    exists_multFree_retract_of_padicRep ρ hρ
  let A₀ : ValuationSubring New.Ω := (New.intQpBar ℓ).comap ε
  obtain ⟨hr_good₀, -, hr_jump₀_map⟩ := hr_local A₀ h_good₀
  have hr_jump₀ := hr_jump₀_map _ h_jump₀
  have h_kill_r : ∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E,
      (P y.place).aeval (r y.frob).val = 0 ∧ (P y.place).IsMonicOfDegree 2 := by
    filter_upwards [h_frob] with y ⟨hmon, hae⟩
    exact ⟨hr_aeval y.frob (P y.place) hae, hmon⟩
  obtain ⟨j, h_induces, hj_open, hj_range⟩ := New.exists_inducesPlace E Gal(New.Ω / E) (ι := ε) rfl
  let chart : New.GaloisRep.PadicPlaceEmbedding E A₀ ℓ :=
    .mk (toOverGp := ⟨_, ⟨hj_open.isOpen_range⟩⟩) _ ⟨h_induces, hj_open, hj_range⟩
  obtain ⟨-, h_crys⟩ := hr_good₀
  have : Algebra.IsAlgebraic ℤ_[ℓ] (PadicAlgCl ℓ) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (PadicAlgCl.isAlgebraic _)
  obtain ⟨T, κ_ht, hT, hκ_ht, -⟩ :=
    h_crys.isPotentiallyCrystalline.exists_isHodgeTateFrame (Pi.basisFun ..)
      (IsScalarTower.toAlgHom ..)
  let e : Fin 2 → ℤ := ![(0 : ℤ), (k : ℤ) - 1]
  have he_free : New.HasNoSmallRelations e := carayol_hasNoSmallRelations_pair hk
  have h_weights (i : Fin 2) : e i ∈ Set.range κ_ht := by
    have h_mem : e i ∈ ({0, (k : ℤ) - 1} : Multiset ℤ) := by
      fin_cases i <;> simp [e]
    have h_jump_ne :
        New.Period.jump (New.GaloisRep.decompRep r A₀)
          (IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]) (e i) ≠ 0 := by
      refine hr_jump₀ (L := chart) (γ := IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ])
        (g := 1) (fun _ ↦ rfl) (e i) ?_
      have h_emb : RingHom.comp New.ιℓ.symm
          (RingHom.comp ↑(1 : New.Gp ℓ)⁻¹ (chart.e.comp (algebraMap E New.Ω)) :
            E →+* PadicAlgCl ℓ) =
          New.ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E New.Ω)) := by
        ext x; rfl
      rw [h_emb]
      simp only [↓reduceIte]
      exact Multiset.count_ne_zero.mpr h_mem
    rw [hκ_ht (e i), Multiset.count_ne_zero] at h_jump_ne
    simpa using h_jump_ne
  let Q : GL (Fin b) ℂ_[ℓ] := T⁻¹
  have h_entries :
      ∀ᶠ g : New.decompGroup Gal(New.Ω / E) A₀ in
          New.Period.nearOne (New.decompGroup Gal(New.Ω / E) A₀),
        (Q.val * (r g).val.map (algebraMap ..)).uncurry = fun i : Fin b × Fin b ↦
          (New.cyclotomicGp (j g) ^ (-κ_ht i.1)).val • j g • Q.val.uncurry i := by
    refine hT.mono fun g hg ↦ funext fun i ↦ ?_
    refine Eq.trans ?_ (New.Period.inv_mul_apply_of_isHodgeTateFrame hg i.1 i.2)
    simp [Q, Matrix.mul_apply, Function.uncurry]
  have h_torus : ∀ G : MvPolynomial (Fin b × Fin b) ℂ_[ℓ],
      (∀ᶠ g : Gal(New.Ω / E) in nhds 1,
        G.aeval (Q.val * (r g).val.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])).uncurry = 0) →
      G.aeval (Matrix.diagonal (LaurentPolynomial.T ∘ κ_ht) *
        Q.val.map LaurentPolynomial.C).uncurry = 0 := by
    intro G hG
    have h_near : ∀ᶠ g : New.decompGroup Gal(New.Ω / E) A₀ in
        New.Period.nearOne (New.decompGroup Gal(New.Ω / E) A₀),
        G.aeval (Q.val * (r g).val.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])).uncurry = 0 := by
      rw [New.Period.nearOne_eq_nhds_one hj_open]
      exact continuousAt_subtypeVal (x := (1 : New.decompGroup Gal(New.Ω / E) A₀)) hG
    have h_twisted : ∀ᶠ g : New.decompGroup Gal(New.Ω / E) A₀ in
        New.Period.nearOne (New.decompGroup Gal(New.Ω / E) A₀),
        G.aeval (fun i : Fin b × Fin b ↦
          (New.cyclotomicGp (j g) ^ (-κ_ht i.1)).val • j g • Q.val.uncurry i) = 0 := by
      filter_upwards [h_entries, h_near] with g h_eq h_zero
      rwa [← h_eq]
    convert New.Period.aeval_cocharacter_eq_zero (fun i : Fin b × Fin b ↦ κ_ht i.1)
      Q.val.uncurry G (New.Period.nhds_one_le_map_nearOne _ h_twisted)
    simp [Function.uncurry]
  obtain ⟨h_card, h_charpoly⟩ :=
    New.card_eq_and_charpoly_eq r hr_cont hr_diag h_kill_r Q κ_ht he_free h_weights h_torus
  obtain rfl : b = 2 := by simpa using h_card
  refine ⟨r, hr_cont, hr_ss, h_charpoly, fun A hA ↦ ?_⟩
  obtain ⟨hA_good, hA_poly, hA_jump⟩ := hr_local A hA
  refine ⟨hA_good, hA_poly, fun σ₀ hocc ↦ ?_⟩
  exact carayol_hasJumpsAtEmb_of_occursIn_fin2 hA_good hk σ₀ (hA_jump _ hocc)

/-- Bundled `Good`-set specialization of `carayol_exists_galRep2_of_eigenRep_and_jumps`:
given `ρ` unramified and killed by monic degree-2 `P` along `mostFrobenii E`, good with
`OccursIn {0, k - 1}` at `(intQpBar ℓ).comap ε`, and `IsGoodAt` + `PolyKillsAt` on `Good`,
produces `r : New.GalRep ℓ E (Fin 2)` with `charpoly (r frob) = P w` along `mostFrobenii E`,
`IsGoodAt` + `PolyKillsAt` on `Good`, and exact single-embedding `HasJumpsAtEmb {0, k - 1}` at
`(intQpBar ℓ).comap ε` and on `Good` wherever `ρ` has `OccursIn {0, k - 1}` at `σ₀`. -/
theorem carayol_exists_galRep2_of_goodSet {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E]
    (ρ : New.Period.PadicRep Gal(New.Ω / E) ℓ) (hρ : Continuous ρ.rep)
    {k : ℕ} (hk : 2 ≤ k) {P : New.FinPlace E → Polynomial (PadicAlgCl ℓ)}
    (h_frob : ∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E,
      ↑ℓ ∉ y.place.asIdeal ∧ (P y.place).IsMonicOfDegree 2 ∧
        New.GaloisRep.IsGoodAt ρ.rep y.valuationSubring ∧
        New.GaloisRep.PolyKillsAt ρ.rep y.valuationSubring y.frob (P y.place))
    {ε : New.Ω →+* PadicAlgCl ℓ}
    (h_good₀ : New.GaloisRep.IsGoodAt ρ.rep ((New.intQpBar ℓ).comap ε))
    (h_jump₀ : New.GaloisRep.JumpsRelAt ρ.rep ((New.intQpBar ℓ).comap ε)
      New.GaloisRep.OccursIn
      (fun σ ↦ if σ = New.ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E New.Ω))
        then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0))
    (Good : Set (New.FinPlace E))
    (h_good : ∀ w ∈ Good, ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
      New.GaloisRep.IsGoodAt ρ.rep A ∧
      ∀ s : Gal(New.Ω / E), New.IsFrob A w.q s⁻¹ → New.GaloisRep.PolyKillsAt ρ.rep A s (P w)) :
    ∃ r : New.GalRep ℓ E (Fin 2),
      Continuous r ∧
      New.IsTraceNondeg r ∧
      (∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E, (r y.frob).val.charpoly = P y.place) ∧
      (∀ w ∈ Good, ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
        New.GaloisRep.IsGoodAt r A ∧
        (∀ s : Gal(New.Ω / E), New.IsFrob A w.q s⁻¹ → New.GaloisRep.PolyKillsAt r A s (P w))) ∧
      HasJumpsAtEmb r ((New.intQpBar ℓ).comap ε)
        (New.ιℓ.symm.toRingHom.comp (ε.comp (algebraMap E New.Ω)))
        ({0, (k : ℤ) - 1} : Multiset ℤ) ∧
      (∀ w ∈ Good, ∀ A : New.ClosurePlace, New.IsPlaceOver A w →
        ∀ σ₀ : E →+* ℂ,
          New.GaloisRep.JumpsRelAt ρ.rep A New.GaloisRep.OccursIn
            (fun σ ↦ if σ = σ₀ then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) →
          HasJumpsAtEmb r A σ₀ ({0, (k : ℤ) - 1} : Multiset ℤ)) := by
  have h_frob' : ∀ᶠ y : New.FrobeniusDatum E in New.mostFrobenii E,
      (P y.place).IsMonicOfDegree 2 ∧ Polynomial.aeval (ρ.rep y.frob).val (P y.place) = 0 := by
    filter_upwards [h_frob] with y ⟨hyℓ, hmon, _, hkill⟩
    exact ⟨hmon, hkill.1 (y.isPlaceOver.valuation_natCast_eq_one_iff.mpr hyℓ)⟩
  obtain ⟨r, hr_cont, hr_ss, hr_char, hr_loc⟩ :=
    carayol_exists_galRep2_of_eigenRep_and_jumps ρ hρ hk h_frob' h_good₀ h_jump₀
  refine ⟨r, hr_cont, hr_ss, hr_char, (fun w hw A hA ↦ ?_), (hr_loc _ h_good₀).2.2 _ h_jump₀,
      fun w hw A hA σ₀ hocc ↦ ?_⟩
  · obtain ⟨hAg, hAk⟩ := h_good w hw A hA
    exact ⟨(hr_loc A hAg).1, fun s hs ↦ (hr_loc A hAg).2.1 s (P w) (hAk s hs)⟩
  · exact (hr_loc A (h_good w hw A hA).1).2.2 σ₀ hocc

end RankTwoExtraction

end Lib.HilbertGalois.Carayol
