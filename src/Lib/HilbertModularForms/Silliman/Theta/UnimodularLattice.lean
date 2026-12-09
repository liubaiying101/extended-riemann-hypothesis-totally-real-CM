module

public import Lib.HilbertModularForms.Silliman.Theta.E8AdelicSplitting
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Global Unimodular `E_8` Lattice `L_t` via Squarefree Factorization

Ports Spike 3C's squarefree-gluing construction `L_unimodular t = a • MS (splitS t)` using the
residue reductions `U_res v` of `localU v`, plus the residue-kernel characterization of
`completedIdeal F v.asIdeal`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.Theta

section ResidueAndCompletion

variable {F : Type} [Field F] [NumberField F]

/-- Local residue-field reduction `𝒪_v →+* 𝓞_F / v`. -/
def resMap (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletionIntegers F →+* (𝓞 F ⧸ v.asIdeal) :=
  (v.residueFieldEquivAdicCompletionIntegers (K := F)).symm.toRingHom.comp
    (IsLocalRing.residue (v.adicCompletionIntegers F))

@[simp]
theorem resMap_algebraMap (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    resMap v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) r) = Ideal.Quotient.mk v.asIdeal r := by
  exact (v.residueFieldEquivAdicCompletionIntegers.symm_apply_eq).mpr
    (v.residueFieldEquivAdicCompletionIntegers_apply_mk (K := F) r).symm

/-- Evaluation of `Ô` at `v` followed by reduction mod `v`. -/
def evalRes (v : HeightOneSpectrum (𝓞 F)) :
    integralAdeles (𝓞 F) F →+* (𝓞 F ⧸ v.asIdeal) where
  toFun x := resMap v ⟨(x : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp x.2 v⟩
  map_one' := by
    have h1 : (⟨((1 : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v,
        mem_integralAdeles.mp (1 : integralAdeles (𝓞 F) F).2 v⟩ :
        v.adicCompletionIntegers F) = 1 :=
      Subtype.ext (FiniteAdeleRing.one_apply v)
    rw [h1, map_one]
  map_mul' x y := by
    have hm : (⟨((x * y : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v,
        mem_integralAdeles.mp (x * y).2 v⟩ : v.adicCompletionIntegers F) =
        ⟨(x : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp x.2 v⟩ *
        ⟨(y : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp y.2 v⟩ :=
      Subtype.ext (FiniteAdeleRing.mul_apply _ _ v)
    rw [hm, map_mul]
  map_zero' := by
    have h0 : (⟨((0 : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v,
        mem_integralAdeles.mp (0 : integralAdeles (𝓞 F) F).2 v⟩ :
        v.adicCompletionIntegers F) = 0 :=
      Subtype.ext (FiniteAdeleRing.zero_apply v)
    rw [h0, map_zero]
  map_add' x y := by
    have ha : (⟨((x + y : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v,
        mem_integralAdeles.mp (x + y).2 v⟩ : v.adicCompletionIntegers F) =
        ⟨(x : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp x.2 v⟩ +
        ⟨(y : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp y.2 v⟩ :=
      Subtype.ext (FiniteAdeleRing.add_apply _ _ v)
    rw [ha, map_add]

theorem evalRes_algebraMap (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    evalRes v (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r) = Ideal.Quotient.mk v.asIdeal r := by
  have h1 : ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r : integralAdeles (𝓞 F) F) :
      𝔸ᶠ[𝓞 F, F]) v =
      (algebraMap (𝓞 F) (v.adicCompletionIntegers F) r : v.adicCompletion F) := by
    rw [Subalgebra.coe_algebraMap]
    change ((algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] r) v) = _
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] r,
      FiniteAdeleRing.algebraMap_apply]
    change algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r) = _
    rw [v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (K := F) r]
    rfl
  have hsub : (⟨((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r : integralAdeles (𝓞 F) F) :
      𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r).2 v⟩ :
      v.adicCompletionIntegers F) =
      algebraMap (𝓞 F) (v.adicCompletionIntegers F) r :=
    Subtype.ext h1
  exact (congrArg (resMap v) hsub).trans (resMap_algebraMap v r)

theorem mem_completedIdeal_iff_evalRes_eq_zero (v : HeightOneSpectrum (𝓞 F))
    (x : integralAdeles (𝓞 F) F) :
    x ∈ completedIdeal F v.asIdeal ↔ evalRes v x = 0 := by
  have hle : completedIdeal F v.asIdeal ≤ RingHom.ker (evalRes v) := by
    rw [completedIdeal_def]
    refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, evalRes_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    exact hr
  refine ⟨fun hx ↦ hle hx, fun hx0 ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_sub_mem_completedIdeal (K := F) v.ne_bot x
  have hsub0 : evalRes v (x - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r) = 0 := hle hr
  rw [map_sub, hx0, zero_sub, neg_eq_zero, evalRes_algebraMap,
    Ideal.Quotient.eq_zero_iff_mem] at hsub0
  simpa using add_mem hr (algebraMap_mem_completedIdeal (K := F) hsub0)

/-- Residue-field reduction of `localU v`. -/
def U_res (v : HeightOneSpectrum (𝓞 F)) : GL (Fin 8) (𝓞 F ⧸ v.asIdeal) :=
  Matrix.GeneralLinearGroup.map (resMap v) (localU v)

end ResidueAndCompletion

section SquarefreeAndLattice

variable {F : Type} [Field F] [NumberField F]

/-- Every nonzero fractional ideal `t` factors as `a^2 * b` with `b = ∏_{v ∈ S} v` squarefree. -/
theorem exists_square_mul_squarefree (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ (a : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (S : Finset (HeightOneSpectrum (𝓞 F))),
      (a : FractionalIdeal (𝓞 F)⁰ F) ^ 2 * (∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)) =
        (t : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  let s : Finset (HeightOneSpectrum (𝓞 F)) :=
    (FractionalIdeal.finite_factors (t : FractionalIdeal (𝓞 F)⁰ F)).toFinset
  let e : HeightOneSpectrum (𝓞 F) → ℤ := fun v ↦
    FractionalIdeal.count F v (t : FractionalIdeal (𝓞 F)⁰ F)
  have hfact : ∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v) =
      (t : FractionalIdeal (𝓞 F)⁰ F) := by
    have hfin := FractionalIdeal.finprod_heightOneSpectrum_factorization' F (Units.ne_zero t)
    rw [finprod_eq_finsetProd_of_mulSupport_subset (s := s)] at hfin
    · exact hfin
    · intro v hv
      simp only [Function.mem_mulSupport] at hv
      have hne : e v ≠ 0 := fun h0 ↦ hv (by simp [e, h0])
      exact (FractionalIdeal.finite_factors (t : FractionalIdeal (𝓞 F)⁰ F)).mem_toFinset.mpr hne
  let a_val : FractionalIdeal (𝓞 F)⁰ F :=
    ∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v / 2)
  have ha_nz : a_val ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦
      zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  let S : Finset (HeightOneSpectrum (𝓞 F)) := s.filter (fun v ↦ e v % 2 = 1)
  refine ⟨Units.mk0 a_val ha_nz, S, ?_⟩
  change a_val ^ 2 * ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) =
    (t : FractionalIdeal (𝓞 F)⁰ F)
  have ha2 : a_val ^ 2 = ∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (2 * (e v / 2)) := by
    dsimp [a_val]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm]
  have hb_split : (∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)) =
      ∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v % 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun v ↦ e v % 2 = 1)
      (fun v ↦ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v % 2))]
    have hodd : ∏ v ∈ s.filter (fun v ↦ e v % 2 = 1),
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v % 2) =
        ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) :=
      Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    have heven : ∏ v ∈ s.filter (fun v ↦ ¬ e v % 2 = 1),
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v % 2) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by
        have hnot := (Finset.mem_filter.mp hv).2
        have hlt : e v % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
        have hge : 0 ≤ e v % 2 := Int.emod_nonneg _ (by norm_num)
        have h0 : e v % 2 = 0 := by omega
        simp [h0]
    rw [hodd, heven, mul_one]
  calc a_val ^ 2 * ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)
      = (∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (2 * (e v / 2))) *
          (∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v % 2)) := by
            rw [ha2, hb_split]
    _ = ∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (2 * (e v / 2) + e v % 2) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            rw [← zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)]
    _ = ∏ v ∈ s, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (e v) := by
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            rw [Int.mul_ediv_add_emod]
    _ = (t : FractionalIdeal (𝓞 F)⁰ F) := hfact

def embedIntVec (x : Fin 8 → 𝓞 F) : Fin 8 → F :=
  fun i ↦ algebraMap (𝓞 F) F (x i)

/-- Integral vectors in `𝓞_F^8` whose mod-`v` reduction for `v ∈ S` lies in the first
four columns of `U_res v`. -/
def MS (S : Finset (HeightOneSpectrum (𝓞 F))) : Submodule (𝓞 F) (Fin 8 → F) where
  carrier := { y : Fin 8 → F | ∃ x : Fin 8 → 𝓞 F, embedIntVec x = y ∧
    ∀ v ∈ S, ∃ u : Fin 4 → (𝓞 F ⧸ v.asIdeal),
      (fun i ↦ Ideal.Quotient.mk v.asIdeal (x i)) =
        (U_res v : Matrix (Fin 8) (Fin 8) (𝓞 F ⧸ v.asIdeal)).mulVec
          (fun i ↦ if h : i.val < 4 then u ⟨i.val, h⟩ else 0) }
  add_mem' := by
    rintro _ _ ⟨x₁, rfl, h₁⟩ ⟨x₂, rfl, h₂⟩
    refine ⟨x₁ + x₂, rfl, fun v hv ↦ ?_⟩
    obtain ⟨u₁, hu₁⟩ := h₁ v hv
    obtain ⟨u₂, hu₂⟩ := h₂ v hv
    refine ⟨u₁ + u₂, funext fun i ↦ ?_⟩
    simp only [Pi.add_apply, map_add, congrFun hu₁ i, congrFun hu₂ i]
    rw [← Pi.add_apply, ← Matrix.mulVec_add]
    congr 2; ext j; by_cases hj : j.val < 4 <;> simp [hj]
  zero_mem' := ⟨0, funext fun _ ↦ map_zero _, fun v _ ↦ ⟨0, funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct]⟩⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl, hx⟩
    refine ⟨c • x, funext fun i ↦ by simp [embedIntVec, Algebra.smul_def], fun v hv ↦ ?_⟩
    obtain ⟨u, hu⟩ := hx v hv
    refine ⟨(Ideal.Quotient.mk v.asIdeal c) • u, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, congrFun hu i]
    rw [← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul]
    congr 2; ext j; by_cases hj : j.val < 4 <;> simp [hj, smul_eq_mul]

/-- Scalar product `I • M` of a fractional ideal `I` and an `𝓞_F`-submodule `M ⊂ F^8`. -/
def idealSmulSubmodule (I : FractionalIdeal (𝓞 F)⁰ F) (M : Submodule (𝓞 F) (Fin 8 → F)) :
    Submodule (𝓞 F) (Fin 8 → F) :=
  Submodule.span (𝓞 F) { z : Fin 8 → F | ∃ c ∈ I, ∃ m ∈ M, c • m = z }

omit [NumberField F] in
theorem mem_idealSmulSubmodule_of_mem {I : FractionalIdeal (𝓞 F)⁰ F}
    {M : Submodule (𝓞 F) (Fin 8 → F)} {c : F} (hc : c ∈ I) {m : Fin 8 → F} (hm : m ∈ M) :
    c • m ∈ idealSmulSubmodule I M :=
  Submodule.subset_span ⟨c, hc, m, hm, rfl⟩

/-- Chosen square-times-squarefree factorization `splitA t ^ 2 * splitB t = t`. -/
def splitA (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  (exists_square_mul_squarefree t).choose

def splitS (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (exists_square_mul_squarefree t).choose_spec.choose

def splitBIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) : (Ideal (𝓞 F))⁰ :=
  ⟨∏ v ∈ S, v.asIdeal, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
    rw [Finset.prod_eq_zero_iff] at h
    obtain ⟨v, _, hv⟩ := h
    exact v.ne_bot hv⟩

omit [NumberField F] in
private theorem coeIdeal_finset_prod (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ((∏ v ∈ S, v.asIdeal : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) =
      ∏ v ∈ S, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv, FractionalIdeal.coeIdeal_mul, ih]

def splitB (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  FractionalIdeal.mk0 F (splitBIdeal (splitS t))

theorem split_eq (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    splitA t ^ 2 * splitB t = t := by
  apply Units.ext
  have hspec := (exists_square_mul_squarefree t).choose_spec.choose_spec
  simpa [splitA, splitB, splitBIdeal, splitS, coeIdeal_finset_prod] using hspec

/-- Global unimodular `E_8`-lattice `L_t` over `t`. -/
def L_unimodular (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule (𝓞 F) (Fin 8 → F) :=
  idealSmulSubmodule (splitA t : FractionalIdeal (𝓞 F)⁰ F) (MS (splitS t))

end SquarefreeAndLattice

end Lib.HilbertModularForms.Silliman.Theta
