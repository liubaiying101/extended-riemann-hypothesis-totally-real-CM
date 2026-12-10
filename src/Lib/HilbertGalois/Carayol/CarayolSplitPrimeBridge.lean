module

public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeBridgeDefs
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeGlue
public import Lib.HilbertGalois.Carayol.HilbertGalRepBridge
public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.DecompositionCompletion
import Lib.ClassField.Places.LocalFields
import Lib.GaloisRep.Main.OddRank
import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
import Lib.HilbertGalois.Carayol.CarayolMatsushimaTransfer
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Lib.HilbertGalois.Carayol.FieldOddDescent
import Lib.HilbertGalois.Carayol.IntegralOddDescent
import Lib.HilbertGalois.Carayol.OddnessArtinSign
import Lib.HilbertGalois.Carayol.UniquePlaceBaseChangeGlue
import Lib.HilbertGalois.Rational.GlueHelpers
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! # Split-Prime Final Bridge: `QuaternionJLProp → CarayolSplitPrimeShimuraProp → HilbertGalRepExistenceProp` -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
  Lib.HilbertModularForms Lib.HilbertGalois.Rational
open scoped NumberField nonZeroDivisors Matrix Pointwise
namespace Lib.HilbertGalois.Carayol

private lemma not_mem_sq_of_not_dvd_different' {F : Type} [Field F] [NumberField F] {v : New.FinPlace F} {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 F)) : (p : 𝓞 F) ∉ v.asIdeal ^ 2 := fun hsq ↦ hndvd <| by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  simpa using pow_sub_one_dvd_differentIdeal ℤ v.asIdeal 2 (by simp [hp.ne_zero]) (by simp [Ideal.map_span, hsq] : v.asIdeal ^ 2 ∣ (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)))

private lemma exists_padicIso_for_eigenform' {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {𝔫 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (a : HeightOneSpectrum (𝓞 F) → O') :
    ∃ ιp : New.PadicIso ℓ, (∀ v : New.FinPlace F, ιp.ιℓ (ι (a v)) = j (a v)) ∧ (∀ v : New.FinPlace F, ιp.ιℓ (ι (charOnIdeal ψ v.asIdeal)) = j (charOnIdeal ψ v.asIdeal)) := by
  let fg (v : New.FinPlace F) : Finset (𝓞 F) := (IsNoetherian.noetherian v.asIdeal).choose
  have hfg (v : New.FinPlace F) : Submodule.span (𝓞 F) (fg v : Set (𝓞 F)) = v.asIdeal := (IsNoetherian.noetherian v.asIdeal).choose_spec
  have : Countable (New.FinPlace F) := Function.Injective.countable (f := fg) fun v₁ v₂ h ↦ IsDedekindDomain.HeightOneSpectrum.ext (by rw [← hfg v₁, ← hfg v₂, h])
  obtain ⟨ιp, hιp⟩ := exists_padicIso_for_fixed_algHom j hι ((Set.countable_range a).union (Set.countable_range (fun v : New.FinPlace F ↦ charOnIdeal ψ v.asIdeal)))
  exact ⟨ιp, fun v ↦ hιp _ (Or.inl ⟨v, rfl⟩), fun v ↦ hιp _ (Or.inr ⟨v, rfl⟩)⟩

private lemma isGalois_of_finrank_eq_two' {F F₀ : Type} [Field F] [CharZero F] [Field F₀] [Algebra F F₀] (h2 : Module.finrank F F₀ = 2) : IsGalois F F₀ := by
  have : FiniteDimensional F F₀ := .of_finrank_pos (by omega)
  refine { to_isSeparable := inferInstance, to_normal := ⟨fun x ↦ ?_⟩ }
  have hx := Algebra.IsIntegral.isIntegral (R := F) x
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show ((minpoly F x).map (algebraMap F F₀)).IsRoot x by rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval])
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ Polynomial.map_ne_zero (minpoly.ne_zero hx))
  have hQ_monic : Q.Monic := (Polynomial.monic_X_sub_C x).of_mul_monic_left (hQ ▸ (minpoly.monic hx).map (algebraMap F F₀))
  have hQ_deg : Q.natDegree ≤ 1 := by
    have hd := congrArg Polynomial.natDegree hQ; rw [Polynomial.natDegree_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hQ_ne, Polynomial.natDegree_X_sub_C] at hd
    have : (minpoly F x).natDegree ≤ 2 := by rw [← IntermediateField.adjoin.finrank hx, ← h2]; exact Submodule.finrank_le (IntermediateField.adjoin F {x}).toSubmodule
    omega
  rw [Polynomial.splits_iff_exists_multiset]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hQ_deg with h0 | h1
  · have hc : Q.coeff 0 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, h0] using hQ_monic
    refine ⟨{x}, ?_⟩; rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_one, mul_one, (Polynomial.monic_X_sub_C x).leadingCoeff]; simp
  · obtain ⟨a, _, b, hQb⟩ := Polynomial.natDegree_eq_one.mp h1; have hc : Q.coeff 1 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, h1] using hQ_monic
    have ha1 : a = 1 := by simpa [← hQb] using hc
    refine ⟨{x, -b}, ?_⟩; rw [hQ, ← hQb, ha1, map_one, one_mul, ((Polynomial.monic_X_sub_C x).mul (Polynomial.monic_X_add_C b)).leadingCoeff]; simp [sub_eq_add_neg]

private lemma isProGalois_quadFixing' (F F₀ : Type) [Field F] [NumberField F] [Field F₀] [NumberField F₀] [Algebra F F₀] [Algebra F New.Ω] [Algebra F₀ New.Ω]
    [IsScalarTower F F₀ New.Ω] (hopen : (quadFixingSubgroup F F₀).IsOpen) : New.IsProGalois (quadFixingSubgroup F F₀) F₀ New.Ω :=
  { toIsGaloisGroup := IsGaloisGroup.of_mulEquiv (quadFixingEquiv F F₀).symm fun _ _ ↦ rfl
    toCompactSpace := isCompact_iff_compactSpace.mp ((quadFixingSubgroup F F₀).isClosed_of_isOpen hopen).isCompact
    isOpen_stabilizer := fun x ↦ (New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) x).preimage continuous_subtypeVal }

/-- Split-prime 2D `IsApproximatingMonoid` trace limit requiring hypotheses on places with `HasSiblingPlace` and `P`. -/
theorem exists_rep_of_isApproximatingMonoid_fin2_splitPrime_on {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ))} (h_apx : New.IsApproximatingMonoid s c N)
    {S : Finset (New.FinPlace F)} {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.GalRep ℓ F (Fin 2)} (hr_cont : ∀ i, Continuous (r i))
    {P : New.FinPlace F → Prop} (hP : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F, P p.place)
    {a_O d_O : New.FinPlace F → O'} {a_i d_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.FinPlace F → PadicAlgCl ℓ}
    (hr_good : ∀ i, ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
      (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, r i g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
        (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = a_i i v ∧ (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = d_i i v)
    (ha_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → P v → (j (a_O v), fun i ↦ a_i i v) ∈ N)
    (hd_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → P v → (j (d_O v), fun i ↦ d_i i v) ∈ N) :
    ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → P v → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a_O v) ∧ (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d_O v) := by
  classical
  have hmost₀ : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F,
      p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal ∧ HasSiblingPlace p.place :=
    New.eventually_mostFrobenii (Filter.inter_mem S.finite_toSet.compl_mem_cofinite
      (Filter.inter_mem (New.finite_natCast_mem ℓ).compl_mem_cofinite
        (Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))).compl_mem_cofinite))
      fun p ⟨hpS, hpℓ, hp_diff⟩ ↦
        ⟨hpS, hpℓ, hasSiblingPlace_of_prime_q_unramified hdeg p.prime_q
          (not_mem_sq_of_not_dvd_different' p.prime_q hp_diff)⟩
  have hmost : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F,
      p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal ∧ HasSiblingPlace p.place ∧ P p.place :=
    (hmost₀.and hP).mono fun _ h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  let d (p : New.FrobeniusDatum F) : N := if h : p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal ∧ HasSiblingPlace p.place ∧ P p.place
    then ⟨(j (a_O p.place), fun i ↦ a_i i p.place), ha_mem p.place h.1 h.2.1 h.2.2.1 h.2.2.2⟩ else 1
  let ℱ (g : Gal(New.Ω/F)) : Filter N := (New.mostFrobeniiAt F g).map d
  have hmem (g : Gal(New.Ω/F)) : ∀ᶠ q : N in ℱ g, q.val.fst ∈ Set.range j := by
    rw [Filter.eventually_map]; filter_upwards [Filter.mem_inf_of_left hmost] with p hp using ⟨a_O p.place, by simp [d, hp]⟩
  have htr_cont (i) : Continuous fun g : Gal(New.Ω/F) ↦ (r i g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace := by simp only [Matrix.trace, Matrix.diag]; fun_prop
  have htend (g i) : (ℱ g).Tendsto (fun q : N ↦ q.val.snd i) (nhds (r i g).val.trace) := by
    rw [Filter.tendsto_map'_iff]; refine (New.tendsto_mostFrobeniiAt _ (htr_cont i)).congr' ?_
    filter_upwards [Filter.mem_inf_of_left hmost] with p hp; simp [d, hp, ((hr_good i p.place hp.1 hp.2.1 hp.2.2.1 p.valuationSubring p.isPlaceOver).2 p.frob p.isFrob_inv).1]
  obtain ⟨R, hR_cont, hR_nd, hR_mem⟩ := New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace h_apx ℱ (isComplete_range_padicAlgHom j) hmem hr_cont htend
  have h_eq_of_snd : ∀ {a b : PadicAlgCl ℓ} {f : _ → PadicAlgCl ℓ}, (a, f) ∈ N → (b, f) ∈ N → a = b :=
    fun ha hb ↦ tendsto_nhds_unique (h_apx.tendstoUniformly.tendsto_at ⟨_, ha⟩) (h_apx.tendstoUniformly.tendsto_at ⟨_, hb⟩)
  refine ⟨R, hR_cont, hR_nd, fun v hvS hvℓ hv_sib hvP A hA ↦ ⟨fun g hg ↦ ?_, fun σ hσ ↦ ?_⟩⟩
  · have htr_eq (h : Gal(New.Ω/F)) : (R (g * h)).val.trace = (R h).val.trace := by
      have hsnd : (fun i ↦ (r i (g * h)).val.trace) = fun i ↦ (r i h).val.trace := _root_.funext fun i ↦ by rw [map_mul, (hr_good i v hvS hvℓ hv_sib A hA).1 g hg, one_mul]
      exact h_eq_of_snd (hR_mem (g * h)) (hsnd ▸ hR_mem h)
    exact Units.ext (sub_eq_zero.mp (hR_nd _ (Submodule.sub_mem _ (Submodule.subset_span ⟨g, rfl⟩) (Submodule.subset_span ⟨1, by simp⟩)) fun h ↦ by
      rw [Matrix.sub_mul, Units.val_one, Matrix.one_mul, Matrix.trace_sub, ← Units.val_mul, ← map_mul, htr_eq h, sub_self]))
  · have hg_i (i) := (hr_good i v hvS hvℓ hv_sib A hA).2 σ hσ
    have hsnd : (fun i ↦ (r i σ).val.trace) = fun i ↦ a_i i v := _root_.funext fun i ↦ (hg_i i).1
    refine ⟨h_eq_of_snd (hR_mem σ) (hsnd ▸ ha_mem v hvS hvℓ hv_sib hvP), ?_⟩
    have h_det_id (M : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) : 2 * M.det = M.trace ^ 2 - (M ^ 2).trace := by
      rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two, sq, sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; ring
    let B : MvPolynomial (Fin 2) (PadicAlgCl ℓ) := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    let pts : Unit → Fin 2 → N := fun _ k ↦ if k = 0 then ⟨_, hR_mem σ⟩ else ⟨_, hR_mem (σ ^ 2)⟩
    have h_lim1 : Filter.Tendsto (fun η : Set.Ioi (0 : ℝ) ↦ ∑ i : Fin (s η), c η i * B.eval fun k ↦ (pts () k).val.snd ⟨η, i⟩) Filter.atBot (nhds (2 * (R σ).val.det)) := by
      convert (h_apx.tendstoUniformly_eval B pts).tendsto_at () using 2; simp [B, pts, h_det_id, map_pow, Units.val_pow_eq_pow_val]
    have h_lim2 : Filter.Tendsto (fun η : Set.Ioi (0 : ℝ) ↦ ∑ i : Fin (s η), c η i * B.eval fun k ↦ (pts () k).val.snd ⟨η, i⟩) Filter.atBot (nhds (2 * j (d_O v))) := by
      have h_sum_eq (η : Set.Ioi (0 : ℝ)) : (∑ i : Fin (s η), c η i * B.eval fun k ↦ (pts () k).val.snd ⟨η, i⟩) = 2 * ∑ i : Fin (s η), c η i * (⟨_, hd_mem v hvS hvℓ hv_sib hvP⟩ : N).val.snd ⟨η, i⟩ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h_eval : B.eval (fun k ↦ (pts () k).val.snd ⟨η, i⟩) = 2 * d_i ⟨η, i⟩ v := by
          simp only [B, pts, map_sub, map_pow, MvPolynomial.eval_X, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; rw [Units.val_pow_eq_pow_val, ← h_det_id, (hg_i ⟨η, i⟩).2]
        rw [h_eval]; dsimp; ring
      simp_rw [h_sum_eq]; exact (h_apx.tendstoUniformly.tendsto_at ⟨_, hd_mem v hvS hvℓ hv_sib hvP⟩).const_mul 2
    exact mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique h_lim1 h_lim2)

/-- Split-prime 2D `IsApproximatingMonoid` trace limit requiring hypotheses only at places with `HasSiblingPlace`. -/
theorem exists_rep_of_isApproximatingMonoid_fin2_splitPrime {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ))} (h_apx : New.IsApproximatingMonoid s c N)
    {S : Finset (New.FinPlace F)} {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.GalRep ℓ F (Fin 2)} (hr_cont : ∀ i, Continuous (r i))
    {a_O d_O : New.FinPlace F → O'} {a_i d_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.FinPlace F → PadicAlgCl ℓ}
    (hr_good : ∀ i, ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
      (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, r i g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
        (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = a_i i v ∧ (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = d_i i v)
    (ha_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → (j (a_O v), fun i ↦ a_i i v) ∈ N)
    (hd_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → (j (d_O v), fun i ↦ d_i i v) ∈ N) :
    ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a_O v) ∧ (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d_O v) := by
  obtain ⟨R, hRc, hRnd, hR⟩ := exists_rep_of_isApproximatingMonoid_fin2_splitPrime_on hdeg j h_apx hr_cont
    (P := fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ trivial) hr_good
    (fun v h1 h2 h3 _ ↦ ha_mem v h1 h2 h3) (fun v h1 h2 h3 _ ↦ hd_mem v h1 h2 h3)
  exact ⟨R, hRc, hRnd, fun v h1 h2 h3 ↦ hR v h1 h2 h3 trivial⟩

/-- Even degree `[F : ℚ] ≥ 2` with `≥ 2` places `u ≠ v₀` above `ℓ` under `CarayolSplitPrimeShimuraProp`
and `SphericalAtUQuatCongruenceProp` (invoking `hCar` strictly with `u ∉ S.erase u`). -/
theorem exists_geom_rep_even_two_places_splitPrime (hJL : QuaternionJLProp) (hCar : CarayolSplitPrimeShimuraProp)
    (hSph : SphericalAtUQuatCongruenceProp)
    {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F)) {u v₀ : New.FinPlace F} (hu : (ℓ : 𝓞 F) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal) (huv : u ≠ v₀)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0) {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hαu : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v))
    (h_par : ∀ (D_inf : QuatAlg F)
      (φ_inf : ∀ v : New.FinPlace F, D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
      (f_D : DefiniteQuatFn D_inf (QuatWeight.parallel k)),
      ¬ Even (u.asIdeal.ramificationIdx ℤ * u.asIdeal.inertiaDeg ℤ) ∨
        quatRightTranslate (D_inf.diagAtPlace u (φ_inf u) (-1) (-1)) f_D = f_D) :
    ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧ (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) := by
  classical
  let d_O : New.FinPlace F → O' := fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)
  obtain ⟨ιp, hιp⟩ := exists_padicIso_for_fixed_algHom j hι ((Set.countable_range a).union (Set.countable_range d_O))
  let : New.PadicIso ℓ := ιp
  obtain ⟨D_inf, 𝒪_inf, φ_inf, K_inf, f_D, hD_def, -, hK_exact, hK_open, hfD_mem, hfD_ne, hfD_T, -, hfD_Z⟩ :=
    hJL.shimizu_bergman_jl_even ℓ F hdeg heven k hk_odd hk3 𝔫 h𝔫 O' ι hι ψ f hf hf0 a α ha hα hαu
  let S : Finset (New.FinPlace F) := (idealDivisors 𝔫).biUnion fun 𝔯 ↦ if h : 𝔯.1.IsPrime then {⟨𝔯.1, h, by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔯.2⟩} else ∅
  have hv_S (v : New.FinPlace F) : v ∉ S ↔ ¬ v.asIdeal ∣ 𝔫.1 := not_congr ⟨fun hv ↦ by
    obtain ⟨𝔯, h𝔯, hvr⟩ := Finset.mem_biUnion.mp hv; split_ifs at hvr with hp <;> [exact (Finset.mem_singleton.mp hvr) ▸ mem_idealDivisors_iff.mp h𝔯; simp at hvr],
    fun hv ↦ Finset.mem_biUnion.mpr ⟨primeIdeal0 v, mem_idealDivisors_iff.mpr hv, by simp [v.isPrime]⟩⟩
  have hAu := New.FinPlace.isPlaceOver_placeOver u; obtain ⟨e, he⟩ := New.exists_comap_intQpBar_eq (p := ℓ) (hAu.valuation_natCast_lt_one_iff.mpr hu)
  let σℂ : F →+* ℂ := New.ιℓ.symm.toRingHom.comp (e.comp (algebraMap F New.Ω)); let τ₀ : InfinitePlace F := InfinitePlace.mk σℂ
  have hτ₀_u : New.inducedPrime (p := ℓ) τ₀.embedding = u := by
    have hcomp : New.ιℓ.toRingHom.comp τ₀.embedding = e.comp (algebraMap F New.Ω) := by rw [InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.mp (NumberField.IsTotallyReal.isReal τ₀))]; ext x; simp [σℂ]
    exact (show New.IsPlaceOver (New.placeOver u) (New.inducedPrime (p := ℓ) τ₀.embedding) by rw [New.inducedPrime, hcomp, ← he]; exact New.isPlaceOver_placeOfEmb (p := ℓ) (j := e)).unique hAu
  let a_T : New.FinPlace F → ℂ := fun v ↦ ι (a v); let a_S : New.FinPlace F → ℂ := fun v ↦ ι (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 2))
  have ha_S_eq : ∀ w : New.FinPlace F, ¬ w.asIdeal ∣ 𝔫.1 → quatRightTranslate (D_inf.diagAtPlace w (φ_inf w) (New.uniformizer w) (New.uniformizer w)) f_D = a_S w • f_D := fun w hw ↦ by
    obtain ⟨hdiag, hfrac⟩ := diagAtPlace_uniformizer_eq_scalarAdelic D_inf w (φ_inf w); rw [hdiag]
    convert hfD_Z (primeIdeal0 w) (New.locIdele w (New.uniformizer w)) (fun v hv hvw ↦ hw (((w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvw)).symm) ▸ hv))
      hfrac (fun v hv ↦ New.locIdele_apply_of_ne (fun (h : v = w) ↦ hw (h ▸ hv)) _) using 2; simp [a_S, map_mul, map_pow, map_natCast]
  obtain ⟨D_v₀, hsplit₀, φ_indef, s, c, N, k_i, w_i, 𝒪_i, K_i, f_i, a_T_i, a_S_i, hD_indef, hD_ram, h_apx, h_diag, h_i, h_mem_away⟩ :=
    hSph ℓ F hdeg heven k hk_odd hk3 D_inf hD_def φ_inf 𝒪_inf K_inf hK_open hK_exact.1 S
      (fun w hw ↦ isMaximalCompactAt_of_isExactQuatLevelK1 hK_exact ((hv_S w).mp hw)) u v₀ hu hv₀ huv τ₀ hτ₀_u f_D hfD_mem hfD_ne (h_par D_inf φ_inf f_D) a_T a_S (fun w hw ↦ hfD_T w ((hv_S w).mp hw)) (fun w hw ↦ ha_S_eq w ((hv_S w).mp hw))
  have hsplit_ne : ∀ w : New.FinPlace F, D_v₀.IsSplitAtFinPlace w → w ≠ v₀ := fun w hw hweq ↦ (show w ∈ D_v₀.ramFinPlaces from hweq ▸ hD_ram ▸ Set.mem_singleton v₀) hw
  let φ' : ∀ w : New.FinPlace F, D_v₀.IsSplitAtFinPlace w → D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) := fun w hw ↦ φ_indef w (hsplit_ne w hw)
  have hr_ex (i) : ∃ r : New.GalRep ℓ F (Fin 2), Continuous r ∧ ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
      (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, r g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
        (r σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (a_T_i i v) ∧ (r σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((v.q : ℂ) * a_S_i i v) := by
    obtain ⟨hk_i, hwt_ge_i, hwt3_i, hdet_i, hwt_u_i, hKopen_i, hKle_i, hmax_i, hf_i, hf0_i, hT_i, hS_i⟩ := h_i i
    have hu_split : D_v₀.IsSplitAtFinPlace u := by by_contra hns; have hmem : u ∈ D_v₀.ramFinPlaces := hns; rw [hD_ram, Set.mem_singleton_iff] at hmem; exact huv hmem
    have hu_sib : HasSiblingPlace u := hasSiblingPlace_of_ne_prime Fact.out huv.symm hu hv₀
    obtain ⟨r, hr_cont, -, hr_away, -⟩ := hCar ℓ F hdeg D_v₀ τ₀ hsplit₀ hD_indef (Or.inr ⟨v₀, hv₀, hD_ram⟩) φ' (k_i i) hk_i (w_i i) hwt_ge_i
      hwt3_i hdet_i (𝒪_i i) (K_i i) hKopen_i hKle_i (S.erase u) (fun v hv hvS ↦ hmax_i v (hsplit_ne v hv) hvS)
      (f_i i) hf_i hf0_i (a_T_i i) (a_S_i i) (fun v hv hvS ↦ hT_i v (hsplit_ne v hv) hvS) (fun v hv hvS z ↦ hS_i v (hsplit_ne v hv) hvS z)
      (hτ₀_u.symm ▸ Finset.notMem_erase u S) (hτ₀_u.symm ▸ hu_split) (hτ₀_u.symm ▸ hu_sib) hwt_u_i
    refine ⟨r, hr_cont, fun v hvS hvℓ hv_sib A hA ↦ hr_away v (by by_contra hns; have : v ∈ D_v₀.ramFinPlaces := hns; rw [hD_ram, Set.mem_singleton_iff] at this; exact hvℓ (this ▸ hv₀)) (fun hmem ↦ hvS (Finset.erase_subset u S hmem)) hvℓ hv_sib A hA⟩
  choose r hr_cont hr_good using hr_ex
  have ha_mem : ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → (j (a v), fun i ↦ New.ιℓ (a_T_i i v)) ∈ N :=
    fun v hvS hvℓ _ ↦ by change (j (a v), _) ∈ N; rw [← hιp (a v) (Or.inl ⟨v, rfl⟩)]; exact (h_mem_away v hvS hvℓ).1
  have hd_mem : ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v → (j (d_O v), fun i ↦ New.ιℓ ((v.q : ℂ) * a_S_i i v)) ∈ N := fun v hvS hvℓ _ ↦ by
    have hq : ‖(v.q : PadicAlgCl ℓ)‖ ≤ 1 := by simpa using New.norm_le_one_of_isIntegral (Int.castRingHom (PadicAlgCl ℓ)) (isIntegral_natCast v.q)
    have h_eq : (v.q : ℂ) * a_S v = ι (d_O v) := by simp only [a_S, d_O, map_mul, map_pow, map_natCast, New.FinPlace.q]; rw [mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have hmul := N.mul_mem (h_diag (v.q : PadicAlgCl ℓ) hq) (h_mem_away v hvS hvℓ).2
    have hfst : (v.q : PadicAlgCl ℓ) * New.ιℓ (a_S v) = j (d_O v) := by rw [← map_natCast New.ιℓ v.q, ← map_mul, h_eq]; exact hιp (d_O v) (Or.inr ⟨v, rfl⟩)
    have hsnd : (fun _ ↦ (v.q : PadicAlgCl ℓ)) * (fun i ↦ New.ιℓ (a_S_i i v)) = fun i ↦ New.ιℓ ((v.q : ℂ) * a_S_i i v) := _root_.funext fun i ↦ by rw [Pi.mul_apply, ← map_natCast New.ιℓ v.q, ← map_mul]
    rwa [Prod.mk_mul_mk, hfst, hsnd] at hmul
  obtain ⟨R, hR_cont, hR_nd, hR_good⟩ := exists_rep_of_isApproximatingMonoid_fin2_splitPrime hdeg j h_apx hr_cont hr_good ha_mem hd_mem
  exact ⟨R, hR_cont, hR_nd, fun v hv hvℓ hv_sib A hA ↦ hR_good v ((hv_S v).mpr hv) hvℓ hv_sib A hA⟩

/-- Two-place even-degree geometric realization contract (without `SphericalAtUQuatCongruenceProp`). -/
abbrev SplitPrimeTwoPlaceProp : Prop :=
  ∀ {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F → Even (Module.finrank ℚ F) →
    ∀ {u v₀ : New.FinPlace F}, (ℓ : 𝓞 F) ∈ u.asIdeal → (ℓ : 𝓞 F) ∈ v₀.asIdeal → u ≠ v₀ →
    ∀ {k : ℕ}, Odd k → 3 ≤ k →
    ∀ {𝔫 : (Ideal (𝓞 F))⁰}, (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    ∀ {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
      {ι : O' →+* ℂ}, Function.Injective ι →
    ∀ (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F},
      f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) → f ≠ 0 →
      ∀ {a α : HeightOneSpectrum (𝓞 F) → O'},
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
      (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) →
      ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
        ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
              (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
              (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))

/-- Unified geometric-Frobenius realization under `CarayolSplitPrimeShimuraProp` for ALL `[F : ℚ] ≥ 2`,
parameterized by `hTwoPlace : SplitPrimeTwoPlaceProp`. -/
theorem exists_geom_rep_all_degrees_splitPrime_of_twoPlace (hJL : QuaternionJLProp)
    (hTwoPlace : SplitPrimeTwoPlaceProp)
    {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] (hdeg : 2 ≤ Module.finrank ℚ F)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0) {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hαu : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧ (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) := by
  classical
  obtain ⟨ιp, hι_a, hι_ψ⟩ := exists_padicIso_for_eigenform' hι j ψ a; let _ : New.PadicIso ℓ := ιp
  obtain ⟨v_ell, hv_ell⟩ := New.FinPlace.exists_natCast_mem F ℓ
  let P_F := carayolHeckePolySystem (fun v ↦ ι (a v)) (fun v ↦ ι (charOnIdeal ψ v.asIdeal) * (v.q : ℂ) ^ (k - 2))
  let S_n : Finset (New.FinPlace F) := (Ideal.finite_factors (nonZeroDivisors.ne_zero 𝔫.2)).toFinset
  have h_step (S : Finset (New.FinPlace F)) : ∃ (N : Subgroup Gal(New.Ω/F)) (ρ : N →* GL (Fin 2) (PadicAlgCl ℓ)),
      N.IsOpen ∧ N.Normal ∧ New.GaloisRep.Attached P_F ρ N.subtype ∧
      (∀ v ∈ S, ∀ A : New.ClosurePlace, New.IsPlaceOver A v → New.decompGroup Gal(New.Ω/F) A ≤ N) ∧
      (∀ v ∈ S, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ∀ hm : g ∈ N, ρ ⟨g, hm⟩ = 1) ∧
        (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ → ∀ hm : σ ∈ N,
          (ρ ⟨σ, hm⟩ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
          (ρ ⟨σ, hm⟩ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)))) ∧
      ∃ (q₀ : New.FinPlace F) (A₀ : New.ClosurePlace), q₀ ∉ S ∧ (ℓ : 𝓞 F) ∉ q₀.asIdeal ∧ ¬ q₀.asIdeal ∣ 𝔫.1 ∧
        New.IsPlaceOver A₀ q₀ ∧ ∀ H : Subgroup Gal(New.Ω/F), (New.inertiaGroup Gal(New.Ω/F) A₀ : Set Gal(New.Ω/F)) ⊆ H → ∀ g : Gal(New.Ω/F), ∃ h ∈ H, g * h ∈ N := by
    obtain ⟨F₀, _, _, _, _, _, _, 𝔫₀, ψ₀, f₀, a₀, α₀, h2₀, hsp₀, ⟨q₀, A₀, hq₀_S, hq₀_ell, hq₀_n, hA₀, s₀, hs₀_in, hs₀_move⟩, h𝔫₀, h𝔫₀_ndvd, hf₀_mem, hf₀_ne, ha₀, hα₀, hα₀_eq, ha₀_eq⟩ :=
      hJL.split_quadratic_baseChange ℓ F hdeg k hk_odd hk3 𝔫 h𝔫 O' ι hι ψ f hf hf0 a α ha hα hαu S
    have hdeg₀ : 2 ≤ Module.finrank ℚ F₀ := by rw [← Module.finrank_mul_finrank ℚ F F₀, h2₀]; omega
    have heven₀ : Even (Module.finrank ℚ F₀) := by rw [← Module.finrank_mul_finrank ℚ F F₀, h2₀]; exact even_two.mul_left _
    obtain ⟨u₀, v₀, huv₀, hu₀_b, hv₀_b⟩ := (hsp₀ v_ell (Or.inl hv_ell)).1
    obtain ⟨R₀, hR₀_cont, hR₀_nd, hR₀_good⟩ := hTwoPlace hdeg₀ heven₀ (by simpa [← hu₀_b] using hv_ell) (by simpa [← hv₀_b] using hv_ell)
      huv₀ hk_odd hk3 h𝔫₀ hι j hf₀_mem hf₀_ne ha₀ hα₀ fun w hw ↦ hα₀_eq w hw ▸ hαu (New.FinPlace.below F w) (by change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hw)
    have hN₀ := quadFixingSubgroup_isOpen_normal_cosets (F := F) (F₀ := F₀) h2₀; let ρ₀ := R₀.comp (quadFixingEquiv F F₀).symm.toMonoidHom
    have hρ₀_att : New.GaloisRep.Attached P_F ρ₀ (quadFixingSubgroup F F₀).subtype := by
      have : Fact (quadFixingSubgroup F F₀).IsOpen := ⟨hN₀.1⟩; have : IsGalois F F₀ := isGalois_of_finrank_eq_two' h2₀
      let _ := isProGalois_quadFixing' F F₀ hN₀.1; have : IsClosed (quadFixingSubgroup F F₀ : Set Gal(New.Ω/F)) := (quadFixingSubgroup F F₀).isClosed_of_isOpen hN₀.1
      refine ⟨hR₀_cont.comp (New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl), hR₀_nd.comp _ (by rw [MonoidHom.range_eq_top.mpr (quadFixingEquiv F F₀).symm.surjective]; infer_instance),
        hN₀.1.isOpenMap_subtypeVal, fun η hη ↦ ?_⟩
      let D_F0 : ℕ := Ideal.absNorm (differentIdeal ℤ (𝓞 F₀))
      have hD_F0 : D_F0 ≠ 0 := by simpa [D_F0, Ideal.absNorm_eq_zero_iff] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F₀)
      have h_most : ∀ᶠ y : New.FrobeniusDatum F in New.mostFrobenii F, y.place ∉ S_n ∧ (ℓ : 𝓞 F) ∉ y.place.asIdeal ∧ (D_F0 : 𝓞 F) ∉ y.place.asIdeal ∧ New.inertiaGroup Gal(New.Ω/F) y.valuationSubring ≤ quadFixingSubgroup F F₀ :=
        New.eventually_mostFrobenii (S_n.finite_toSet.eventually_cofinite_notMem.and ((New.finite_natCast_mem ℓ).eventually_cofinite_notMem.and
          ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hD_F0))).eventually_cofinite_notMem.and (New.finite_ramified hN₀.1)))) fun y ⟨hS, hℓ, hD, hI⟩ ↦ ⟨hS, hℓ, fun hmem ↦ hD (Ideal.dvd_span_singleton.mpr hmem), hI _ y.isPlaceOver⟩
      filter_upwards [h_most] with y ⟨hyS, hyℓ, hyD, hyI⟩ x hx i
      have hdec := y.isPlaceOver.decompGroup_le y.isFrob_inv hN₀.1 hyI (hx ▸ (quadFixingSubgroup F F₀).inv_mem x.prop)
      obtain ⟨w, hw, hw_below⟩ := y.isPlaceOver.exists_above (L := F₀); have hw_q : w.q = y.place.q := ((y.isPlaceOver.ramification_in_tower (quadFixingSubgroup F F₀) hw).1 hdec).1
      have hw_ndiff : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 F₀) := fun hdvd ↦ hyD <| by have hm₀ : (D_F0 : 𝓞 F₀) ∈ w.asIdeal := Ideal.dvd_iff_le.mp hdvd (Ideal.absNorm_mem _); rw [← hw_below]; change algebraMap (𝓞 F) (𝓞 F₀) (D_F0 : 𝓞 F) ∈ w.asIdeal; simpa using hm₀
      have hw_sib : HasSiblingPlace w := hasSiblingPlace_of_prime_q_unramified hdeg₀ (hw_q ▸ y.prime_q) (not_mem_sq_of_not_dvd_different' (hw_q ▸ y.prime_q) hw_ndiff)
      have hw_ndvd : ¬ w.asIdeal ∣ 𝔫₀.1 := h𝔫₀_ndvd w (hw_below ▸ by simpa [S_n] using hyS) (hw_below ▸ hw_q)
      have hw_ell : (ℓ : 𝓞 F₀) ∉ w.asIdeal := fun hmem ↦ hyℓ <| hw_below ▸ by change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hmem
      obtain ⟨htr, hdet⟩ := (hR₀_good w hw_ndvd hw_ell hw_sib y.valuationSubring hw).2 ((quadFixingEquiv F F₀).symm x) (by change New.IsFrob _ _ (x.val)⁻¹; rw [hw_q, show x.val = y.frob from hx]; exact y.isFrob_inv)
      obtain ⟨ha_eq, hψ_eq⟩ := ha₀_eq w hw_ndvd (hw_below ▸ by simpa [S_n] using hyS) (hw_below ▸ hw_q); rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have htr' : (R₀ ((quadFixingEquiv F F₀).symm x) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (ι (a y.place)) := by rw [htr, ha_eq, hw_below, hι_a]
      have hdet' : (R₀ ((quadFixingEquiv F F₀).symm x) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((y.place.q : ℂ) * (ι (charOnIdeal ψ y.place.asIdeal) * (y.place.q : ℂ) ^ (k - 2))) := by
        rw [hdet, hψ_eq, hw_below, ← New.FinPlace.q, hw_q, show (y.place.q : ℂ) * (ι (charOnIdeal ψ y.place.asIdeal) * (y.place.q : ℂ) ^ (k - 2)) = ι (charOnIdeal ψ y.place.asIdeal) * (y.place.q : ℂ) ^ (k - 1) from by rw [mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]]
        simp only [map_mul, map_pow, map_natCast, hι_ψ, New.FinPlace.q]
      change ‖((R₀ ((quadFixingEquiv F F₀).symm x)).val.charpoly - (P_F y.place).map New.ιℓ.toRingHom).coeff i‖ ≤ η
      rw [matrix_fin2_charpoly_eq, htr', hdet']; dsimp [P_F, carayolHeckePolySystem]; rw [carayolHeckePoly_map, carayolHeckePoly]; simp [map_mul, map_natCast]; exact hη.le
    refine ⟨quadFixingSubgroup F F₀, ρ₀, hN₀.1, hN₀.2.1, hρ₀_att, fun v hv A hA ↦ decompGroup_le_quadFixingSubgroup_of_splits h2₀ (hsp₀ v (Or.inr hv)).1 hA,
      fun v hv hndvd hv_ell A hA ↦ ?_, ⟨q₀, A₀, hq₀_S, hq₀_ell, hq₀_n, hA₀, fun H hIH g ↦ hN₀.2.2 ⟨s₀, hs₀_in, hs₀_move⟩ H hIH g⟩⟩
    obtain ⟨w, hw, hw_below⟩ := hA.exists_above (L := F₀); have hw_q : w.q = v.q := (hsp₀ v (Or.inr hv)).2 w hw_below
    obtain ⟨w₁, w₂, hne₁₂, hw₁_below, hw₂_below⟩ := (hsp₀ v (Or.inr hv)).1
    obtain ⟨w', hw'_ne, hw'_below⟩ : ∃ w' : New.FinPlace F₀, w' ≠ w ∧ w'.below F = v := by by_cases h : w = w₁ <;> [exact ⟨w₂, h ▸ hne₁₂.symm, hw₂_below⟩; exact ⟨w₁, Ne.symm h, hw₁_below⟩]
    obtain ⟨p, -, -, hpv, hp_prime, -⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
    have hpw : (p : 𝓞 F₀) ∈ w.asIdeal := by simpa using (show (p : 𝓞 F) ∈ (w.below F).asIdeal from hw_below ▸ hpv)
    have hpw' : (p : 𝓞 F₀) ∈ w'.asIdeal := by simpa using (show (p : 𝓞 F) ∈ (w'.below F).asIdeal from hw'_below ▸ hpv)
    have hgood := hR₀_good w (h𝔫₀_ndvd w (hw_below ▸ hndvd) (hw_below ▸ hw_q)) (fun hmem ↦ hv_ell <| hw_below ▸ by change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hmem)
      (hasSiblingPlace_of_ne_prime hp_prime hw'_ne hpw hpw') A hw
    refine ⟨fun g hg hm ↦ by simpa [ρ₀] using hgood.1 ((quadFixingEquiv F F₀).symm ⟨g, hm⟩) hg, fun σ hσ hm ↦ ?_⟩
    obtain ⟨ha_eq, hψ_eq⟩ := ha₀_eq w (h𝔫₀_ndvd w (hw_below ▸ hndvd) (hw_below ▸ hw_q)) (hw_below ▸ hndvd) (hw_below ▸ hw_q)
    obtain ⟨htr, hdet⟩ := hgood.2 ((quadFixingEquiv F F₀).symm ⟨σ, hm⟩) (by change New.IsFrob A w.q σ⁻¹; rwa [hw_q])
    exact ⟨htr.trans (by rw [ha_eq, hw_below]), hdet.trans (by rw [hψ_eq, hw_below]; simp only [New.FinPlace.q, hw_q])⟩
  obtain ⟨N₀, ρ₀, hN₀_open, hN₀_norm, hρ₀, -, -, q₀, A₀, -, hq₀_ell, hq₀_n, hA₀, h_gen⟩ := h_step ∅
  obtain ⟨S_fin, hmem_S, hq₀_S⟩ : ∃ S_fin : ℕ → Finset (New.FinPlace F), (∀ T (v : New.FinPlace F), v.q ≤ T → v ∈ S_fin T) ∧ (∀ T, q₀ ∈ S_fin T) := by
    refine ⟨fun T ↦ ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_pos T).ne'))).subset
      (show {v : New.FinPlace F | v.q ≤ T} ⊆ {v : New.FinPlace F | v.asIdeal ∣ Ideal.span {(T.factorial : 𝓞 F)}} from fun v hv ↦ by
        obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero (by simp [New.FinPlace.q, Ideal.absNorm_eq_zero_iff, v.ne_bot])) hv
        exact Ideal.dvd_span_singleton.mpr (by rw [hm, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.asIdeal)))).toFinset ∪ {q₀}, fun T v hv ↦ by simp [hv], fun T ↦ by simp⟩
  choose N ρ hN_open hN_norm hρ hN_dec hN_good _ using fun T : ℕ ↦ h_step (S_fin T)
  obtain ⟨R, hR⟩ := New.GaloisRep.exists_attached_of_open_subgroups hρ₀ hN_open hρ h_gen
    (fun s hs c T ↦ let hs' := New.IsFrob.conj hs c; let hm := hN_dec T q₀ (hq₀_S T) (c • A₀) (hA₀.smul c) hs'.1; ⟨hm, (hN_good T q₀ (hq₀_S T) hq₀_n hq₀_ell (c • A₀) (hA₀.smul c)).1 _ hs' hm⟩)
    (fun y A s _ hyA hs ↦ ⟨y.q, hN_dec y.q y (hmem_S y.q y le_rfl) A hyA hs.1⟩)
  have hR_top : New.GaloisRep.Attached P_F (R.comp (⊤ : Subgroup Gal(New.Ω/F)).subtype) (⊤ : Subgroup Gal(New.Ω/F)).subtype :=
    ⟨hR.continuous.comp continuous_subtypeVal, hR.isTraceNondeg.comp _ (by rw [Subgroup.range_subtype]; infer_instance),
     (Subgroup.isOpen_mono le_top hN₀_open).isOpenMap_subtypeVal, fun η hη ↦ (hR.eventually_norm_coeff_le hη).mono fun y hy x hx i ↦ hy x.val hx i⟩
  refine ⟨R, hR.continuous, hR.isTraceNondeg, fun v hndvd hv_ell A hA ↦ ?_⟩
  have hdec := hN_dec v.q v (hmem_S v.q v le_rfl) A hA; obtain ⟨Q, hQ⟩ := exists_conj_on_inf_of_attached (hρ v.q) hR_top
  have hconj (g : N v.q) : R g.1 = Q⁻¹ * (ρ v.q) g * Q := Units.ext <| by have h1 : ((ρ v.q) g).val * Q.val = Q.val * (R g.1).val := hQ ⟨g.1, g.2, Subgroup.mem_top _⟩; simpa [Matrix.mul_assoc] using (congrArg (Q.val⁻¹ * ·) h1).symm
  have hgood := hN_good v.q v (hmem_S v.q v le_rfl) hndvd hv_ell A hA
  refine ⟨fun g hg ↦ by rw [hconj ⟨g, hdec hg.1⟩, hgood.1 g hg (hdec hg.1), mul_one, inv_mul_cancel], fun σ hσ ↦ ?_⟩
  have hm : σ ∈ N v.q := inv_mem_iff.mp (hdec hσ.1); obtain ⟨htr, hdet⟩ := hgood.2 σ hσ hm
  rw [show (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = Q.val⁻¹ * (ρ v.q ⟨σ, hm⟩).val * Q.val from by simpa using congrArg Units.val (hconj ⟨σ, hm⟩)]
  exact ⟨by simpa [Matrix.trace_mul_cycle, Q.val_inv] using htr, by rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul, hdet]⟩

/-- Unified geometric-Frobenius realization under `CarayolSplitPrimeShimuraProp` for ALL `[F : ℚ] ≥ 2`. -/
theorem exists_geom_rep_all_degrees_splitPrime (hJL : QuaternionJLProp) (hCar : CarayolSplitPrimeShimuraProp)
    (hSph : SphericalAtUQuatCongruenceProp) (hBiquad : SplitPrimeBiquadraticBridgeProp)
    {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] (hdeg : 2 ≤ Module.finrank ℚ F)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0) {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hαu : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧ (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) :=
  exists_geom_rep_all_degrees_splitPrime_of_twoPlace hJL (hBiquad hJL hCar hSph) hdeg hk_odd hk3 h𝔫 hι j hf hf0 ha hα hαu

/-- Split-Prime Main Bridge parameterized by `hTwoPlace : SplitPrimeTwoPlaceProp`. -/
theorem hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_of_twoPlace (hJL : QuaternionJLProp)
    (hTwoPlace : SplitPrimeTwoPlaceProp) : HilbertGalRepExistenceProp := by
  intro ℓ hℓ F _ _ _ _ hdeg k hk_odd hk3 𝔫 h𝔫 O' _ _ _ _ _ ι hι ψ f hf hf0 a α ha hα hαu
  have : New.ThePrime ℓ := ⟨⟩; obtain ⟨j⟩ := exists_padicAlgHom_of_finite_dvr (ℓ := ℓ) hι
  obtain ⟨R_geom, hRg_cont, hRg_nd, hRg_good⟩ := exists_geom_rep_all_degrees_splitPrime_of_twoPlace hJL hTwoPlace hdeg hk_odd hk3 h𝔫 hι j hf hf0 ha hα hαu
  let S : Set (New.FinPlace F) := {v | v.asIdeal ∣ 𝔫.1 ∨ (ℓ : 𝓞 F) ∈ v.asIdeal}
  let dO' : New.FinPlace F → O' := fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)
  obtain ⟨R, hR_cont, hR_nd, hR_good⟩ := exists_arith_rep_of_geom (S := S) (a := fun v ↦ j (a v)) (d := fun v ↦ j (dO' v))
    hRg_cont hRg_nd (fun v hv A hA ↦ hRg_good v (fun hdvd ↦ hv (Or.inl hdvd)) (fun hmem ↦ hv (Or.inr hmem)) A hA)
  let S_fin : Finset (New.FinPlace F) := (Ideal.finite_factors (nonZeroDivisors.ne_zero 𝔫.2)).toFinset
  have hS_sub : ∀ v : New.FinPlace F, v ∉ S_fin → v ∉ S := fun v hv hvs ↦ by have hndvd : ¬ v.asIdeal ∣ 𝔫.1 := (by simpa [S_fin] using hv); exact hvs.elim hndvd (fun hmem ↦ hndvd (h𝔫 v hmem))
  have htr : ∀ g : Gal(New.Ω/F), ∃ t : O', (R g).val.trace = j t := trace_mem_range_of_chebotarev j hR_cont (S := S_fin) fun v hv A hA σ hσ ↦ ⟨a v, (hR_good v (hS_sub v hv) A hA).2 σ hσ |>.1⟩
  have hodd : ∀ c : Gal(New.Ω/F), New.IsComplexConj c → (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = -1 :=
    det_complexConj_eq_neg_one_of_cuspForm hdeg hk_odd hι j hf hf0 hR_cont (fun v hv1 hv2 A hA g hg ↦ (hR_good v (fun h ↦ h.elim hv1 hv2) A hA).1 g hg) (fun v hv1 hv2 A hA σ hσ ↦ (hR_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.2)
  obtain ⟨ρ, hρ_cont, hρ_ss, hρ_good, hρ_odd⟩ := exists_integral_semisimple_of_odd_arith j hR_cont hR_nd htr exists_complexConj_of_isTotallyReal hodd (S := S) (a := a) (d := dO') hR_good
  exact ⟨ρ, hρ_cont, hρ_ss, fun v hv1 hv2 A hA g hg ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).1 g hg,
    fun v hv1 hv2 A hA σ hσ ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.1, fun v hv1 hv2 A hA σ hσ ↦ (hρ_good v (fun h ↦ h.elim hv1 hv2) A hA).2 σ hσ |>.2, hρ_odd⟩

/-- **Split-Prime Main Bridge Theorem (`G-#2` + `G-#3a_splitPrime` → `G-#3b`)**. -/
theorem hilbertGalRepExistence_of_jl_and_splitPrimeCarayol (hJL : QuaternionJLProp) (hCar : CarayolSplitPrimeShimuraProp)
    (hSph : SphericalAtUQuatCongruenceProp) (hBiquad : SplitPrimeBiquadraticBridgeProp) : HilbertGalRepExistenceProp :=
  hilbertGalRepExistence_of_jl_and_splitPrimeCarayol_of_twoPlace hJL (hBiquad hJL hCar hSph)

end Lib.HilbertGalois.Carayol
