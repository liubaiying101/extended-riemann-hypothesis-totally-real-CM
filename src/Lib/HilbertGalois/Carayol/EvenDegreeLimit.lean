module

public import Lib.ClassField.Places.Ideles
public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.GaloisRep.Main.Defs
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Even-degree `ℓ`-adic trace-limit Galois representation (`W3c_Existence`, part 1)

Given `QuaternionJLProp` + `CarayolShimuraProp`, even `[F : ℚ] ≥ 2`, and two distinct places
`u ≠ v₀` above `ℓ`, combines `shimizu_bergman_jl_even`, `definite_to_indefinite_congruence`,
`CarayolShimuraProp`, and `New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace` to
construct a continuous trace-nondegenerate `R_geom : New.GalRep ℓ F (Fin 2)` (geometric Frobenius
conventions) unramified off `𝔫ℓ` with exact `trace = j (a v)` and
`det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal) ^ (k - 1))`, for any fixed
`j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
  Lib.HilbertModularForms Lib.HilbertGalois.Rational
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Carayol

section LimitHelpers

/-- For a fixed `ℤ_[ℓ]`-algebra embedding `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`, injective `ι : O' →+* ℂ`,
and any countable subset `S ⊆ O'`, there exists `ιp : New.PadicIso ℓ` satisfying
`ιp.ιℓ (ι x) = j x` for all `x ∈ S`. -/
theorem exists_padicIso_for_fixed_algHom {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {S : Set O'} (hS : S.Countable) :
    ∃ ιp : New.PadicIso ℓ, ∀ x ∈ S, ιp.ιℓ (ι x) = j x := by
  let T : Set (FractionRing O') := algebraMap O' (FractionRing O') '' S
  let K₀ : Subfield (FractionRing O') := Subfield.closure T
  have : Countable K₀ := by
    let F : ℕ → Set (FractionRing O') := Nat.rec (({0, 1} : Set _) ∪ T) fun _ A ↦
      A ∪ Set.image2 (· + ·) A A ∪ (Neg.neg '' A) ∪ Set.image2 (· * ·) A A ∪ (Inv.inv '' A)
    have hFc : ∀ n, (F n).Countable := fun n ↦ by
      induction n with
      | zero => exact ((Set.countable_singleton 0).union (Set.countable_singleton 1)).union (hS.image _)
      | succ _ ih => exact (((ih.union (ih.image2 ih _)).union (ih.image _)).union (ih.image2 ih _)).union (ih.image _)
    have hFm : ∀ {m n}, m ≤ n → F m ⊆ F n := fun hmn ↦ by
      induction hmn with
      | refl => exact Set.Subset.rfl
      | @step _ _ ih => exact ih.trans fun _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx)))
    let U : Subfield (FractionRing O') :=
      { carrier := ⋃ n, F n
        zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩
        one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr rfl)⟩
        add_mem' := fun hx hy ↦ by
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
          exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hFm (le_max_left m n) hm, _, hFm (le_max_right m n) hn, rfl⟩)))⟩
        neg_mem' := fun hx ↦ by obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inl (Or.inr ⟨_, hm, rfl⟩))⟩
        mul_mem' := fun hx hy ↦ by
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
          exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ⟨_, hFm (le_max_left m n) hm, _, hFm (le_max_right m n) hn, rfl⟩)⟩
        inv_mem' := fun {x} hx ↦ by obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨_, hm, rfl⟩⟩ }
    have hle : (K₀ : Set (FractionRing O')) ⊆ (U : Set (FractionRing O')) :=
      Subfield.closure_le.mpr fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inr hx⟩
    exact ((Set.countable_iUnion hFc).mono hle).to_subtype
  let : Algebra K₀ (PadicAlgCl ℓ) := ((padicFracHom j).comp K₀.subtype).toAlgebra
  obtain ⟨φ, hφ⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap ℓ (PadicAlgCl ℓ)
    ((IsFractionRing.lift hι).comp K₀.subtype)
  refine ⟨⟨φ.symm⟩, fun x hx ↦ ?_⟩
  have h1 := hφ ⟨algebraMap O' (FractionRing O') x, Subfield.subset_closure ⟨x, hx, rfl⟩⟩
  change φ (padicFracHom j (algebraMap O' (FractionRing O') x)) =
    IsFractionRing.lift hι (algebraMap O' (FractionRing O') x) at h1
  rw [padicFracHom, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at h1
  exact φ.symm_apply_eq.mpr h1.symm

/-- For a finite `ℤ_[ℓ]`-DVR `O'` and `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`, `Set.range j` is complete
(being compact as the continuous image of a finitely generated `ℤ_[ℓ]`-module). -/
theorem isComplete_range_padicAlgHom {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) :
    IsComplete (Set.range j) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[ℓ]) (M := O')
  let f : (s → ℤ_[ℓ]) → PadicAlgCl ℓ :=
    fun c ↦ ∑ x : s, algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (c x) * j x.1
  have : Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
    have hQ : Continuous (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) :=
      (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm, ← map_sub, norm_algebraMap']).continuous
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    exact hQ.comp continuous_subtypeVal
  have hf_cont : Continuous f := by fun_prop
  have hrange : Set.range j = Set.range f := by
    ext y; refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp (show z ∈ Submodule.span ℤ_[ℓ] (s : Set O') by simp [hs])
      refine ⟨fun x ↦ c x.1, ?_⟩
      simp only [f, map_sum, Algebra.smul_def, map_mul, j.commutes]
      exact Finset.sum_attach s (fun x ↦ algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (c x) * j x)
    · rintro ⟨c, rfl⟩
      exact ⟨∑ x : s, c x • x.1, by simp [f, map_sum, Algebra.smul_def, map_mul, j.commutes]⟩
  rw [hrange]
  exact (isCompact_range hf_cont).isComplete

private lemma evalAt_singleQuatUnit_self {F : Type} [Field F] [NumberField F] (D : QuatAlg F)
    (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)

private lemma evalAt_singleQuatUnit_ne {F : Type} [Field F] [NumberField F] (D : QuatAlg F)
    {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])

/-- For any split place `v` of `D`, `D.diagAtPlace v φ_v (uniformizer v) (uniformizer v)` equals
`D.scalarAdelic (New.locIdele v (New.uniformizer v))`, and `toFractionalIdeal` of
`New.locIdele v (New.uniformizer v)` equals `FractionalIdeal.mk0 F (primeIdeal0 v)`. -/
theorem diagAtPlace_uniformizer_eq_scalarAdelic {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v) =
      D.scalarAdelic (New.locIdele v (New.uniformizer v)) ∧
    IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal (New.locIdele v (New.uniformizer v)) =
      FractionalIdeal.mk0 F (primeIdeal0 v) := by
  refine ⟨?_, ?_⟩
  · have hdiag : (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v] : Matrix (Fin 2) (Fin 2) (New.LocField v)) =
        algebraMap (New.LocField v) (Matrix (Fin 2) (Fin 2) (New.LocField v)) (New.uniformizer v).val := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
    have hφ : ((Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]) :
        (D.atFinPlace v)ˣ) : D.atFinPlace v) = algebraMap (New.LocField v) (D.atFinPlace v) (New.uniformizer v).val := by
      change φ_v.symm (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v] : Matrix (Fin 2) (Fin 2) (New.LocField v)) = _
      rw [hdiag, φ_v.symm.commutes]
    apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · ext1 w; change (1 + New.singleAdele v ((_ : D.atFinPlace v).re - 1) : New.𝔸f F) w = (New.locIdele v (New.uniformizer v) : New.𝔸f F) w
      rw [hφ]; by_cases hw : w = v
      · subst hw; simp
      · simp [hw]
    all_goals ext1 w; change (New.singleAdele v _ : New.𝔸f F) w = 0; rw [hφ]; simp [New.singleAdele]
  · have hu : IsDedekindDomain.FiniteAdeleRing.unitsOfAdicCompletion F v (New.uniformizer v) = New.locIdele v (New.uniformizer v) := by
      classical
      apply Units.ext; ext1 w; by_cases hw : w = v
      · subst hw; simp [IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion, New.locIdele]
        erw [RestrictedProduct.mulSingle_eq_same]
      · simp [hw, New.locIdele]
    rw [← hu, IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal_unitsOfAdicCompletion_of_valued_eq_exp_neg_one v (New.v_uniformizer v)]
    exact Units.ext (HeightOneSpectrum.coe_unitOfPrime v F)

/-- From `IsExactQuatLevelK1 D 𝒪 𝔫 φ K`, `K` is maximal compact at every finite place `v` with
`¬ v.asIdeal ∣ 𝔫.1`. -/
theorem isMaximalCompactAt_of_isExactQuatLevelK1 {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {𝔫 : (Ideal (𝓞 F))⁰}
    {φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {K : Subgroup D.QuatAdelic} (hK : IsExactQuatLevelK1 D 𝒪 𝔫 φ K)
    {v : New.FinPlace F} (hv : ¬ v.asIdeal ∣ 𝔫.1) :
    IsMaximalCompactAt D K v (φ v) := by
  have htop : Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 = ⊤ := by
    obtain ⟨x, hx𝔫, hxv⟩ := IsConcreteLE.not_le_iff_exists.mp (fun hle ↦ hv (Ideal.dvd_iff_le.mpr hle))
    have hval : Valued.v (algebraMap F (New.LocField v) (x : F)) = 1 := New.v_algebraMap_eq_one hxv
    have hinv : (algebraMap F (New.LocField v) (x : F))⁻¹ ∈ New.LocInt v := by
      rw [New.mem_LocInt, map_inv₀, hval, inv_one]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx𝔫)
      ⟨⟨algebraMap (𝓞 F) (New.LocInt v) x, ⟨_, hinv⟩,
        Subtype.ext (mul_inv_cancel₀ fun h0 ↦ by simp [h0] at hval),
        Subtype.ext (inv_mul_cancel₀ fun h0 ↦ by simp [h0] at hval)⟩, rfl⟩
  refine ⟨fun g ↦ ?_, fun k hk ↦ (let ⟨_, hw⟩ := (hK.2.2 k).mp hk; ⟨(hw v).choose, (hw v).choose_spec.1⟩)⟩
  let x := Units.map (φ v).symm.toMonoidHom
    (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) g)
  have h_ev : ∀ w : New.FinPlace F,
      ((D.evalAt w (D.singleQuatUnit v x) : (D.atFinPlace w)ˣ) : D.atFinPlace w) ∈ D.localOrder 𝒪 w ∧
      ((D.evalAt w (D.singleQuatUnit v x)⁻¹ : (D.atFinPlace w)ˣ) : D.atFinPlace w) ∈ D.localOrder 𝒪 w := by
    intro w; by_cases hw : w = v
    · subst hw; rw [evalAt_singleQuatUnit_self, ← map_inv, evalAt_singleQuatUnit_self]
      refine ⟨(hK.2.1 w _).mpr ⟨g.val, by ext i j; simp [x], by rw [htop]; trivial⟩,
        (hK.2.1 w _).mpr ⟨(g⁻¹ : GL (Fin 2) (New.LocInt w)).val, ?_, by rw [htop]; trivial⟩⟩
      have hxinv : φ w (x⁻¹ : (D.atFinPlace w)ˣ).val =
          (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) g⁻¹).val := by
        simp [x, ← map_inv]
      rw [hxinv]; rfl
    · rw [evalAt_singleQuatUnit_ne D hw, ← map_inv, evalAt_singleQuatUnit_ne D hw]
      exact ⟨Subring.one_mem _, Subring.one_mem _⟩
  refine (hK.2.2 _).mpr ⟨h_ev, fun w ↦ ?_⟩
  by_cases hw : w = v
  · subst hw; refine ⟨g, ?_, by rw [htop]; trivial, by rw [htop]; trivial⟩
    rw [evalAt_singleQuatUnit_self]; ext i j; simp
  · refine ⟨1, ?_, by simp, by simp⟩; rw [evalAt_singleQuatUnit_ne D hw, map_one, map_one]

/-- **General 2D `IsApproximatingMonoid` trace limit**: given an approximating monoid `(s, c, N)`
over `PadicAlgCl ℓ` containing `Set.range j` traces/determinants of continuous 2D representations
`r i` unramified off `S ∪ {ℓ}`, produces a continuous trace-nondegenerate `R : New.GalRep ℓ F (Fin 2)`
unramified off `S ∪ {ℓ}` with exact `trace` and `det` at geometric Frobenius. -/
theorem exists_rep_of_isApproximatingMonoid_fin2 {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ))}
    (h_apx : New.IsApproximatingMonoid s c N)
    {S : Finset (New.FinPlace F)}
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.GalRep ℓ F (Fin 2)}
    (hr_cont : ∀ i, Continuous (r i))
    {a_O d_O : New.FinPlace F → O'}
    {a_i d_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.FinPlace F → PadicAlgCl ℓ}
    (hr_good : ∀ i, ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, r i g = 1) ∧
        (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = a_i i v ∧
          (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = d_i i v))
    (ha_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
      (j (a_O v), fun i ↦ a_i i v) ∈ N)
    (hd_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
      (j (d_O v), fun i ↦ d_i i v) ∈ N) :
    ∃ R : New.GalRep ℓ F (Fin 2),
      Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧
          (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a_O v) ∧
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d_O v)) := by
  classical
  have hmost : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F, p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal :=
    New.eventually_mostFrobenii (p := fun w ↦ w ∉ S ∧ (ℓ : 𝓞 F) ∉ w.asIdeal)
      (Filter.inter_mem S.finite_toSet.compl_mem_cofinite (New.finite_natCast_mem ℓ).compl_mem_cofinite) fun _ ↦ id
  let d (p : New.FrobeniusDatum F) : N := if h : p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal
    then ⟨(j (a_O p.place), fun i ↦ a_i i p.place), ha_mem p.place h.1 h.2⟩ else 1
  let ℱ (g : Gal(New.Ω/F)) : Filter N := (New.mostFrobeniiAt F g).map d
  have hmem (g : Gal(New.Ω/F)) : ∀ᶠ q : N in ℱ g, q.val.fst ∈ Set.range j := by
    rw [Filter.eventually_map]
    filter_upwards [Filter.mem_inf_of_left hmost] with p hp using ⟨a_O p.place, by simp [d, hp]⟩
  have htr_cont (i) : Continuous fun g : Gal(New.Ω/F) ↦ (r i g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace := by
    simp only [Matrix.trace, Matrix.diag]; fun_prop
  have htend (g i) : (ℱ g).Tendsto (fun q : N ↦ q.val.snd i) (nhds (r i g).val.trace) := by
    rw [Filter.tendsto_map'_iff]
    refine (New.tendsto_mostFrobeniiAt _ (htr_cont i)).congr' ?_
    filter_upwards [Filter.mem_inf_of_left hmost] with p hp
    simp [d, hp, ((hr_good i p.place hp.1 hp.2 p.valuationSubring p.isPlaceOver).2 p.frob p.isFrob_inv).1]
  obtain ⟨R, hR_cont, hR_nd, hR_mem⟩ := New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace
    h_apx ℱ (isComplete_range_padicAlgHom j) hmem hr_cont htend
  have h_eq_of_snd : ∀ {a b : PadicAlgCl ℓ} {f : _ → PadicAlgCl ℓ}, (a, f) ∈ N → (b, f) ∈ N → a = b :=
    fun ha hb ↦ tendsto_nhds_unique (h_apx.tendstoUniformly.tendsto_at ⟨_, ha⟩) (h_apx.tendstoUniformly.tendsto_at ⟨_, hb⟩)
  refine ⟨R, hR_cont, hR_nd, fun v hvS hvℓ A hA ↦ ⟨fun g hg ↦ ?_, fun σ hσ ↦ ?_⟩⟩
  · have htr_eq (h : Gal(New.Ω/F)) : (R (g * h)).val.trace = (R h).val.trace := by
      have hsnd : (fun i ↦ (r i (g * h)).val.trace) = fun i ↦ (r i h).val.trace :=
        _root_.funext fun i ↦ by rw [map_mul, (hr_good i v hvS hvℓ A hA).1 g hg, one_mul]
      exact h_eq_of_snd (hR_mem (g * h)) (hsnd ▸ hR_mem h)
    exact Units.ext (sub_eq_zero.mp (hR_nd _
      (Submodule.sub_mem _ (Submodule.subset_span ⟨g, rfl⟩) (Submodule.subset_span ⟨1, by simp⟩)) fun h ↦ by
        rw [Matrix.sub_mul, Units.val_one, Matrix.one_mul, Matrix.trace_sub, ← Units.val_mul, ← map_mul, htr_eq h, sub_self]))
  · have hg_i (i) := (hr_good i v hvS hvℓ A hA).2 σ hσ
    have hsnd : (fun i ↦ (r i σ).val.trace) = fun i ↦ a_i i v := _root_.funext fun i ↦ (hg_i i).1
    refine ⟨h_eq_of_snd (hR_mem σ) (hsnd ▸ ha_mem v hvS hvℓ), ?_⟩
    have h_det_id (M : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) : 2 * M.det = M.trace ^ 2 - (M ^ 2).trace := by
      rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two, sq, sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]; ring
    let B : MvPolynomial (Fin 2) (PadicAlgCl ℓ) := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
    let pts : Unit → Fin 2 → N := fun _ k ↦ if k = 0 then ⟨_, hR_mem σ⟩ else ⟨_, hR_mem (σ ^ 2)⟩
    have h_lim1 : Filter.Tendsto (fun η : Set.Ioi (0 : ℝ) ↦ ∑ i : Fin (s η), c η i * B.eval fun k ↦ (pts () k).val.snd ⟨η, i⟩)
        Filter.atBot (nhds (2 * (R σ).val.det)) := by
      convert (h_apx.tendstoUniformly_eval B pts).tendsto_at () using 2; simp [B, pts, h_det_id, map_pow, Units.val_pow_eq_pow_val]
    have h_lim2 : Filter.Tendsto (fun η : Set.Ioi (0 : ℝ) ↦ ∑ i : Fin (s η), c η i * B.eval fun k ↦ (pts () k).val.snd ⟨η, i⟩)
        Filter.atBot (nhds (2 * j (d_O v))) := by
      have h_sum_eq (η : Set.Ioi (0 : ℝ)) : (∑ i : Fin (s η), c η i * B.eval fun k ↦ (pts () k).val.snd ⟨η, i⟩) =
          2 * ∑ i : Fin (s η), c η i * (⟨_, hd_mem v hvS hvℓ⟩ : N).val.snd ⟨η, i⟩ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h_eval : B.eval (fun k ↦ (pts () k).val.snd ⟨η, i⟩) = 2 * d_i ⟨η, i⟩ v := by
          simp only [B, pts, map_sub, map_pow, MvPolynomial.eval_X, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
          rw [Units.val_pow_eq_pow_val, ← h_det_id, (hg_i ⟨η, i⟩).2]
        rw [h_eval]; dsimp; ring
      simp_rw [h_sum_eq]; exact (h_apx.tendstoUniformly.tendsto_at ⟨_, hd_mem v hvS hvℓ⟩).const_mul 2
    exact mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique h_lim1 h_lim2)

/-- **Even degree with ≥ 2 distinct places `u ≠ v₀` above `ℓ`**: constructs a geometric-Frobenius
`R_geom : New.GalRep ℓ F (Fin 2)` from `QuaternionJLProp` + `CarayolShimuraProp`. -/
theorem exists_geom_rep_even_two_places (hJL : QuaternionJLProp) (hCar : CarayolShimuraProp)
    {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {u v₀ : New.FinPlace F} (hu : (ℓ : 𝓞 F) ∈ u.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (huv : u ≠ v₀)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (h𝔫 : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι)
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F}
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ)) (hf0 : f ≠ 0)
    {a α : HeightOneSpectrum (𝓞 F) → O'}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hαu : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) :
    ∃ R : New.GalRep ℓ F (Fin 2),
      Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧
          (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))) := by
  classical
  let d_O : New.FinPlace F → O' :=
    fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)
  obtain ⟨ιp, hιp⟩ := exists_padicIso_for_fixed_algHom j hι
    ((Set.countable_range a).union (Set.countable_range d_O))
  let : New.PadicIso ℓ := ιp
  obtain ⟨D_inf, 𝒪_inf, φ_inf, K_inf, f_D, hD_def, -, hK_exact, hK_open, hfD_mem, hfD_ne,
    hfD_T, -, hfD_Z⟩ := hJL.shimizu_bergman_jl_even ℓ F hdeg heven k hk_odd hk3 𝔫 h𝔫 O' ι hι ψ f
      hf hf0 a α ha hα hαu
  let S : Finset (New.FinPlace F) := (idealDivisors 𝔫).biUnion fun 𝔯 ↦
    if h : 𝔯.1.IsPrime then {⟨𝔯.1, h, by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔯.2⟩} else ∅
  have hv_S (v : New.FinPlace F) : v ∉ S ↔ ¬ v.asIdeal ∣ 𝔫.1 := not_congr ⟨fun hv ↦ by
    obtain ⟨𝔯, h𝔯, hvr⟩ := Finset.mem_biUnion.mp hv
    split_ifs at hvr with hp
    · rw [Finset.mem_singleton.mp hvr]; exact mem_idealDivisors_iff.mp h𝔯
    · simp at hvr,
    fun hv ↦ Finset.mem_biUnion.mpr ⟨primeIdeal0 v, mem_idealDivisors_iff.mpr hv, by simp [v.isPrime]⟩⟩
  have hAu := New.FinPlace.isPlaceOver_placeOver u
  obtain ⟨e, he⟩ := New.exists_comap_intQpBar_eq (p := ℓ) (hAu.valuation_natCast_lt_one_iff.mpr hu)
  let σℂ : F →+* ℂ := New.ιℓ.symm.toRingHom.comp (e.comp (algebraMap F New.Ω))
  let τ₀ : InfinitePlace F := InfinitePlace.mk σℂ
  have hτ₀_u : New.inducedPrime (p := ℓ) τ₀.embedding = u := by
    have hcomp : New.ιℓ.toRingHom.comp τ₀.embedding = e.comp (algebraMap F New.Ω) := by
      rw [InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.mp (NumberField.IsTotallyReal.isReal τ₀))]
      ext x; simp [σℂ]
    exact (show New.IsPlaceOver (New.placeOver u) (New.inducedPrime (p := ℓ) τ₀.embedding) by
      rw [New.inducedPrime, hcomp, ← he]; exact New.isPlaceOver_placeOfEmb (p := ℓ) (j := e)).unique hAu
  let a_T : New.FinPlace F → ℂ := fun v ↦ ι (a v)
  let a_S : New.FinPlace F → ℂ := fun v ↦ ι (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 2))
  have ha_S_eq : ∀ w : New.FinPlace F, ¬ w.asIdeal ∣ 𝔫.1 →
      quatRightTranslate (D_inf.diagAtPlace w (φ_inf w) (New.uniformizer w) (New.uniformizer w)) f_D = a_S w • f_D := by
    intro w hw; obtain ⟨hdiag, hfrac⟩ := diagAtPlace_uniformizer_eq_scalarAdelic D_inf w (φ_inf w); rw [hdiag]
    convert hfD_Z (primeIdeal0 w) (New.locIdele w (New.uniformizer w))
      (fun v hv hvw ↦ hw (((w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.dvd_iff_le.mp hvw)).symm) ▸ hv))
      hfrac (fun v hv ↦ New.locIdele_apply_of_ne (fun (h : v = w) ↦ hw (h ▸ hv)) _) using 2
    simp [a_S, map_mul, map_pow, map_natCast]
  obtain ⟨D_v₀, hsplit₀, φ_indef, s, c, N, w_i, 𝒪_i, K_i, f_i, a_T_i, a_S_i,
    hD_indef, hD_ram, h_apx, h_diag, h_i, h_mem_away, -⟩ :=
    hJL.definite_to_indefinite_congruence ℓ F hdeg heven k hk_odd hk3 D_inf hD_def φ_inf 𝒪_inf
      K_inf hK_open hK_exact.1 S (fun w hw ↦ isMaximalCompactAt_of_isExactQuatLevelK1 hK_exact
        ((hv_S w).mp hw)) u v₀ hu hv₀ huv τ₀ hτ₀_u f_D hfD_mem hfD_ne a_T a_S
        (fun w hw ↦ hfD_T w ((hv_S w).mp hw)) (fun w hw ↦ ha_S_eq w ((hv_S w).mp hw))
  have hsplit_ne : ∀ w : New.FinPlace F, D_v₀.IsSplitAtFinPlace w → w ≠ v₀ := fun w hw hweq ↦
    (show w ∈ D_v₀.ramFinPlaces from hweq ▸ hD_ram ▸ Set.mem_singleton v₀) hw
  let φ' : ∀ w : New.FinPlace F, D_v₀.IsSplitAtFinPlace w →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w hw ↦ φ_indef w (hsplit_ne w hw)
  have hr_ex (i) : ∃ r : New.GalRep ℓ F (Fin 2), Continuous r ∧
      ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, r g = 1) ∧
        (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (r σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (a_T_i i v) ∧
          (r σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((v.q : ℂ) * a_S_i i v)) := by
    obtain ⟨hk_i, hdet_i, -, hKopen_i, hKle_i, hmax_i, hf_i, hf0_i, hT_i, hS_i⟩ := h_i i
    obtain ⟨r, hr_cont, -, hr_away, -⟩ := hCar ℓ F hdeg D_v₀ τ₀ hsplit₀ hD_indef
      (Or.inr ⟨v₀, hv₀, hD_ram⟩) φ' k (by omega) (w_i i) hk_i hdet_i (𝒪_i i) (K_i i)
      hKopen_i hKle_i S (fun v hv hvS ↦ hmax_i v (hsplit_ne v hv) hvS) (f_i i) hf_i hf0_i
      (a_T_i i) (a_S_i i) (fun v hv hvS ↦ hT_i v (hsplit_ne v hv) hvS)
      (fun v hv hvS z ↦ hS_i v (hsplit_ne v hv) hvS z)
    refine ⟨r, hr_cont, fun v hvS hvℓ A hA ↦ hr_away v (by
      by_contra hns; have : v ∈ D_v₀.ramFinPlaces := hns; rw [hD_ram, Set.mem_singleton_iff] at this
      exact hvℓ (this ▸ hv₀)) hvS hvℓ A hA⟩
  choose r hr_cont hr_good using hr_ex
  have ha_mem : ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal → (j (a v), fun i ↦ New.ιℓ (a_T_i i v)) ∈ N :=
    fun v hvS hvℓ ↦ by change (j (a v), _) ∈ N; rw [← hιp (a v) (Or.inl ⟨v, rfl⟩)]; exact (h_mem_away v hvS hvℓ).1
  have hd_mem : ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal → (j (d_O v), fun i ↦ New.ιℓ ((v.q : ℂ) * a_S_i i v)) ∈ N :=
    fun v hvS hvℓ ↦ by
      have hq : ‖(v.q : PadicAlgCl ℓ)‖ ≤ 1 := by
        simpa using New.norm_le_one_of_isIntegral (Int.castRingHom (PadicAlgCl ℓ)) (isIntegral_natCast v.q)
      have h_eq : (v.q : ℂ) * a_S v = ι (d_O v) := by
        simp only [a_S, d_O, map_mul, map_pow, map_natCast, New.FinPlace.q]; rw [mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
      have hmul := N.mul_mem (h_diag (v.q : PadicAlgCl ℓ) hq) (h_mem_away v hvS hvℓ).2
      have hfst : (v.q : PadicAlgCl ℓ) * New.ιℓ (a_S v) = j (d_O v) := by
        rw [← map_natCast New.ιℓ v.q, ← map_mul, h_eq]; exact hιp (d_O v) (Or.inr ⟨v, rfl⟩)
      have hsnd : (fun _ ↦ (v.q : PadicAlgCl ℓ)) * (fun i ↦ New.ιℓ (a_S_i i v)) = fun i ↦ New.ιℓ ((v.q : ℂ) * a_S_i i v) :=
        _root_.funext fun i ↦ by rw [Pi.mul_apply, ← map_natCast New.ιℓ v.q, ← map_mul]
      rwa [Prod.mk_mul_mk, hfst, hsnd] at hmul
  obtain ⟨R, hR_cont, hR_nd, hR_good⟩ := exists_rep_of_isApproximatingMonoid_fin2 j h_apx hr_cont hr_good ha_mem hd_mem
  exact ⟨R, hR_cont, hR_nd, fun v hv hvℓ A hA ↦ hR_good v ((hv_S v).mpr hv) hvℓ A hA⟩

end LimitHelpers

end Lib.HilbertGalois.Carayol
