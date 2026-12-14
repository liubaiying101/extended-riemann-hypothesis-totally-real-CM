module

public import Lib.ClassField.Places.Ideles
public import Lib.GaloisRep.Main.Defs
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.HilbertGalois.Interface.QuaternionJL
import Lib.HilbertGalois.Glue.GlueDvrHelpers
import Lib.HilbertGalois.Glue.GlueHelpers
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Generic `ℓ`-adic embedding, quaternion level, and trace-limit helpers

Provides:
* `exists_padicAlgHom_of_finite_dvr`, `exists_padicIso_for_fixed_algHom`,
  `isComplete_range_padicAlgHom`: `ℤ_[ℓ]`-DVR embeddings into `PadicAlgCl ℓ` compatible with a
  complex embedding `ι : O' →+* ℂ` and completeness of their range;
* `diagAtPlace_uniformizer_eq_scalarAdelic`, `isMaximalCompactAt_of_isExactQuatLevelK1`:
  adelic uniformizer and maximal-compactness helpers for quaternion algebras;
* `exists_rep_of_isApproximatingMonoid_fin2_on`: constructs a continuous trace-nondegenerate
  2-dimensional `ℓ`-adic Galois representation from a `New.IsApproximatingMonoid` trace limit.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
  Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Glue

section LimitHelpers

/-- Every finite `ℤ_[ℓ]`-DVR `O'` admitting an injective ring homomorphism `ι : O' →+* ℂ`
admits a `ℤ_[ℓ]`-algebra embedding `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`. -/
theorem exists_padicAlgHom_of_finite_dvr {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) :
    Nonempty (O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) := by
  obtain ⟨j, -, -⟩ := exists_padicIso_compatible ι hι Set.countable_empty
  exact ⟨j⟩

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

/-- **General 2D `IsApproximatingMonoid` trace limit on `P`**: given an approximating monoid
`(s, c, N)` over `PadicAlgCl ℓ` containing `Set.range j` traces/determinants of continuous 2D
representations `r i` unramified off `S ∪ {ℓ}` at places satisfying a cofinite/almost-everywhere
predicate `P`, produces a continuous trace-nondegenerate `R : New.GalRep ℓ F (Fin 2)` with exact
`trace` and `det` at geometric Frobenius for every `v ∉ S` away from `ℓ` with `P v`. -/
theorem exists_rep_of_isApproximatingMonoid_fin2_on {ℓ : ℕ} [New.ThePrime ℓ]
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
    {P : New.FinPlace F → Prop}
    (hP : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F, P p.place)
    {a_O d_O : New.FinPlace F → O'}
    {a_i d_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.FinPlace F → PadicAlgCl ℓ}
    (hr_good : ∀ i, ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, r i g = 1) ∧
        (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
          (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = a_i i v ∧
          (r i σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = d_i i v))
    (ha_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → P v →
      (j (a_O v), fun i ↦ a_i i v) ∈ N)
    (hd_mem : ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → P v →
      (j (d_O v), fun i ↦ d_i i v) ∈ N) :
    ∃ R : New.GalRep ℓ F (Fin 2),
      Continuous R ∧ New.IsTraceNondeg R ∧
      ∀ v : New.FinPlace F, v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → P v →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧
          (∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a_O v) ∧
            (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d_O v)) := by
  classical
  have hmost₀ : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F,
      p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal :=
    New.eventually_mostFrobenii (p := fun w ↦ w ∉ S ∧ (ℓ : 𝓞 F) ∉ w.asIdeal)
      (Filter.inter_mem S.finite_toSet.compl_mem_cofinite (New.finite_natCast_mem ℓ).compl_mem_cofinite) fun _ ↦ id
  have hmost : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F,
      p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal ∧ P p.place :=
    (hmost₀.and hP).mono fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  let d (p : New.FrobeniusDatum F) : N := if h : p.place ∉ S ∧ (ℓ : 𝓞 F) ∉ p.place.asIdeal ∧ P p.place
    then ⟨(j (a_O p.place), fun i ↦ a_i i p.place), ha_mem p.place h.1 h.2.1 h.2.2⟩ else 1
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
    simp [d, hp, ((hr_good i p.place hp.1 hp.2.1 p.valuationSubring p.isPlaceOver).2 p.frob p.isFrob_inv).1]
  obtain ⟨R, hR_cont, hR_nd, hR_mem⟩ := New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace
    h_apx ℱ (isComplete_range_padicAlgHom j) hmem hr_cont htend
  have h_eq_of_snd : ∀ {a b : PadicAlgCl ℓ} {f : _ → PadicAlgCl ℓ}, (a, f) ∈ N → (b, f) ∈ N → a = b :=
    fun ha hb ↦ tendsto_nhds_unique (h_apx.tendstoUniformly.tendsto_at ⟨_, ha⟩) (h_apx.tendstoUniformly.tendsto_at ⟨_, hb⟩)
  refine ⟨R, hR_cont, hR_nd, fun v hvS hvℓ hvP A hA ↦ ⟨fun g hg ↦ ?_, fun σ hσ ↦ ?_⟩⟩
  · have htr_eq (h : Gal(New.Ω/F)) : (R (g * h)).val.trace = (R h).val.trace := by
      have hsnd : (fun i ↦ (r i (g * h)).val.trace) = fun i ↦ (r i h).val.trace :=
        _root_.funext fun i ↦ by rw [map_mul, (hr_good i v hvS hvℓ A hA).1 g hg, one_mul]
      exact h_eq_of_snd (hR_mem (g * h)) (hsnd ▸ hR_mem h)
    exact Units.ext (sub_eq_zero.mp (hR_nd _
      (Submodule.sub_mem _ (Submodule.subset_span ⟨g, rfl⟩) (Submodule.subset_span ⟨1, by simp⟩)) fun h ↦ by
        rw [Matrix.sub_mul, Units.val_one, Matrix.one_mul, Matrix.trace_sub, ← Units.val_mul, ← map_mul, htr_eq h, sub_self]))
  · have hg_i (i) := (hr_good i v hvS hvℓ A hA).2 σ hσ
    have hsnd : (fun i ↦ (r i σ).val.trace) = fun i ↦ a_i i v := _root_.funext fun i ↦ (hg_i i).1
    refine ⟨h_eq_of_snd (hR_mem σ) (hsnd ▸ ha_mem v hvS hvℓ hvP), ?_⟩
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
          2 * ∑ i : Fin (s η), c η i * (⟨_, hd_mem v hvS hvℓ hvP⟩ : N).val.snd ⟨η, i⟩ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h_eval : B.eval (fun k ↦ (pts () k).val.snd ⟨η, i⟩) = 2 * d_i ⟨η, i⟩ v := by
          simp only [B, pts, map_sub, map_pow, MvPolynomial.eval_X, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
          rw [Units.val_pow_eq_pow_val, ← h_det_id, (hg_i ⟨η, i⟩).2]
        rw [h_eval]; dsimp; ring
      simp_rw [h_sum_eq]; exact (h_apx.tendstoUniformly.tendsto_at ⟨_, hd_mem v hvS hvℓ hvP⟩).const_mul 2
    exact mul_left_cancel₀ two_ne_zero (tendsto_nhds_unique h_lim1 h_lim2)

end LimitHelpers

end Lib.HilbertGalois.Glue
