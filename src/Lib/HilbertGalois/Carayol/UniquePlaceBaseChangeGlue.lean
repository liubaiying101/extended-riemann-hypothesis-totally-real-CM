module

public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.ClassField.Global.ArtinMap
import Lib.GaloisRep.Main.OddRank
import Lib.HilbertGalois.Carayol.CarayolMatsushimaTransfer
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Odd-degree realization + even-degree quadratic base-change gluing (`W3c_Existence`, part 2)

Covers all remaining degrees `[F : ℚ] ≥ 2`:
* `exists_geom_rep_odd_degree`: odd `[F : ℚ] ≥ 3` directly from `shimizu_bergman_jl_odd` +
  `CarayolShimuraProp`.
* `exists_geom_rep_even_any`: even `[F : ℚ] ≥ 2` (including unique place `u ∣ ℓ`) via
  `QuaternionJLProp.split_quadratic_baseChange`, `exists_geom_rep_even_two_places`, and
  `New.GaloisRep.exists_attached_of_open_subgroups` (`OddRank.lean:400`).
* `exists_geom_rep_all_degrees`: unified geometric-Frobenius `R_geom : New.GalRep ℓ F (Fin 2)`
  for every totally real `F` with `[F : ℚ] ≥ 2` and every prime `ℓ` (including `ℓ = 2`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix Polynomial
  Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors Matrix

namespace Lib.HilbertGalois.Carayol

/-- The subgroup of `Gal(New.Ω/F)` fixing `F₀` pointwise, for a tower `F / F₀ / New.Ω`. -/
def quadFixingSubgroup (F F₀ : Type) [Field F] [Field F₀] [Algebra F F₀]
    [Algebra F New.Ω] [Algebra F₀ New.Ω] [IsScalarTower F F₀ New.Ω] :
    Subgroup Gal(New.Ω/F) where
  carrier := {g | ∀ x : F₀, g (algebraMap F₀ New.Ω x) = algebraMap F₀ New.Ω x}
  one_mem' _ := rfl
  mul_mem' {g₁ g₂} h₁ h₂ x := by change g₁ (g₂ _) = _; rw [h₂ x, h₁ x]
  inv_mem' {g} hg x := by change g.symm _ = _; exact g.symm_apply_eq.mpr (hg x).symm

/-- Canonical isomorphism `Gal(New.Ω/F₀) ≃* quadFixingSubgroup F F₀`. -/
def quadFixingEquiv (F F₀ : Type) [Field F] [Field F₀] [Algebra F F₀]
    [Algebra F New.Ω] [Algebra F₀ New.Ω] [IsScalarTower F F₀ New.Ω] :
    Gal(New.Ω/F₀) ≃* quadFixingSubgroup F F₀ where
  toFun g := ⟨g.restrictScalars F, fun x ↦ g.commutes x⟩
  invFun g := { toRingEquiv := g.1.toRingEquiv, commutes' := g.2 }
  left_inv g := by ext x; rfl
  right_inv g := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

section BaseChangeGluing

open scoped Pointwise

private lemma isGalois_of_finrank_eq_two {F F₀ : Type} [Field F] [CharZero F]
    [Field F₀] [Algebra F F₀] (h2 : Module.finrank F F₀ = 2) : IsGalois F F₀ := by
  have : FiniteDimensional F F₀ := .of_finrank_pos (by omega)
  refine { to_isSeparable := inferInstance, to_normal := ⟨fun x ↦ ?_⟩ }
  have hx := Algebra.IsIntegral.isIntegral (R := F) x
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show ((minpoly F x).map (algebraMap F F₀)).IsRoot x by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval])
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ Polynomial.map_ne_zero (minpoly.ne_zero hx))
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_sub_C x).of_mul_monic_left (hQ ▸ (minpoly.monic hx).map (algebraMap F F₀))
  have hQ_deg : Q.natDegree ≤ 1 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hQ_ne, Polynomial.natDegree_X_sub_C] at hd
    have : (minpoly F x).natDegree ≤ 2 := by
      rw [← IntermediateField.adjoin.finrank hx, ← h2]; exact Submodule.finrank_le (IntermediateField.adjoin F {x}).toSubmodule
    omega
  rw [Polynomial.splits_iff_exists_multiset]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hQ_deg with h0 | h1
  · have hc : Q.coeff 0 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, h0] using hQ_monic
    refine ⟨{x}, ?_⟩
    rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_one, mul_one, (Polynomial.monic_X_sub_C x).leadingCoeff]; simp
  · obtain ⟨a, _, b, hQb⟩ := Polynomial.natDegree_eq_one.mp h1
    have hc : Q.coeff 1 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, h1] using hQ_monic
    have ha1 : a = 1 := by simpa [← hQb] using hc
    refine ⟨{x, -b}, ?_⟩
    rw [hQ, ← hQb, ha1, map_one, one_mul, ((Polynomial.monic_X_sub_C x).mul (Polynomial.monic_X_add_C b)).leadingCoeff]; simp [sub_eq_add_neg]

private lemma isProGalois_quadFixing (F F₀ : Type) [Field F] [NumberField F] [Field F₀] [NumberField F₀]
    [Algebra F F₀] [Algebra F New.Ω] [Algebra F₀ New.Ω] [IsScalarTower F F₀ New.Ω]
    (hopen : (quadFixingSubgroup F F₀).IsOpen) : New.IsProGalois (quadFixingSubgroup F F₀) F₀ New.Ω :=
  { toIsGaloisGroup := IsGaloisGroup.of_mulEquiv (quadFixingEquiv F F₀).symm fun _ _ ↦ rfl
    toCompactSpace := isCompact_iff_compactSpace.mp ((quadFixingSubgroup F F₀).isClosed_of_isOpen hopen).isCompact
    isOpen_stabilizer := fun x ↦ (New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) x).preimage continuous_subtypeVal }

/-- For a quadratic extension `F₀ / F` inside `New.Ω`, `quadFixingSubgroup F F₀` is open, normal,
of index `2`, and any `s ∈ H` moving some `x : F₀` meets every coset of `quadFixingSubgroup F F₀`. -/
theorem quadFixingSubgroup_isOpen_normal_cosets {F F₀ : Type} [Field F] [NumberField F]
    [Field F₀] [NumberField F₀] [Algebra F F₀] [Algebra F New.Ω] [Algebra F₀ New.Ω]
    [IsScalarTower F F₀ New.Ω] (h2 : Module.finrank F F₀ = 2) :
    (quadFixingSubgroup F F₀).IsOpen ∧
    (quadFixingSubgroup F F₀).Normal ∧
    ∀ {I : Set Gal(New.Ω/F)} (_hs : ∃ s ∈ I, ∃ x : F₀,
        s (algebraMap F₀ New.Ω x) ≠ algebraMap F₀ New.Ω x)
      (H : Subgroup Gal(New.Ω/F)), I ⊆ (H : Set Gal(New.Ω/F)) →
      ∀ g : Gal(New.Ω/F), ∃ h ∈ H, g * h ∈ quadFixingSubgroup F F₀ := by
  let φ := (quadFixingSubgroup F F₀).subtype.comp (quadFixingEquiv F F₀).toMonoidHom
  have hφ_eq : ∀ (g : Gal(New.Ω/F₀)) (x : New.Ω), φ g • x = g • x := fun _ _ ↦ rfl
  have : FiniteDimensional F F₀ := .of_finrank_pos (by omega)
  have hrange : φ.range = quadFixingSubgroup F F₀ := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (quadFixingEquiv F F₀).surjective, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hopen : (quadFixingSubgroup F F₀).IsOpen := hrange ▸ (New.isOpenEmbedding_galois_restrict φ hφ_eq).isOpen_range
  have hidx : (quadFixingSubgroup F F₀).index = 2 := by rw [← hrange, New.index_range_eq_finrank_of_smul_eq_smul φ hφ_eq, h2]
  have : (quadFixingSubgroup F F₀).Normal := Subgroup.normal_of_index_eq_two hidx
  refine ⟨hopen, this, fun ⟨s, hsI, x, hsx⟩ H hIH g ↦ ?_⟩
  by_cases hg : g ∈ quadFixingSubgroup F F₀
  · exact ⟨1, H.one_mem, by simpa using hg⟩
  · refine ⟨s, hIH hsI, ?_⟩
    classical
    have hs_not : s ∉ quadFixingSubgroup F F₀ := fun hs ↦ hsx (hs x)
    have : Finite (Gal(New.Ω/F) ⧸ quadFixingSubgroup F F₀) := (quadFixingSubgroup F F₀).quotient_finite_of_isOpen hopen
    let _ := Fintype.ofFinite (Gal(New.Ω/F) ⧸ quadFixingSubgroup F F₀)
    have hcard : Fintype.card (Gal(New.Ω/F) ⧸ quadFixingSubgroup F F₀) = 2 := Nat.card_eq_fintype_card.symm.trans hidx
    let qg : Gal(New.Ω/F) ⧸ quadFixingSubgroup F F₀ := g; let qs : Gal(New.Ω/F) ⧸ quadFixingSubgroup F F₀ := s⁻¹
    have hqg : qg ≠ 1 := fun h ↦ hg ((QuotientGroup.eq_one_iff _).mp h)
    have heq : qg = qs := by
      by_contra hne
      have h3 : ({1, qg, qs} : Finset (Gal(New.Ω/F) ⧸ quadFixingSubgroup F F₀)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hne
        · simp [qg, qs, hqg.symm, hs_not]
      exact absurd (h3 ▸ Finset.card_le_univ _) (by omega)
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, show (g : Gal(New.Ω/F) ⧸ _) = qs from heq]; simp [qs]

/-- For a quadratic extension `F₀ / F` inside `New.Ω` and a finite place `v` of `F` with two
distinct places above it in `F₀` (all of norm `v.q`), the entire decomposition group at any `A`
over `v` lies inside `quadFixingSubgroup F F₀`. -/
theorem decompGroup_le_quadFixingSubgroup_of_splits {F F₀ : Type} [Field F] [NumberField F]
    [Field F₀] [NumberField F₀] [Algebra F F₀] [Algebra F New.Ω] [Algebra F₀ New.Ω]
    [IsScalarTower F F₀ New.Ω] (h2 : Module.finrank F F₀ = 2)
    {v : New.FinPlace F}
    (hsp : ∃ w₁ w₂ : New.FinPlace F₀, w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) :
    New.decompGroup Gal(New.Ω/F) A ≤ quadFixingSubgroup F F₀ := by
  have hopen := (quadFixingSubgroup_isOpen_normal_cosets (F := F) (F₀ := F₀) h2).1
  have : Fact (quadFixingSubgroup F F₀).IsOpen := ⟨hopen⟩
  have : IsGalois F F₀ := isGalois_of_finrank_eq_two h2
  let _ := isProGalois_quadFixing F F₀ hopen
  have h_ef := hA.ncard_above_mul_relIndex_eq_finrank (quadFixingSubgroup F F₀) (L := F₀); rw [h2] at h_ef
  obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hsp
  have h2_le : 2 ≤ {u : New.FinPlace F₀ | u.below F = v}.ncard := by
    rw [← Set.ncard_pair hne]; exact Set.ncard_le_ncard (Set.pair_subset hw₁ hw₂) (Set.finite_of_ncard_ne_zero fun h0 ↦ by simp [h0] at h_ef)
  have hrel_pos : 0 < (quadFixingSubgroup F F₀).relIndex (New.decompGroup Gal(New.Ω/F) A) := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h_ef
  exact Subgroup.relIndex_eq_one.mp (by nlinarith)

private lemma exists_padicIso_for_eigenform {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} (hι : Function.Injective ι) (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {𝔫 : (Ideal (𝓞 F))⁰} (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ) (a : HeightOneSpectrum (𝓞 F) → O') :
    ∃ ιp : New.PadicIso ℓ, (∀ v : New.FinPlace F, ιp.ιℓ (ι (a v)) = j (a v)) ∧
      (∀ v : New.FinPlace F, ιp.ιℓ (ι (charOnIdeal ψ v.asIdeal)) = j (charOnIdeal ψ v.asIdeal)) := by
  let fg (v : New.FinPlace F) : Finset (𝓞 F) := (IsNoetherian.noetherian v.asIdeal).choose
  have hfg (v : New.FinPlace F) : Submodule.span (𝓞 F) (fg v : Set (𝓞 F)) = v.asIdeal := (IsNoetherian.noetherian v.asIdeal).choose_spec
  have : Countable (New.FinPlace F) :=
    Function.Injective.countable (f := fg) fun v₁ v₂ h ↦ IsDedekindDomain.HeightOneSpectrum.ext (by rw [← hfg v₁, ← hfg v₂, h])
  obtain ⟨ιp, hιp⟩ := exists_padicIso_for_fixed_algHom j hι
    ((Set.countable_range a).union (Set.countable_range (fun v : New.FinPlace F ↦ charOnIdeal ψ v.asIdeal)))
  exact ⟨ιp, fun v ↦ hιp _ (Or.inl ⟨v, rfl⟩), fun v ↦ hιp _ (Or.inr ⟨v, rfl⟩)⟩

/-- **Odd degree `[F : ℚ] ≥ 3`**: constructs a geometric-Frobenius `R_geom : New.GalRep ℓ F (Fin 2)`
directly from `QuaternionJLProp.shimizu_bergman_jl_odd` + `CarayolShimuraProp`. -/
theorem exists_geom_rep_odd_degree (hJL : QuaternionJLProp) (hCar : CarayolShimuraProp)
    {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) (hodd : Odd (Module.finrank ℚ F))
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
  let τ₀ : InfinitePlace F := Classical.arbitrary (InfinitePlace F)
  obtain ⟨ιp, hι_a, hι_ψ⟩ := exists_padicIso_for_eigenform hι j ψ a
  let _ : New.PadicIso ℓ := ιp
  obtain ⟨D, hsplit, 𝒪, φ, K, f_D, hindef, -, hK1, hK_open, hfD_mem, hfD_ne, hT_D, -, h_scal⟩ :=
    hJL.shimizu_bergman_jl_odd ℓ F hdeg hodd τ₀ k hk_odd hk3 𝔫 h𝔫 O' ι hι ψ f hf hf0 a α ha hα hαu
  let S : Finset (New.FinPlace F) := (Ideal.finite_factors (nonZeroDivisors.ne_zero 𝔫.2)).toFinset
  have hS_iff (v : New.FinPlace F) : v ∉ S ↔ ¬ v.asIdeal ∣ 𝔫.1 := by simp [S]
  let a_S : New.FinPlace F → ℂ := fun v ↦ ι (charOnIdeal ψ v.asIdeal) * (v.q : ℂ) ^ (k - 2)
  have ha_S : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v) (New.uniformizer v) (New.uniformizer v)) (f_D z) = a_S v • f_D z := fun v _ hv z ↦ by
    have hndvd := (hS_iff v).mp hv; obtain ⟨hdiag, hfrac⟩ := diagAtPlace_uniformizer_eq_scalarAdelic D v (φ v); rw [hdiag]
    simpa [a_S, New.FinPlace.q, primeIdeal0] using h_scal (primeIdeal0 v) (New.locIdele v (New.uniformizer v))
      (fun w hw hdvd ↦ hndvd ((IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd))) ▸ hw))
      hfrac (fun w hw ↦ by have hwv : w ≠ v := fun h ↦ hndvd (h ▸ hw); simp [New.locIdele, hwv]) z
  obtain ⟨R, hR_cont, hR_nd, hR_away, -⟩ :=
    hCar ℓ F hdeg D τ₀ hsplit hindef (.inl (Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hv ⟨φ v⟩))
      (fun v _ ↦ φ v) k (by omega) (QuatWeight.parallel k) (fun _ ↦ by dsimp [QuatWeight.parallel]; omega)
      (fun _ ↦ by simp [QuatWeight.parallel]) 𝒪 K hK_open hK1.1 S (fun v _ hv ↦ isMaximalCompactAt_of_isExactQuatLevelK1 hK1 ((hS_iff v).mp hv))
      f_D hfD_mem hfD_ne (fun v ↦ ι (a v)) a_S (fun v _ hv ↦ hT_D v ((hS_iff v).mp hv)) ha_S
  refine ⟨R, hR_cont, hR_nd, fun v hndvd hv_ell A hA ↦ ?_⟩
  obtain ⟨h_in, h_frob⟩ := hR_away v ⟨φ v⟩ ((hS_iff v).mpr hndvd) hv_ell A hA
  refine ⟨h_in, fun σ hσ ↦ ?_⟩
  obtain ⟨htr, hdet⟩ := h_frob σ hσ
  refine ⟨htr.trans (hι_a v), hdet.trans ?_⟩
  rw [show (v.q : ℂ) * a_S v = ι (charOnIdeal ψ v.asIdeal) * (v.q : ℂ) ^ (k - 1) from by dsimp [a_S]; rw [mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]]
  simp only [map_mul, map_pow, map_natCast, hι_ψ v, New.FinPlace.q]

/-- **Even degree `[F : ℚ] ≥ 2` (arbitrary splitting of `ℓ`, including unique `u ∣ ℓ`)**: glues
representations from split quadratic base-change fields `F_T / F` (where `ℓ` splits into ≥ 2 places)
via `New.GaloisRep.exists_attached_of_open_subgroups` (`OddRank.lean:400`). -/
theorem exists_geom_rep_even_any (hJL : QuaternionJLProp) (hCar : CarayolShimuraProp)
    {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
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
  have _ := heven
  obtain ⟨ιp, hι_a, hι_ψ⟩ := exists_padicIso_for_eigenform hι j ψ a
  let _ : New.PadicIso ℓ := ιp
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
          (ρ ⟨σ, hm⟩ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
            j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)))) ∧
      ∃ (q₀ : New.FinPlace F) (A₀ : New.ClosurePlace), q₀ ∉ S ∧ (ℓ : 𝓞 F) ∉ q₀.asIdeal ∧ ¬ q₀.asIdeal ∣ 𝔫.1 ∧
        New.IsPlaceOver A₀ q₀ ∧ ∀ H : Subgroup Gal(New.Ω/F),
          (New.inertiaGroup Gal(New.Ω/F) A₀ : Set Gal(New.Ω/F)) ⊆ H → ∀ g : Gal(New.Ω/F), ∃ h ∈ H, g * h ∈ N := by
    obtain ⟨F₀, _, _, _, _, _, _, 𝔫₀, ψ₀, f₀, a₀, α₀, h2₀, hsp₀,
        ⟨q₀, A₀, hq₀_S, hq₀_ell, hq₀_n, hA₀, s₀, hs₀_in, hs₀_move⟩, h𝔫₀, h𝔫₀_ndvd, hf₀_mem, hf₀_ne, ha₀, hα₀, hα₀_eq, ha₀_eq⟩ :=
      hJL.split_quadratic_baseChange ℓ F hdeg k hk_odd hk3 𝔫 h𝔫 O' ι hι ψ f hf hf0 a α ha hα hαu S
    have hdeg₀ : 2 ≤ Module.finrank ℚ F₀ := by rw [← Module.finrank_mul_finrank ℚ F F₀, h2₀]; omega
    have heven₀ : Even (Module.finrank ℚ F₀) := by rw [← Module.finrank_mul_finrank ℚ F F₀, h2₀]; exact even_two.mul_left _
    obtain ⟨u₀, v₀, huv₀, hu₀_b, hv₀_b⟩ := (hsp₀ v_ell (Or.inl hv_ell)).1
    obtain ⟨R₀, hR₀_cont, hR₀_nd, hR₀_good⟩ := exists_geom_rep_even_two_places hJL hCar hdeg₀ heven₀
      (by simpa [← hu₀_b] using hv_ell) (by simpa [← hv₀_b] using hv_ell) huv₀ hk_odd hk3 h𝔫₀ hι j hf₀_mem hf₀_ne ha₀ hα₀
      fun w hw ↦ hα₀_eq w hw ▸ hαu (New.FinPlace.below F w) (by change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hw)
    have hN₀ := quadFixingSubgroup_isOpen_normal_cosets (F := F) (F₀ := F₀) h2₀
    let ρ₀ := R₀.comp (quadFixingEquiv F F₀).symm.toMonoidHom
    have hρ₀_att : New.GaloisRep.Attached P_F ρ₀ (quadFixingSubgroup F F₀).subtype := by
      have : Fact (quadFixingSubgroup F F₀).IsOpen := ⟨hN₀.1⟩; have : IsGalois F F₀ := isGalois_of_finrank_eq_two h2₀
      let _ := isProGalois_quadFixing F F₀ hN₀.1; have : IsClosed (quadFixingSubgroup F F₀ : Set Gal(New.Ω/F)) := (quadFixingSubgroup F F₀).isClosed_of_isOpen hN₀.1
      refine ⟨hR₀_cont.comp (New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl),
        hR₀_nd.comp _ (by rw [MonoidHom.range_eq_top.mpr (quadFixingEquiv F F₀).symm.surjective]; infer_instance),
        hN₀.1.isOpenMap_subtypeVal, fun η hη ↦ ?_⟩
      have h_most : ∀ᶠ y : New.FrobeniusDatum F in New.mostFrobenii F, y.place ∉ S_n ∧ (ℓ : 𝓞 F) ∉ y.place.asIdeal ∧
          New.inertiaGroup Gal(New.Ω/F) y.valuationSubring ≤ quadFixingSubgroup F F₀ :=
        New.eventually_mostFrobenii (S_n.finite_toSet.eventually_cofinite_notMem.and
          ((New.finite_natCast_mem ℓ).eventually_cofinite_notMem.and (New.finite_ramified hN₀.1))) fun y ⟨hS, hℓ, hI⟩ ↦ ⟨hS, hℓ, hI _ y.isPlaceOver⟩
      filter_upwards [h_most] with y ⟨hyS, hyℓ, hyI⟩ x hx i
      have hdec := y.isPlaceOver.decompGroup_le y.isFrob_inv hN₀.1 hyI (hx ▸ (quadFixingSubgroup F F₀).inv_mem x.prop)
      obtain ⟨w, hw, hw_below⟩ := y.isPlaceOver.exists_above (L := F₀)
      have hw_q : w.q = y.place.q := ((y.isPlaceOver.ramification_in_tower (quadFixingSubgroup F F₀) hw).1 hdec).1
      have hw_ndvd : ¬ w.asIdeal ∣ 𝔫₀.1 := h𝔫₀_ndvd w (hw_below ▸ by simpa [S_n] using hyS) (hw_below ▸ hw_q)
      have hw_ell : (ℓ : 𝓞 F₀) ∉ w.asIdeal := fun hmem ↦ hyℓ <| hw_below ▸ by change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hmem
      obtain ⟨htr, hdet⟩ := (hR₀_good w hw_ndvd hw_ell y.valuationSubring hw).2 ((quadFixingEquiv F F₀).symm x)
        (by change New.IsFrob _ _ (x.val)⁻¹; rw [hw_q, show x.val = y.frob from hx]; exact y.isFrob_inv)
      obtain ⟨ha_eq, hψ_eq⟩ := ha₀_eq w hw_ndvd (hw_below ▸ by simpa [S_n] using hyS) (hw_below ▸ hw_q)
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have htr' : (R₀ ((quadFixingEquiv F F₀).symm x) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (ι (a y.place)) := by rw [htr, ha_eq, hw_below, hι_a]
      have hdet' : (R₀ ((quadFixingEquiv F F₀).symm x) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
          New.ιℓ ((y.place.q : ℂ) * (ι (charOnIdeal ψ y.place.asIdeal) * (y.place.q : ℂ) ^ (k - 2))) := by
        rw [hdet, hψ_eq, hw_below, ← New.FinPlace.q, hw_q, show (y.place.q : ℂ) * (ι (charOnIdeal ψ y.place.asIdeal) * (y.place.q : ℂ) ^ (k - 2)) =
          ι (charOnIdeal ψ y.place.asIdeal) * (y.place.q : ℂ) ^ (k - 1) from by rw [mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]]
        simp only [map_mul, map_pow, map_natCast, hι_ψ, New.FinPlace.q]
      change ‖((R₀ ((quadFixingEquiv F F₀).symm x)).val.charpoly - (P_F y.place).map New.ιℓ.toRingHom).coeff i‖ ≤ η
      rw [matrix_fin2_charpoly_eq, htr', hdet']; dsimp [P_F, carayolHeckePolySystem]; rw [carayolHeckePoly_map, carayolHeckePoly]; simp [map_mul, map_natCast]; exact hη.le
    refine ⟨quadFixingSubgroup F F₀, ρ₀, hN₀.1, hN₀.2.1, hρ₀_att,
      fun v hv A hA ↦ decompGroup_le_quadFixingSubgroup_of_splits h2₀ (hsp₀ v (Or.inr hv)).1 hA,
      fun v hv hndvd hv_ell A hA ↦ ?_,
      ⟨q₀, A₀, hq₀_S, hq₀_ell, hq₀_n, hA₀, fun H hIH g ↦ hN₀.2.2 ⟨s₀, hs₀_in, hs₀_move⟩ H hIH g⟩⟩
    obtain ⟨w, hw, hw_below⟩ := hA.exists_above (L := F₀); have hw_q : w.q = v.q := (hsp₀ v (Or.inr hv)).2 w hw_below
    have hw_ndvd : ¬ w.asIdeal ∣ 𝔫₀.1 := h𝔫₀_ndvd w (hw_below ▸ hndvd) (hw_below ▸ hw_q)
    have hw_ell : (ℓ : 𝓞 F₀) ∉ w.asIdeal := fun hmem ↦ hv_ell <| hw_below ▸ by change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hmem
    have hgood := hR₀_good w hw_ndvd hw_ell A hw
    refine ⟨fun g hg hm ↦ by simpa [ρ₀] using hgood.1 ((quadFixingEquiv F F₀).symm ⟨g, hm⟩) hg, fun σ hσ hm ↦ ?_⟩
    obtain ⟨ha_eq, hψ_eq⟩ := ha₀_eq w hw_ndvd (hw_below ▸ hndvd) (hw_below ▸ hw_q)
    obtain ⟨htr, hdet⟩ := hgood.2 ((quadFixingEquiv F F₀).symm ⟨σ, hm⟩) (by change New.IsFrob A w.q σ⁻¹; rwa [hw_q])
    exact ⟨htr.trans (by rw [ha_eq, hw_below]), hdet.trans (by rw [hψ_eq, hw_below]; simp only [New.FinPlace.q, hw_q])⟩
  obtain ⟨N₀, ρ₀, hN₀_open, hN₀_norm, hρ₀, -, -, q₀, A₀, -, hq₀_ell, hq₀_n, hA₀, h_gen⟩ := h_step ∅
  obtain ⟨S_fin, hmem_S, hq₀_S⟩ : ∃ S_fin : ℕ → Finset (New.FinPlace F),
      (∀ T (v : New.FinPlace F), v.q ≤ T → v ∈ S_fin T) ∧ (∀ T, q₀ ∈ S_fin T) := by
    classical
    refine ⟨fun T ↦ ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos T).ne'))).subset
      (show {v : New.FinPlace F | v.q ≤ T} ⊆ {v : New.FinPlace F | v.asIdeal ∣ Ideal.span {(T.factorial : 𝓞 F)}} from fun v hv ↦ by
        obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero (by simp [New.FinPlace.q, Ideal.absNorm_eq_zero_iff, v.ne_bot])) hv
        exact Ideal.dvd_span_singleton.mpr (by rw [hm, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.asIdeal)))).toFinset ∪ {q₀},
      fun T v hv ↦ by simp [hv], fun T ↦ by simp⟩
  choose N ρ hN_open hN_norm hρ hN_dec hN_good _ using fun T : ℕ ↦ h_step (S_fin T)
  obtain ⟨R, hR⟩ := New.GaloisRep.exists_attached_of_open_subgroups hρ₀ hN_open hρ h_gen
    (fun s hs c T ↦ let hs' := New.IsFrob.conj hs c; let hm := hN_dec T q₀ (hq₀_S T) (c • A₀) (hA₀.smul c) hs'.1
      ⟨hm, (hN_good T q₀ (hq₀_S T) hq₀_n hq₀_ell (c • A₀) (hA₀.smul c)).1 _ hs' hm⟩)
    (fun y A s _ hyA hs ↦ ⟨y.q, hN_dec y.q y (hmem_S y.q y le_rfl) A hyA hs.1⟩)
  have hR_top : New.GaloisRep.Attached P_F (R.comp (⊤ : Subgroup Gal(New.Ω/F)).subtype) (⊤ : Subgroup Gal(New.Ω/F)).subtype :=
    ⟨hR.continuous.comp continuous_subtypeVal, hR.isTraceNondeg.comp _ (by rw [Subgroup.range_subtype]; infer_instance),
     (Subgroup.isOpen_mono le_top hN₀_open).isOpenMap_subtypeVal, fun η hη ↦ (hR.eventually_norm_coeff_le hη).mono fun y hy x hx i ↦ hy x.val hx i⟩
  refine ⟨R, hR.continuous, hR.isTraceNondeg, fun v hndvd hv_ell A hA ↦ ?_⟩
  have hdec := hN_dec v.q v (hmem_S v.q v le_rfl) A hA; obtain ⟨Q, hQ⟩ := exists_conj_on_inf_of_attached (hρ v.q) hR_top
  have hconj (g : N v.q) : R g.1 = Q⁻¹ * (ρ v.q) g * Q := Units.ext <| by
    have h1 : ((ρ v.q) g).val * Q.val = Q.val * (R g.1).val := hQ ⟨g.1, g.2, Subgroup.mem_top _⟩
    simpa [Matrix.mul_assoc] using (congrArg (Q.val⁻¹ * ·) h1).symm
  have hgood := hN_good v.q v (hmem_S v.q v le_rfl) hndvd hv_ell A hA
  refine ⟨fun g hg ↦ by rw [hconj ⟨g, hdec hg.1⟩, hgood.1 g hg (hdec hg.1), mul_one, inv_mul_cancel], fun σ hσ ↦ ?_⟩
  have hm : σ ∈ N v.q := inv_mem_iff.mp (hdec hσ.1); obtain ⟨htr, hdet⟩ := hgood.2 σ hσ hm
  rw [show (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = Q.val⁻¹ * (ρ v.q ⟨σ, hm⟩).val * Q.val from by simpa using congrArg Units.val (hconj ⟨σ, hm⟩)]
  exact ⟨by simpa [Matrix.trace_mul_cycle, Q.val_inv] using htr,
    by rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul, hdet]⟩

/-- **Unified geometric-Frobenius realization** for all totally real `F` with `[F : ℚ] ≥ 2` and all
primes `ℓ` (including `ℓ = 2`). -/
theorem exists_geom_rep_all_degrees (hJL : QuaternionJLProp) (hCar : CarayolShimuraProp)
    {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hdeg : 2 ≤ Module.finrank ℚ F)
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
  rcases Nat.even_or_odd (Module.finrank ℚ F) with heven | hodd
  · exact exists_geom_rep_even_any hJL hCar hdeg heven hk_odd hk3 h𝔫 hι j hf hf0 ha hα hαu
  · exact exists_geom_rep_odd_degree hJL hCar hdeg hodd hk_odd hk3 h𝔫 hι j hf hf0 ha hα hαu

end BaseChangeGluing

end Lib.HilbertGalois.Carayol
