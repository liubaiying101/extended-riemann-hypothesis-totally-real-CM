module

public import Lib.HilbertGalois.Interface.CarayolShimura
import Lib.ClassField.Global.ArtinMap

/-!
# The Galois group of a quadratic subextension `F₀ / F` inside `Gal(New.Ω/F)`

For a tower `F ⊆ F₀ ⊆ New.Ω` of number fields:
* `quadFixingSubgroup F F₀`: the subgroup of `Gal(New.Ω/F)` fixing `F₀` pointwise, identified with
  `Gal(New.Ω/F₀)` by `quadFixingEquiv`.
* `quadFixingSubgroup_isOpen_normal_cosets`: when `[F₀ : F] = 2` this subgroup is open and normal,
  and any subgroup containing an element that moves `F₀` meets both of its cosets.
* `decompGroup_le_quadFixingSubgroup_of_splits`: when `[F₀ : F] = 2` and a finite place `v` of `F`
  has two distinct places of `F₀` above it, the decomposition group at any place over `v` fixes
  `F₀`.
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

end BaseChangeGluing

end Lib.HilbertGalois.Carayol
