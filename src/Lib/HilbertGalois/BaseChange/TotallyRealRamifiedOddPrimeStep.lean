module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Grunwald
import Lib.HilbertGalois.BaseChange.TotallyRealOddPrimeHelpers
import Lib.HilbertGalois.BaseChange.TotallyRealRamifiedHelpers
import Lib.HilbertGalois.BaseChange.TotallyRealStepHelpers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Odd prime `p` totally real cyclic step with extra ramified prime

Proves `exists_totallyReal_ramified_odd_prime_step`: constructs a totally real cyclic degree-`p`
extension `L / F` satisfying the local norm condition at `v`, complete splitting on
`(S ∪ S_avoid) \ {v}`, and ramification at an auxiliary prime `r₀ ∉ S ∪ S_avoid`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped NumberField nonZeroDivisors Pointwise Classical Polynomial

namespace Lib.HilbertGalois.BaseChange

section TotallyRealRamifiedOddPrime

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma exists_local_unif_proj_eval {K : Type} [Field K] [NumberField K] (r₀ : New.FinPlace K) :
    ∃ proj : (New.LocField r₀)ˣ →* (New.LocInt r₀)ˣ,
      ∀ u : (New.LocInt r₀)ˣ, proj (Units.map (New.LocInt r₀).subtype.toMonoidHom u) = u := by
  let x := New.uniformizer r₀
  have hx : Valued.v x.val = WithZero.exp (-1) := New.v_uniformizer r₀
  have hv_unit (g : (New.LocField r₀)ˣ) : Valued.v (g * x ^ WithZero.log (Valued.v g.val)).val = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hx]
    have hg0 : Valued.v g.val ≠ 0 := by simp
    conv_lhs => lhs; rw [← WithZero.exp_log hg0]
    rw [← WithZero.exp_zsmul, ← WithZero.exp_add]; simp
  let proj : (New.LocField r₀)ˣ →* (New.LocInt r₀)ˣ :=
    { toFun := fun g ↦
        let u : (New.LocField r₀)ˣ := g * x ^ WithZero.log (Valued.v g.val)
        ⟨⟨u.val, New.mem_LocInt.mpr (hv_unit g).le⟩,
         ⟨u⁻¹.val, New.mem_LocInt.mpr (by rw [Units.val_inv_eq_inv_val, map_inv₀, hv_unit g, inv_one])⟩,
         Subtype.ext (congrArg Units.val (mul_inv_cancel u)),
         Subtype.ext (congrArg Units.val (inv_mul_cancel u))⟩
      map_one' := by apply Units.ext; apply Subtype.ext; simp
      map_mul' := fun a b ↦ by
        apply Units.ext; apply Subtype.ext
        change (a * b * x ^ WithZero.log (Valued.v (a * b).val)).val =
          (a * x ^ WithZero.log (Valued.v a.val)).val * (b * x ^ WithZero.log (Valued.v b.val)).val
        rw [Units.val_mul (a := a) (b := b), map_mul, WithZero.log_mul (by simp) (by simp), zpow_add]
        simp only [Units.val_mul]; ring }
  refine ⟨proj, fun u ↦ ?_⟩
  have hu1 : Valued.v (Units.map (New.LocInt r₀).subtype.toMonoidHom u).val = 1 := by
    refine le_antisymm (New.mem_LocInt.mp u.val.prop) (not_lt.mp fun hlt ↦ ?_)
    have hmul : (u.val : New.LocField r₀) * ((u⁻¹).val : New.LocField r₀) = 1 :=
      congrArg Subtype.val (congrArg Units.val (mul_inv_cancel u))
    have hlt1 : Valued.v (1 : New.LocField r₀) < 1 := by
      rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt (New.mem_LocInt.mp (u⁻¹).val.prop)
    simp at hlt1
  apply Units.ext; apply Subtype.ext
  change ((Units.map (New.LocInt r₀).subtype.toMonoidHom u) *
    x ^ WithZero.log (Valued.v (Units.map (New.LocInt r₀).subtype.toMonoidHom u).val)).val =
    (u.val : New.LocField r₀)
  rw [hu1, WithZero.log_one, zpow_zero, mul_one]; rfl

/-- **Odd prime `p` totally real cyclic step with auxiliary ramification at `r₀ ∉ S ∪ S_avoid`**. -/
theorem exists_totallyReal_ramified_odd_prime_step (v : New.FinPlace F)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (H : Subgroup (New.LocField v)ˣ) (hH_open : IsOpen (H : Set (New.LocField v)ˣ))
    (hH_idx : H.index = p) (hxH : x ∈ H)
    (hH_ram : ∃ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∉ H)
    (S S_avoid : Finset (New.FinPlace F)) (hvS : v ∈ S) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : NumberField.IsTotallyReal L)
      (_ : Algebra F L) (_ : Algebra L New.Ω) (_ : IsScalarTower F L New.Ω)
      (_ : IsGalois F L) (σ : L ≃ₐ[F] L) (w_v : New.FinPlace L) (hw_v : w_v.below F = v)
      (r₀ : New.FinPlace F) (A₀ : New.ClosurePlace),
      Module.finrank F L = p ∧ orderOf σ = p ∧ w_v.q = v.q ∧
      (∀ w : New.FinPlace L, w.below F = v → w = w_v) ∧ (localNormAt hw_v).range = H ∧
      r₀ ∉ S ∧ r₀ ∉ S_avoid ∧ r₀.q.Prime ∧ New.IsPlaceOver A₀ r₀ ∧
      (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range.IsOpen ∧
      (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range.Normal ∧
      (∀ u : New.FinPlace F, u ∈ S ∨ u ∈ S_avoid → u ≠ v →
        (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
        (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)) ∧
      (∀ u : New.FinPlace F, u ∈ S ∨ u ∈ S_avoid → u ≠ v → ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
        New.decompGroup Gal(New.Ω/F) A ≤
          (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range) ∧
      (∀ Hgal : Subgroup Gal(New.Ω/F),
        (New.inertiaGroup Gal(New.Ω/F) A₀ : Set Gal(New.Ω/F)) ⊆ Hgal →
        ∀ g : Gal(New.Ω/F), ∃ h ∈ Hgal,
          g * h ∈ (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range) := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have _ := hp2; have _ := hH_open
  obtain ⟨r₀, hr₀_not, hr₀_pr, hr₀_dvd, -, -⟩ := exists_prime_place_mod_one hp (S ∪ S_avoid)
  have hr₀_v : r₀ ≠ v := fun h ↦ hr₀_not (Finset.mem_union_left _ (h ▸ hvS))
  let S' : Finset (New.FinPlace F) := insert r₀ (S ∪ S_avoid)
  let S2 (u : New.FinPlace F) : Subgroup (New.LocField u)ˣ := (powMonoidHom 2).range
  let U (u : S') : Set (New.LocField u.1) := Neg.neg '' (Units.val '' (S2 u.1 : Set _))
  obtain ⟨d, hd_pos, hd_mem⟩ := exists_isTotallyPositive_approx S' U (fun u ↦ (Homeomorph.neg _).isOpenMap _ <|
    Units.isOpenEmbedding_val.isOpenMap _ <| New.isOpen_of_forall_pow_mem two_ne_zero fun y ↦ ⟨y, rfl⟩) fun u ↦ ⟨-1, 1, ⟨1, ⟨1, map_one _⟩, rfl⟩, rfl⟩
  have hd_sq (u) (hu : u ∈ S') : ∃ y : (New.LocField u)ˣ, algebraMap F (New.LocField u) (-d) = y.val ^ 2 := by
    obtain ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, hy⟩ := hd_mem u hu; exact ⟨y, by rw [map_neg, ← hy, neg_neg]; rfl⟩
  let α : New.Ω := (IsAlgClosed.exists_pow_nat_eq (algebraMap F New.Ω (-d)) two_pos).choose
  have hα : α ^ 2 = algebraMap F New.Ω (-d) := (IsAlgClosed.exists_pow_nat_eq _ two_pos).choose_spec
  let E : IntermediateField F New.Ω := IntermediateField.adjoin F {α}
  have hint : IsIntegral F α := .of_pow two_pos (by rw [hα]; exact isIntegral_algebraMap)
  have : Module.Finite F E := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField E := NumberField.of_module_finite F E
  have h_irred : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-d)) := irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ by
    obtain ⟨φ₀⟩ := (inferInstance : Nonempty (F →+* ℂ)); let σ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (InfinitePlace.mk φ₀))
    have hσ := congrArg σ hb; rw [map_pow, map_neg] at hσ; linarith [sq_nonneg (σ b), hd_pos σ]
  have h_fin_FE : Module.finrank F E = 2 := by
    rw [IntermediateField.adjoin.finrank hint, (minpoly.eq_of_irreducible_of_monic h_irred (by simp [hα]) (by monicity!)).symm, Polynomial.natDegree_X_pow_sub_C]
  let αE : E := ⟨α, IntermediateField.subset_adjoin F {α} rfl⟩; have hαE : αE ^ 2 = algebraMap F E (-d) := Subtype.ext hα
  have : NumberField.IsTotallyComplex E := ⟨fun w ↦ by
    rw [InfinitePlace.isComplex_iff]; intro hw; have hw' : w.IsReal := InfinitePlace.isReal_iff.mpr hw
    have hrealF : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap F E)) := IsTotallyReal.complexEmbedding_isReal _
    have hsq : (InfinitePlace.embedding_of_isReal hw' αE : ℂ) ^ 2 = -(ComplexEmbedding.IsReal.embedding hrealF d : ℂ) := by
      rw [InfinitePlace.embedding_of_isReal_apply, ComplexEmbedding.IsReal.coe_embedding_apply, RingHom.comp_apply,
        ← map_pow, hαE, map_neg, map_neg]
    have hsqR : InfinitePlace.embedding_of_isReal hw' αE ^ 2 = -ComplexEmbedding.IsReal.embedding hrealF d :=
      Complex.ofReal_injective (by simpa using hsq)
    linarith [sq_nonneg (InfinitePlace.embedding_of_isReal hw' αE), hd_pos (ComplexEmbedding.IsReal.embedding hrealF)]⟩
  have : Algebra.IsQuadraticExtension F E := ⟨h_fin_FE⟩; have : NumberField.IsCMField E := NumberField.IsCMField.ofCMExtension F E
  have : IsGalois F E := by
    have hsplit : ((Polynomial.X ^ 2 - Polynomial.C (-d)).map (algebraMap F E)).Splits := by
      have hfac : (Polynomial.X ^ 2 - Polynomial.C (-d)).map (algebraMap F E) =
          (Polynomial.X - Polynomial.C αE) * (Polynomial.X - Polynomial.C (-αE)) := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hαE, map_pow, map_neg]; ring
      rw [hfac]; exact (Polynomial.Splits.X_sub_C αE).mul (Polynomial.Splits.X_sub_C (-αE))
    have htop : Algebra.adjoin F ({αE} : Set E) = ⊤ := top_unique fun ⟨y, hy⟩ _ ↦ by
      have hy' : y ∈ (Algebra.adjoin F ({αE} : Set E)).map E.val := by
        rw [AlgHom.map_adjoin, Set.image_singleton]
        change y ∈ (IntermediateField.adjoin F {α}).toSubalgebra at hy
        rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hy
        simpa [show E.val αE = α from rfl] using hy
      obtain ⟨w, hw, hwy⟩ := Subalgebra.mem_map.mp hy'; exact (show w = ⟨y, hy⟩ from Subtype.ext hwy) ▸ hw
    have : Polynomial.IsSplittingField F E (Polynomial.X ^ 2 - Polynomial.C (-d)) := ⟨hsplit, top_unique fun z _ ↦
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr <| (Polynomial.mem_rootSet_of_ne (Polynomial.monic_X_pow_sub_C (-d) two_ne_zero).ne_zero).mpr (by simp [hαE])))
        (htop ▸ Algebra.mem_top)⟩
    have : Normal F E := Normal.of_isSplittingField (Polynomial.X ^ 2 - Polynomial.C (-d)); exact {}
  have h_star_F (a : F) : star (algebraMap F E a) = algebraMap F E a := (algebraMap E New.Ω).injective (by
    rw [← New.cmConj_algebraMap, ← IsScalarTower.algebraMap_apply, cmConj_algebraMap_totallyReal])
  obtain ⟨v₁, hv₁⟩ := New.FinPlace.comap_surjective (algebraMap F E) v
  obtain ⟨yv, hyv⟩ := hd_sq v (Finset.mem_insert_of_mem (Finset.mem_union_left _ hvS))
  let A₁ : New.ClosurePlace := New.placeOver v₁; have hAv₁ : New.IsPlaceOver A₁ v₁ := v₁.isPlaceOver_placeOver
  have hAv : New.IsPlaceOver A₁ v := hv₁ ▸ hAv₁.isPlaceOver_below
  obtain ⟨hv₁_split, hv₁_surj⟩ := isSplit_and_localNorm_surjective_of_decompGroup_le E h_star_F v₁
    hv₁ hAv (decompGroup_le_of_isSquare (rfl : E = _) hα hyv hAv)
  obtain ⟨r₁, hr₁⟩ := New.FinPlace.comap_surjective (algebraMap F E) r₀
  obtain ⟨yr₀, hyr₀⟩ := hd_sq r₀ (Finset.mem_insert_self _ _)
  let A₀ : New.ClosurePlace := New.placeOver r₁; have hAr₁ : New.IsPlaceOver A₀ r₁ := r₁.isPlaceOver_placeOver
  have hAr₀ : New.IsPlaceOver A₀ r₀ := hr₁ ▸ hAr₁.isPlaceOver_below
  obtain ⟨hr₁_split, hr₁_surj⟩ := isSplit_and_localNorm_surjective_of_decompGroup_le E h_star_F r₁
    hr₁ hAr₀ (decompGroup_le_of_isSquare (rfl : E = _) hα hyr₀ hAr₀)
  obtain ⟨χ_v, hχv_ker, hχv_pow⟩ := exists_local_char_ker_eq v p hp H hH_idx
  obtain ⟨ψ₀, hψ₀_surj⟩ := exists_local_unit_char_zmod_surj hp hr₀_dvd
  obtain ⟨proj_r0, hproj_r0⟩ := exists_local_unif_proj_eval r₀
  let χ_r0 : (New.LocField r₀)ˣ →* Multiplicative New.QZ := (New.QZ.ofZMod p).toMultiplicative.comp (ψ₀.comp proj_r0)
  have hχr0_pow (z : (New.LocField r₀)ˣ) : χ_r0 z ^ p = 1 := by
    change Multiplicative.ofAdd (p • New.QZ.ofZMod p (Multiplicative.toAdd (ψ₀ (proj_r0 z)))) = 1
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]; rfl
  let χ₁ : (New.LocField v₁)ˣ →* Multiplicative New.QZ := χ_v.comp (localNormAt hv₁)
  let χr₁ : (New.LocField r₁)ˣ →* Multiplicative New.QZ := χ_r0.comp (localNormAt hr₁)
  let S_E : Set (New.FinPlace E) := New.FinPlace.below F ⁻¹' (S' : Set (New.FinPlace F))
  have hS_E : S_E.Finite := by simpa [S_E] using New.tendsto_place_comap_cofinite (algebraMap F E) S'.finite_toSet.compl_mem_cofinite
  let ψ : (New.𝔸f E)ˣ →* Multiplicative New.QZ := (χ₁.comp (New.ideleAt v₁)) * (χr₁.comp (New.ideleAt r₁))
  have hχ₁_open : IsOpen (χ₁.ker : Set (New.LocField v₁)ˣ) := New.isOpen_of_forall_pow_mem hp.ne_zero fun y ↦ by simp [χ₁, hχv_pow]
  have hχr₁_open : IsOpen (χr₁.ker : Set (New.LocField r₁)ˣ) := New.isOpen_of_forall_pow_mem hp.ne_zero fun y ↦ by simp [χr₁, hχr0_pow]
  let Kψ : Subgroup (New.𝔸f E)ˣ := (χ₁.ker.comap (New.ideleAt v₁)) ⊓ (χr₁.ker.comap (New.ideleAt r₁))
  have hKψ_open : IsOpen (Kψ : Set (New.𝔸f E)ˣ) :=
    (hχ₁_open.preimage (New.continuous_ideleAt v₁)).inter (hχr₁_open.preimage (New.continuous_ideleAt r₁))
  have hψ_open : IsOpen (ψ.ker : Set (New.𝔸f E)ˣ) := Subgroup.isOpen_mono
    (fun y (hy : y ∈ Kψ) ↦ by
      have hy1 : χ₁ (New.ideleAt v₁ y) = 1 := hy.1
      have hy2 : χr₁ (New.ideleAt r₁ y) = 1 := hy.2
      change χ₁ (New.ideleAt v₁ y) * χr₁ (New.ideleAt r₁ y) = 1
      rw [hy1, hy2, mul_one])
    hKψ_open
  obtain ⟨χ, hχ_pow, hχ_grun⟩ := New.grunwald hp hS_E ψ hψ_open fun b ↦ by
    change (χ₁ (New.ideleAt v₁ b) * χr₁ (New.ideleAt r₁ b)) ^ p = 1
    simp only [mul_pow, χ₁, χr₁, MonoidHom.comp_apply, hχv_pow, hχr0_pow, one_mul]
  let ξ := New.QZChar.symmetrize χ
  have hξ_pow : p • ξ = 0 := Subtype.ext (funext fun g ↦ by
    have hχp (k : Gal(New.Ω/E)) : p • χ.val k = 0 := by simpa using congrFun (congrArg Subtype.val hχ_pow) k
    change p • (χ.val g + χ.val (New.conjGal g)) = 0; rw [smul_add, hχp, hχp, add_zero])
  have hξ_symm (g : Gal(New.Ω/E)) : ξ.val (New.conjGal g) = ξ.val g := by
    change χ.val (New.conjGal g) + χ.val (New.conjGal (New.conjGal g)) = χ.val g + χ.val (New.conjGal g); rw [New.conjGal_conjGal, add_comm]
  have h_star_below (w : New.FinPlace E) : (star w).below F = w.below F := IsDedekindDomain.HeightOneSpectrum.ext <| Ideal.ext fun a ↦ by
    change algebraMap (𝓞 F) (𝓞 E) a ∈ (star w).asIdeal ↔ algebraMap (𝓞 F) (𝓞 E) a ∈ w.asIdeal
    rw [New.mem_star_place, show star (algebraMap (𝓞 F) (𝓞 E) a) = algebraMap (𝓞 F) (𝓞 E) a from
      Subtype.ext ((New.coe_star_ringOfIntegers _).trans (h_star_F a))]
  have hξ_at (w : New.FinPlace E) (hw : w ∈ S_E) (y : (New.LocField w)ˣ) :
      New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/E) w y) = ψ (New.locIdele w y) * ψ (New.locIdele (star w) (y.map (New.conjLoc rfl).toMonoidHom)) := by
    rw [← New.artinMap_locIdele, New.QZChar.abelianLift_symmetrize, New.star_locIdele,
      hχ_grun w y (.inl hw), hχ_grun (star w) _ (.inl (by simpa [S_E, h_star_below] using hw))]
  have hne_vr₁ : v₁ ≠ r₁ := fun h ↦ hr₀_v (hr₁.symm.trans (h ▸ hv₁))
  have hne_v_sr₁ : v₁ ≠ star r₁ := fun h ↦ hr₀_v (hr₁.symm.trans ((h_star_below r₁).symm.trans (h ▸ hv₁)))
  have hne_r_sv₁ : r₁ ≠ star v₁ := fun h ↦ hr₀_v (hv₁.symm.trans ((h_star_below v₁).symm.trans (h ▸ hr₁))).symm
  have hξ_v1 (y : (New.LocField v₁)ˣ) : New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/E) v₁ y) = χ₁ y := by
    rw [hξ_at v₁ (show v₁ ∈ S_E by change v₁.comap (algebraMap F E) ∈ (S' : Set (New.FinPlace F)); rw [hv₁]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hvS)) y]
    simp [ψ, New.ideleAt_locIdele, New.ideleAt_locIdele_of_ne hv₁_split.symm,
      New.ideleAt_locIdele_of_ne hne_vr₁.symm, New.ideleAt_locIdele_of_ne hne_r_sv₁]
  have hξ_r1 (y : (New.LocField r₁)ˣ) : New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/E) r₁ y) = χr₁ y := by
    rw [hξ_at r₁ (show r₁ ∈ S_E by change r₁.comap (algebraMap F E) ∈ (S' : Set (New.FinPlace F)); rw [hr₁]; exact Finset.mem_insert_self _ _) y]
    simp [ψ, New.ideleAt_locIdele, New.ideleAt_locIdele_of_ne hr₁_split.symm,
      New.ideleAt_locIdele_of_ne hne_vr₁, New.ideleAt_locIdele_of_ne hne_v_sr₁]
  have hξ_off (w : New.FinPlace E) (hw : w ∈ S_E) (hwv : w.below F ≠ v) (hwr : w.below F ≠ r₀) (y : (New.LocField w)ˣ) :
      New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/E) w y) = 1 := by
    rw [hξ_at w hw y]
    have hne1 : v₁ ≠ w := fun h ↦ hwv (h ▸ hv₁)
    have hne2 : v₁ ≠ star w := fun h ↦ hwv ((h_star_below w).symm.trans (h ▸ hv₁))
    have hne3 : r₁ ≠ w := fun h ↦ hwr (h ▸ hr₁)
    have hne4 : r₁ ≠ star w := fun h ↦ hwr ((h_star_below w).symm.trans (h ▸ hr₁))
    simp [ψ, New.ideleAt_locIdele_of_ne hne1, New.ideleAt_locIdele_of_ne hne2,
      New.ideleAt_locIdele_of_ne hne3, New.ideleAt_locIdele_of_ne hne4]
  obtain ⟨η, hη_pow, hη_ext, hη_conj⟩ := extendSymmQZChar E h_fin_FE ξ hξ_symm p hξ_pow
  have hη_artinAt (z : (New.LocField v)ˣ) : New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) v z) = χ_v z := by
    obtain ⟨y, rfl⟩ := hv₁_surj z; obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/E) A₁ v₁ y)
    have h_norm := (hAv₁.localArtin_localNorm (k := F) (Γ := Gal(New.Ω/E)) (Γ' := Gal(New.Ω/F)) (AlgEquiv.restrictScalarsHom F)
      (1 : New.Ω →+* New.Ω) (fun _ _ ↦ rfl) (IsScalarTower.algebraMap_apply F E New.Ω)).localArtin_localNorm hg.symm
    have hAv_c : New.IsPlaceOver (A₁.comap (1 : New.Ω →+* New.Ω)) v := hv₁ ▸ hAv₁.isPlaceOver_below
    have h1 : New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) v (localNormAt hv₁ y)) = New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/E) v₁ y) := by
      rw [hAv_c.artinAt_eq_of_localArtin_eq (by subst hv₁; exact h_norm), hAv₁.artinAt_eq_of_localArtin_eq hg.symm]
      change Multiplicative.ofAdd (η.val (g.1.restrictScalars F)) = Multiplicative.ofAdd (ξ.val g.1); rw [hη_ext g.1]
    rw [h1, hξ_v1 y]; rfl
  have hη_artinAt_r0 (z : (New.LocField r₀)ˣ) : New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) r₀ z) = χ_r0 z := by
    obtain ⟨y, rfl⟩ := hr₁_surj z; obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/E) A₀ r₁ y)
    have h_norm := (hAr₁.localArtin_localNorm (k := F) (Γ := Gal(New.Ω/E)) (Γ' := Gal(New.Ω/F)) (AlgEquiv.restrictScalarsHom F)
      (1 : New.Ω →+* New.Ω) (fun _ _ ↦ rfl) (IsScalarTower.algebraMap_apply F E New.Ω)).localArtin_localNorm hg.symm
    have hAr_c : New.IsPlaceOver (A₀.comap (1 : New.Ω →+* New.Ω)) r₀ := hr₁ ▸ hAr₁.isPlaceOver_below
    have h1 : New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) r₀ (localNormAt hr₁ y)) = New.QZChar.abelianLift ξ (New.artinAt Gal(New.Ω/E) r₁ y) := by
      rw [hAr_c.artinAt_eq_of_localArtin_eq (by subst hr₁; exact h_norm), hAr₁.artinAt_eq_of_localArtin_eq hg.symm]
      change Multiplicative.ofAdd (η.val (g.1.restrictScalars F)) = Multiplicative.ofAdd (ξ.val g.1); rw [hη_ext g.1]
    rw [h1, hξ_r1 y]; rfl
  have hη_ne : η ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := hH_ram; intro h0
    have h1 : New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) v (Units.map (New.LocInt v).subtype.toMonoidHom u₀)) = 1 := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinAt Gal(New.Ω/F) v (Units.map (New.LocInt v).subtype.toMonoidHom u₀))
      rw [← hg]; change Multiplicative.ofAdd (η.val g) = 1; simp [h0]
    rw [hη_artinAt, ← MonoidHom.mem_ker, hχv_ker] at h1; exact hu₀ h1
  let L : IntermediateField F New.Ω := New.fixedFieldOf (New.QZChar.ker η)
  have : Fact (New.QZChar.ker η).IsOpen := ⟨New.QZChar.isOpen_ker η⟩
  have h_deg : Module.finrank F L = p := by
    have hη_apply (g : Gal(New.Ω/F)) : p • η.val g = 0 := by simpa using congrFun (congrArg Subtype.val hη_pow) g
    have h_dvd : (New.QZChar.ker η).index ∣ p := calc (New.QZChar.ker η).index = Nat.card (New.QZChar.toHom η).range := Subgroup.index_ker _
      _ ∣ Nat.card (New.QZ.ofZMod p).toMultiplicative.range := Subgroup.card_dvd_of_le <| by rintro _ ⟨g, rfl⟩; exact New.QZ.exists_ofZMod (a := η.val g) (by simp [hη_apply])
      _ ∣ Nat.card (Multiplicative (ZMod p)) := Subgroup.card_range_dvd _
      _ = p := Nat.card_zmod p
    have h_ne_one : (New.QZChar.ker η).index ≠ 1 := fun h_one ↦ hη_ne <| Subtype.ext <| funext fun g ↦
      (New.QZChar.mem_ker_iff_val_eq_zero η g).mp ((Subgroup.index_eq_one.mp h_one).ge (Subgroup.mem_top g))
    rw [New.finrank_fixedFieldOf, (hp.dvd_iff_eq h_ne_one).mp h_dvd]
  have h_totallyReal : NumberField.IsTotallyReal L := by
    let M := New.QZChar.stepField χ
    let fLM : L →+* M :=
      { toFun := fun y ↦ ⟨y.1, fun g ↦ y.prop ⟨g.1.restrictScalars F,
          (New.QZChar.mem_ker_iff_val_eq_zero η _).mpr ((hη_ext g.1).trans ((New.QZChar.mem_ker_iff_val_eq_zero ξ g.1).mp g.2))⟩⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let _ : Algebra L M := fLM.toAlgebra; refine ⟨fun w ↦ InfinitePlace.isReal_iff.mpr (RingHom.ext fun y ↦ ?_)⟩
    have h_star_y : star (fLM y) = fLM y := (algebraMap M New.Ω).injective (by rw [← New.cmConj_algebraMap]; exact hη_conj y.1 fun h hh ↦ y.prop ⟨h, hh⟩)
    have h1 := New.map_star_complex (ComplexEmbedding.lift M w.embedding) (fLM y)
    rwa [h_star_y, ← show algebraMap L M y = fLM y from rfl, ComplexEmbedding.lift_algebraMap_apply M w.embedding y, eq_comm] at h1
  have hcard_gal : Nat.card Gal(L/F) = p := by rw [IsGalois.card_aut_eq_finrank, h_deg]
  have : IsCyclic Gal(L/F) := isCyclic_of_prime_card hcard_gal; obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/F))
  have hσ_ord : orderOf σ = p := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers σ = ⊤ from top_unique fun q _ ↦ hσ q, ← hcard_gal]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have h_index_v : (New.QZChar.ker η).relIndex (New.decompGroup Gal(New.Ω/F) A₁) ≠ 1 := fun h_one ↦ by
    obtain ⟨u₀, hu₀⟩ := hH_ram
    have hmem : New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) v (Units.map (New.LocInt v).subtype.toMonoidHom u₀)) ∈ ((New.QZChar.abelianLift η).comp (New.artinAt Gal(New.Ω/F) v)).range := ⟨_, rfl⟩
    rw [hAv.range_abelianLift_comp_artinAt] at hmem; obtain ⟨g, hg, hgeq⟩ := hmem
    have h1 : New.QZChar.toHom η g = 1 := by simp [New.QZChar.toHom_apply, (New.QZChar.mem_ker_iff_val_eq_zero η g).mp (Subgroup.relIndex_eq_one.mp h_one hg)]
    rw [hgeq, hη_artinAt, ← MonoidHom.mem_ker, hχv_ker] at h1; exact hu₀ h1
  have h_count_v : {w : New.FinPlace L | w.below F = v}.ncard = 1 :=
    (Nat.prime_mul_iff.mp (by rwa [hAv.ncard_above_mul_relIndex_eq_finrank (New.QZChar.ker η), h_deg] :
      ({w : New.FinPlace L | w.below F = v}.ncard * (New.QZChar.ker η).relIndex (New.decompGroup Gal(New.Ω/F) A₁)).Prime)).elim (fun ⟨_, h1⟩ ↦ absurd h1 h_index_v) And.right
  obtain ⟨w_v, hw_v, hw_v_uniq⟩ : ∃ w_v : New.FinPlace L, w_v.below F = v ∧ ∀ w : New.FinPlace L, w.below F = v → w = w_v := by
    obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp h_count_v
    exact ⟨w₀, by change w₀ ∈ {w : New.FinPlace L | w.below F = v}; rw [hw₀]; rfl, fun w hw ↦ by change w ∈ {w : New.FinPlace L | w.below F = v} at hw; rwa [hw₀] at hw⟩
  have hA₁w : New.IsPlaceOver A₁ w_v := by obtain ⟨w', hAw', hw'⟩ := hAv.exists_above (L := L); rwa [hw_v_uniq w' hw'] at hAw'
  have h_norm_range : (localNormAt hw_v).range = H := range_localNormAt_eq η hw_v hA₁w hAv H fun z ↦ by rw [hη_artinAt, ← MonoidHom.mem_ker, hχv_ker]
  have h_emb_L := New.isClosedEmbedding_galois_restrict (K := F) (L := L)
    (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)) fun _ _ ↦ rfl
  have h_ker_idx : (New.QZChar.ker η).index = p := (New.finrank_fixedFieldOf (K := F) (New.QZChar.ker η)).symm.trans h_deg
  have h_ker_eq_range : New.QZChar.ker η = (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range := by
    have hle : New.QZChar.ker η ≤ (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range :=
      fun g hg ↦ ⟨{ toRingEquiv := g.toRingEquiv, commutes' := fun y ↦ y.prop ⟨g, hg⟩ }, rfl⟩
    have : (New.QZChar.ker η).FiniteIndex := ⟨h_ker_idx ▸ hp.ne_zero⟩
    exact hle.eq_of_not_lt fun hlt ↦ by have hlt' := Subgroup.index_strictAnti hlt; rw [h_emb_L.2.2, h_deg, h_ker_idx] at hlt'; exact lt_irrefl _ hlt'
  have h_dec_split : ∀ u ∈ S ∪ S_avoid, u ≠ v → ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
      New.decompGroup Gal(New.Ω/F) A ≤ New.QZChar.ker η := fun u hu huv A hAu ↦ by
    have hur : u ≠ r₀ := fun h ↦ hr₀_not (h ▸ hu)
    obtain ⟨u_E, hAu_E, hu_below⟩ := hAu.exists_above (L := E)
    obtain ⟨yu, hyu⟩ := hd_sq u (Finset.mem_insert_of_mem hu)
    intro g hg
    obtain ⟨g_E, rfl⟩ := decompGroup_le_of_isSquare (rfl : E = _) hα hyu hAu hg
    have h_dec_ξ : New.decompGroup Gal(New.Ω/E) A ≤ New.QZChar.ker ξ :=
      (hAu_E.artinAt_trivial_iff_decompGroup_le ξ).mp fun y ↦
        hξ_off u_E (show u_E ∈ S_E by change u_E.below F ∈ (S' : Set (New.FinPlace F)); rw [hu_below]; exact Finset.mem_insert_of_mem hu)
          (by simpa [hu_below] using huv) (by simpa [hu_below] using hur) y
    rw [New.QZChar.mem_ker_iff_val_eq_zero]; change η.val (g_E.restrictScalars F) = 0; rw [hη_ext]
    exact (New.QZChar.mem_ker_iff_val_eq_zero ξ g_E).mp (h_dec_ξ hg)
  have h_in_nle : ¬ New.inertiaGroup Gal(New.Ω/F) A₀ ≤ New.QZChar.ker η := fun hle ↦ by
    obtain ⟨u₀, hu₀⟩ := hψ₀_surj (Multiplicative.ofAdd (1 : ZMod p))
    let ι₀ : (New.LocInt r₀)ˣ →* (New.LocField r₀)ˣ := Units.map (New.LocInt r₀).subtype.toMonoidHom
    have hu₀_val : Valued.v (ι₀ u₀).val = 1 := by
      refine le_antisymm (New.mem_LocInt.mp u₀.val.prop) (not_lt.mp fun hlt ↦ ?_)
      have hmul : (u₀.val : New.LocField r₀) * ((u₀⁻¹).val : New.LocField r₀) = 1 :=
        congrArg Subtype.val (congrArg Units.val (mul_inv_cancel u₀))
      have hlt1 : Valued.v (1 : New.LocField r₀) < 1 := by
        rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt (New.mem_LocInt.mp (u₀⁻¹).val.prop)
      simp at hlt1
    obtain ⟨t, ht_in, ht_art⟩ := hAr₀.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(New.Ω/F)) hu₀_val
    have h1 : New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) r₀ (ι₀ u₀)) = 1 := by
      rw [hAr₀.artinAt_eq_of_localArtin_eq ht_art, New.QZChar.abelianLift_mk,
        (New.QZChar.mem_ker_iff_val_eq_zero η t.1).mp (hle ht_in)]; rfl
    rw [hη_artinAt_r0] at h1
    change Multiplicative.ofAdd (New.QZ.ofZMod p (Multiplicative.toAdd (ψ₀ (proj_r0 (ι₀ u₀))))) = 1 at h1
    rw [hproj_r0, hu₀, toAdd_ofAdd] at h1
    have h1' : New.QZ.ofZMod p 1 = New.QZ.ofZMod p 0 := by simpa using Multiplicative.ofAdd.injective h1
    exact one_ne_zero (New.QZ.ofZMod_injective h1')
  have h_ker_norm : (New.QZChar.ker η).Normal := inferInstanceAs (New.QZChar.toHom η).ker.Normal
  exact ⟨L, inferInstance, inferInstance, h_totallyReal, inferInstance, inferInstance, inferInstance, inferInstance,
    σ, w_v, hw_v, r₀, A₀, h_deg, hσ_ord, q_eq_of_uniformizer_mem_range hw_v hx (h_norm_range ▸ hxH),
    hw_v_uniq, h_norm_range, fun h ↦ hr₀_not (Finset.mem_union_left _ h), fun h ↦ hr₀_not (Finset.mem_union_right _ h),
    hr₀_pr, hAr₀, h_ker_eq_range ▸ New.QZChar.isOpen_ker η, h_ker_eq_range ▸ h_ker_norm,
    fun u hu huv ↦ by
      have hu' : u ∈ S ∪ S_avoid := hu.elim (Finset.mem_union_left _) (Finset.mem_union_right _)
      let Au := New.placeOver u; have hAu : New.IsPlaceOver Au u := u.isPlaceOver_placeOver
      have hdec := h_dec_split u hu' huv Au hAu
      refine ⟨fun w hw ↦ (hAu.q_eq_and_comap_ne_self_of_decompGroup_le hdec w hw).1, ?_⟩
      have h_card_u : {w : New.FinPlace L | w.below F = u}.ncard = p := by
        rw [hAu.ncard_above_eq_finrank_of_decompGroup_le (L := L) hdec, h_deg]
      obtain ⟨w₁, hw₁⟩ := Set.nonempty_of_ncard_ne_zero (h_card_u ▸ hp.ne_zero); by_contra! h_no_two
      have h_sub : {w : New.FinPlace L | w.below F = u} ⊆ {w₁} := fun w₂ hw₂ ↦ by
        by_contra hne; exact h_no_two w₁ w₂ (Ne.symm hne) hw₁ hw₂
      exact absurd (h_card_u ▸ (Set.ncard_le_ncard h_sub (Set.finite_singleton w₁)).trans (by simp)) (not_le_of_gt hp.one_lt),
    fun u hu huv A hAu ↦ h_ker_eq_range ▸ h_dec_split u (hu.elim (Finset.mem_union_left _) (Finset.mem_union_right _)) huv A hAu,
    fun Hgal hIH g ↦ h_ker_eq_range ▸ norm_group_coset_gen_of_prime_index (New.QZChar.ker η) hp h_ker_idx h_in_nle hIH g⟩

end TotallyRealRamifiedOddPrime

end Lib.HilbertGalois.BaseChange
