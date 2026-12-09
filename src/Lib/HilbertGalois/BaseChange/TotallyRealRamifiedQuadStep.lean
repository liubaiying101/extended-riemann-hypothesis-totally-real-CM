module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.ClassField.Global.ArtinMap
import Lib.HilbertGalois.BaseChange.TotallyRealQuadHelpers
import Lib.HilbertGalois.BaseChange.TotallyRealRamifiedHelpers
import Lib.HilbertGalois.BaseChange.TotallyRealStepHelpers
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# `p = 2` totally real quadratic step with extra ramified prime

Proves `exists_totallyReal_ramified_quad_step`: constructs a totally real quadratic extension
`L = F(√α)` satisfying the local norm condition at `v`, complete splitting on `(S ∪ S_avoid) \ {v}`,
and ramification at an auxiliary prime `r₀ ∉ S ∪ S_avoid`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors Pointwise

namespace Lib.HilbertGalois.BaseChange

section TotallyRealRamifiedQuad

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **`p = 2` totally real quadratic step with auxiliary ramification at `r₀ ∉ S ∪ S_avoid`**. -/
theorem exists_totallyReal_ramified_quad_step (v : New.FinPlace F)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (H : Subgroup (New.LocField v)ˣ) (hH_open : IsOpen (H : Set (New.LocField v)ˣ))
    (hH_idx : H.index = 2) (hxH : x ∈ H)
    (hH_ram : ∃ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u ∉ H)
    (S S_avoid : Finset (New.FinPlace F)) (hvS : v ∈ S) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : NumberField.IsTotallyReal L)
      (_ : Algebra F L) (_ : Algebra L New.Ω) (_ : IsScalarTower F L New.Ω)
      (_ : IsGalois F L) (σ : L ≃ₐ[F] L) (w_v : New.FinPlace L) (hw_v : w_v.below F = v)
      (r₀ : New.FinPlace F) (A₀ : New.ClosurePlace),
      Module.finrank F L = 2 ∧ orderOf σ = 2 ∧ w_v.q = v.q ∧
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
  have _ := hH_open
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    obtain ⟨u, hu⟩ := hH_ram; exact hu (htop ▸ Subgroup.mem_top _)
  obtain ⟨r₀, hr₀_not, hr₀_pr, -, -, -⟩ := exists_prime_place_mod_one Nat.prime_two (S ∪ S_avoid)
  have hr₀_v : r₀ ≠ v := fun h ↦ hr₀_not (Finset.mem_union_left _ (h ▸ hvS))
  let A := New.placeOver (K := F) v; have hA : New.IsPlaceOver A v := v.isPlaceOver_placeOver
  obtain ⟨p, hp, alg, j, emb, d_v, r_v, χ_v, hr_v, hχ_v_iff, hχ_v_ker, hχ_v_idx, hd_v_nsq⟩ :=
    exists_local_sq_class_eq_ker v x hx H hH_idx hH_ne_top
  let := hp; let := alg; let := emb
  let S_all : Finset (New.FinPlace F) := insert r₀ (S ∪ S_avoid)
  let U : ∀ u : S_all, Set (New.LocField u.1) := fun u ↦
    if hu : u.1 = v then {z | ∃ c : (New.LocField u.1)ˣ, z = (hu ▸ d_v).val * c.val ^ 2}
    else if hur : u.1 = r₀ then {z | ∃ c : (New.LocField u.1)ˣ, z = (hur ▸ New.uniformizer r₀).val * c.val ^ 2}
    else {z | ∃ c : (New.LocField u.1)ˣ, z = c.val ^ 2}
  have hU_open : ∀ u : S_all, IsOpen (U u) := fun u ↦ by
    dsimp [U]; split_ifs with hu hur
    · exact isOpen_sq_mul_set u.1 (hu ▸ d_v)
    · exact isOpen_sq_mul_set u.1 (hur ▸ New.uniformizer r₀)
    · simpa using isOpen_sq_mul_set u.1 1
  have hU_ne : ∀ u : S_all, (U u).Nonempty := fun u ↦ by
    dsimp [U]; split_ifs with hu hur
    · exact ⟨(hu ▸ d_v).val, 1, by simp⟩
    · exact ⟨(hur ▸ New.uniformizer r₀).val, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩
  obtain ⟨α, hα_pos, hα_approx⟩ := exists_isTotallyPositive_approx S_all U hU_open hU_ne
  obtain ⟨c_v, hc_v⟩ : ∃ c_v : (New.LocField v)ˣ, algebraMap F (New.LocField v) α = d_v.val * c_v.val ^ 2 := by
    simpa [U] using hα_approx v (Finset.mem_insert_of_mem (Finset.mem_union_left _ hvS))
  obtain ⟨c_r0, hc_r0⟩ : ∃ c_r0 : (New.LocField r₀)ˣ, algebraMap F (New.LocField r₀) α = (New.uniformizer r₀).val * c_r0.val ^ 2 := by
    simpa [U, hr₀_v] using hα_approx r₀ (Finset.mem_insert_self _ _)
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hc_v; exact mul_ne_zero d_v.ne_zero (pow_ne_zero 2 c_v.ne_zero) hc_v.symm
  have hα_nsq : ¬ IsSquare α := fun ⟨b, hb⟩ ↦ hd_v_nsq ⟨algebraMap F (New.LocField v) b / c_v.val, by
    have hmul : (algebraMap F (New.LocField v) b / c_v.val) ^ 2 = d_v.val := by
      rw [div_pow, ← map_pow, sq, ← hb, hc_v, mul_div_cancel_right₀ _ (pow_ne_zero 2 c_v.ne_zero)]
    simpa [sq] using hmul.symm⟩
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F New.Ω α) (by norm_num : 0 < 2)
  have hθ_ne : θ ≠ 0 := fun h0 ↦ hα_ne ((algebraMap F New.Ω).injective (by rw [← hθ, h0, zero_pow two_ne_zero, map_zero]))
  let L := IntermediateField.adjoin F ({θ} : Set New.Ω)
  let θ_L : L := ⟨θ, IntermediateField.subset_adjoin F _ (Set.mem_singleton θ)⟩
  have hθ_L_sq : θ_L ^ 2 = algebraMap F L α := Subtype.ext hθ
  let P : Polynomial F := Polynomial.X ^ 2 - Polynomial.C α
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C α two_ne_zero
  have hP_irr : Irreducible P := by
    rw [irreducible_iff]
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
    by_contra! hnot
    have hA0 : A ≠ 0 := fun h ↦ hP_monic.ne_zero (by simp [h] at hAB; exact hAB)
    have hB0 : B ≠ 0 := fun h ↦ hP_monic.ne_zero (by simp [h] at hAB; exact hAB)
    have hdeg : A.natDegree + B.natDegree = 2 := by rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hP_deg]
    have hAd : A.natDegree ≠ 0 := fun h ↦ hnot.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hA0, h]; rfl))
    have hBd : B.natDegree ≠ 0 := fun h ↦ hnot.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hB0, h]; rfl))
    have hA1 : A.natDegree = 1 := by omega
    have hc1 : A.coeff 1 ≠ 0 := by simpa [Polynomial.leadingCoeff, hA1] using Polynomial.leadingCoeff_ne_zero.mpr hA0
    let s₀ := -A.coeff 0 / A.coeff 1
    have hev : P.eval s₀ = 0 := by
      rw [hAB, Polynomial.eval_mul]
      nth_rw 1 [show A = Polynomial.C (A.coeff 1) * Polynomial.X + Polynomial.C (A.coeff 0) by
        simpa [Polynomial.leadingCoeff, hA1] using Polynomial.eq_X_add_C_of_degree_eq_one (p := A) (by rw [Polynomial.degree_eq_natDegree hA0, hA1]; rfl)]
      simp [s₀, mul_div_cancel₀ _ hc1]
    simp [P] at hev; exact hα_nsq ⟨s₀, by linear_combination -hev⟩
  have hθ_int : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hmin : minpoly F θ = P := (minpoly.eq_of_irreducible_of_monic hP_irr (by simp [P, hθ]) hP_monic).symm
  have hfin : Module.finrank F L = 2 := by rw [IntermediateField.adjoin.finrank hθ_int, hmin, hP_deg]
  let := FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank F L)
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F L }
  have hL_totReal : NumberField.IsTotallyReal L := by
    rw [NumberField.isTotallyReal_iff]; intro w
    rw [← w.mk_embedding, NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff]
    let φF : F →+* ℂ := w.embedding.comp (algebraMap F L)
    have hφF_real : NumberField.ComplexEmbedding.IsReal φF := NumberField.IsTotallyReal.complexEmbedding_isReal φF
    let φR : F →+* ℝ := NumberField.ComplexEmbedding.IsReal.embedding hφF_real
    have h2 : (w.embedding θ_L) ^ 2 = ((Real.sqrt (φR α) : ℂ)) ^ 2 := by
      rw [← map_pow, hθ_L_sq, ← Complex.ofReal_pow, Real.sq_sqrt (hα_pos φR).le]
      exact (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hφF_real α).symm
    have hreal : starRingEnd ℂ (w.embedding θ_L) = w.embedding θ_L := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h <;> simp [h]
    refine RingHom.ext fun ⟨zv, hzv⟩ ↦ ?_
    induction hzv using IntermediateField.adjoin_induction with
    | mem _ hx => rcases Set.mem_singleton_iff.mp hx with rfl; exact hreal
    | algebraMap a => exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hφF_real) a
    | add x y hx hy ha hb => rw [show (⟨x + y, _⟩ : L) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add, ha, hb]
    | mul x y hx hy ha hb => rw [show (⟨x * y, _⟩ : L) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, map_mul, ha, hb]
    | inv x hx ha => rw [show (⟨x⁻¹, _⟩ : L) = (⟨x, hx⟩ : L)⁻¹ from rfl, map_inv₀, map_inv₀, ha]
  have hL_gal : IsGalois F L := by
    refine { to_isSeparable := inferInstance, to_normal := ⟨fun z ↦ ?_⟩ }
    have hz := Algebra.IsIntegral.isIntegral (R := F) z
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show ((minpoly F z).map (algebraMap F L)).IsRoot z by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval])
    have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ Polynomial.map_ne_zero (minpoly.ne_zero hz))
    have hQ_monic : Q.Monic := (Polynomial.monic_X_sub_C z).of_mul_monic_left (hQ ▸ (minpoly.monic hz).map (algebraMap F L))
    have hQ_deg : Q.natDegree ≤ 1 := by
      have hd := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ_ne, Polynomial.natDegree_X_sub_C] at hd
      have : (minpoly F z).natDegree ≤ 2 := by
        rw [← IntermediateField.adjoin.finrank hz, ← hfin]; exact Submodule.finrank_le (IntermediateField.adjoin F {z}).toSubmodule
      omega
    rw [Polynomial.splits_iff_exists_multiset]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hQ_deg with h0 | h1
    · have hc : Q.coeff 0 = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff, h0] using hQ_monic
      refine ⟨{z}, ?_⟩
      rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_one, mul_one, (Polynomial.monic_X_sub_C z).leadingCoeff]; simp
    · obtain ⟨a, _, b, hQb⟩ := Polynomial.natDegree_eq_one.mp h1
      have ha1 : a = 1 := by simpa [← hQb] using (by simpa [Polynomial.Monic, Polynomial.leadingCoeff, h1] using hQ_monic : Q.coeff 1 = 1)
      refine ⟨{z, -b}, ?_⟩
      rw [hQ, ← hQb, ha1, map_one, one_mul, ((Polynomial.monic_X_sub_C z).mul (Polynomial.monic_X_add_C b)).leadingCoeff]
      simp [sub_eq_add_neg]
  let pb := IntermediateField.adjoin.powerBasis hθ_int
  have hmin_pb : minpoly F pb.gen = P := by change minpoly F θ_L = P; rw [← minpoly.algebraMap_eq L.val.injective]; exact hmin
  have hroot_neg : Polynomial.aeval (-pb.gen) (minpoly F pb.gen) = 0 := by
    have hp2 : pb.gen ^ 2 = algebraMap F L α := hθ_L_sq
    rw [hmin_pb, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, neg_sq, hp2]; exact sub_self _
  let σ_hom := pb.lift (-pb.gen) hroot_neg
  have hσ_sq : σ_hom.comp σ_hom = AlgHom.id F L :=
    pb.algHom_ext (by rw [AlgHom.comp_apply, pb.lift_gen, map_neg, pb.lift_gen, neg_neg, AlgHom.id_apply])
  let σ : L ≃ₐ[F] L := AlgEquiv.ofAlgHom σ_hom σ_hom hσ_sq hσ_sq
  have hσ_ord : orderOf σ = 2 := by
    have hsq1 : σ ^ 2 = 1 := AlgEquiv.ext fun z ↦ congrArg (fun f : L →ₐ[F] L ↦ f z) hσ_sq
    refine ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq1)).resolve_left fun h1 ↦ hα_ne ?_
    have hgen : -pb.gen = pb.gen := by
      rw [← pb.lift_gen (-pb.gen) hroot_neg]; exact congrArg (· pb.gen) (orderOf_eq_one_iff.mp h1)
    have h0 : pb.gen = 0 := (mul_eq_zero.mp (by linear_combination -hgen : (2 : L) * pb.gen = 0)).resolve_left two_ne_zero
    exact (algebraMap F L).injective (by rw [← hθ_L_sq, show θ_L = pb.gen from rfl, h0, zero_pow two_ne_zero, map_zero])
  let U_gal := trQuadFixingSubgroup F L
  have hU_range : (U_gal.subtype.comp (trQuadFixingEquiv F L).toMonoidHom).range = U_gal := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (trQuadFixingEquiv F L).surjective,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hN_eq_U : (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/L) →* Gal(New.Ω/F)).range = U_gal := hU_range
  have hU_open : U_gal.IsOpen := hU_range ▸ (New.isOpenEmbedding_galois_restrict _ fun _ _ ↦ rfl).isOpen_range
  have : Fact U_gal.IsOpen := ⟨hU_open⟩
  let : New.IsProGalois U_gal L New.Ω :=
    { toIsGaloisGroup := IsGaloisGroup.of_mulEquiv (trQuadFixingEquiv F L).symm fun _ _ ↦ rfl
      toCompactSpace := isCompact_iff_compactSpace.mp (U_gal.isClosed_of_isOpen hU_open).isCompact
      isOpen_stabilizer := fun z ↦ (New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) z).preimage continuous_subtypeVal }
  have h_mem_U {g : Gal(New.Ω/F)} : g ∈ U_gal ↔ g • θ = θ := ⟨fun hg ↦ hg θ_L, fun hg ⟨zv, hzv⟩ ↦ by
    induction hzv using IntermediateField.adjoin_induction with
    | mem _ hx => rcases Set.mem_singleton_iff.mp hx with rfl; exact hg
    | algebraMap a => exact g.commutes a
    | add x y _ _ ha hb => change g x = x at ha; change g y = y at hb; change g (x + y) = x + y; simp [ha, hb]
    | mul x y _ _ ha hb => change g x = x at ha; change g y = y at hb; change g (x * y) = x * y; simp [ha, hb]
    | inv x _ ha => change g x = x at ha; change g x⁻¹ = x⁻¹; simp [ha]⟩
  obtain ⟨w_v, hw_v_over, hw_v⟩ := hA.exists_above (L := L)
  have hU_eq_ker : U_gal.subgroupOf (New.decompGroup Gal(New.Ω/F) A) = New.QZChar.ker χ_v := by
    ext g
    have hj_sq : (j θ) ^ 2 = (r_v * algebraMap (New.LocField v) (PadicAlgCl p) c_v.val) ^ 2 := by
      rw [← map_pow, hθ, emb.map_algebraMap, hc_v, map_mul, map_pow, mul_pow, hr_v]
    obtain ⟨s, hs_or, hs_eq⟩ : ∃ s : PadicAlgCl p, (s = 1 ∨ s = -1) ∧
        j θ = s * r_v * algebraMap (New.LocField v) (PadicAlgCl p) c_v.val := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj_sq with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [neg_mul] using h⟩
    have hs_fix : g • s = s := by rcases hs_or with rfl | rfl <;> simp
    have hs_ne : s ≠ 0 := by rcases hs_or with rfl | rfl <;> norm_num
    change g.1 ∈ U_gal ↔ g ∈ New.QZChar.ker χ_v; rw [h_mem_U, hχ_v_ker]
    refine ⟨fun hg ↦ ?_, fun hg ↦ j.injective ?_⟩
    · have h1 : g • j θ = j θ := (emb.equivariant g θ).symm.trans (congrArg j hg)
      rw [hs_eq, smul_mul', smul_mul', hs_fix, smul_algebraMap] at h1
      exact mul_left_cancel₀ hs_ne (mul_right_cancel₀ ((map_ne_zero _).mpr c_v.ne_zero) h1)
    · change j (g • θ) = j θ
      rw [emb.equivariant g θ, hs_eq, smul_mul', smul_mul', hs_fix, hg, smul_algebraMap]
  have hU_relIdx : U_gal.relIndex (New.decompGroup Gal(New.Ω/F) A) = 2 := by rw [Subgroup.relIndex, hU_eq_ker, hχ_v_idx]
  have hv_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v := by
    have hnc := hA.ncard_above_mul_relIndex_eq_finrank (L := L) U_gal; rw [hfin, hU_relIdx] at hnc
    obtain ⟨w₀, hw₀⟩ := Set.ncard_eq_one.mp (by omega : {w : New.FinPlace L | w.below F = v}.ncard = 1)
    intro w hw; exact (hw₀ ▸ hw : w ∈ ({w₀} : Set _)).trans (hw₀ ▸ hw_v : w_v ∈ ({w₀} : Set _)).symm
  have hnorm_eq : (localNormAt hw_v).range = H := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩; obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin U_gal A w_v y)
      rw [← hχ_v_iff, localArtin_localNormAt (fun _ _ ↦ rfl) hw_v hw_v_over y hg.symm]
      have hg_mem : (⟨g.1.1, New.mem_decompGroup_iff.mpr fun z ↦ New.mem_decompGroup_iff.mp g.2 z⟩ :
          New.decompGroup Gal(New.Ω/F) A) ∈ New.QZChar.ker χ_v := by rw [← hU_eq_ker]; exact g.1.2
      rw [New.QZChar.abelianLift_mk, show χ_v.val _ = 0 from hg_mem]; rfl
    · intro y hy; refine exists_localNormAt_eq (U := U_gal) (fun _ _ ↦ rfl) hw_v hw_v_over χ_v (fun g' ↦ ?_) ((hχ_v_iff y).mpr hy)
      change g' ∈ New.QZChar.ker χ_v ↔ _; rw [← hU_eq_ker]
      exact ⟨fun hg' ↦ ⟨⟨⟨g'.1, hg'⟩, New.mem_decompGroup_iff.mpr fun z ↦ New.mem_decompGroup_iff.mp g'.2 z⟩, rfl⟩,
        fun ⟨g, hg⟩ ↦ by change g'.1 ∈ U_gal; rw [← hg]; exact g.1.2⟩
  have hwv_q : w_v.q = v.q := by
    obtain ⟨-, -, h_ef⟩ := hA.ramification_in_tower U_gal hw_v_over; rw [hU_relIdx] at h_ef
    have : w_v.asIdeal.LiesOver v.asIdeal := by rw [← hw_v]; infer_instance
    have hq_pow : v.q ^ w_v.asIdeal.inertiaDeg (𝓞 F) = w_v.q := Ideal.absNorm_pow_inertiaDeg v.asIdeal w_v.asIdeal
    obtain ⟨y, hy⟩ := hnorm_eq.symm ▸ hxH
    have hvy := v_localNormAt_pow hw_v hq_pow y
    rw [hy, hx, ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr y.ne_zero), ← WithZero.exp_nsmul] at hvy
    have hlog := WithZero.exp_injective hvy; have hf_dvd : w_v.asIdeal.inertiaDeg (𝓞 F) ∣ 2 := ⟨w_v.asIdeal.ramificationIdx (𝓞 F), by linarith⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hf_dvd with hf1 | hf2
    · rw [← hq_pow, hf1, pow_one]
    · exfalso; rw [hf2, show (2 : ℕ) • (Valued.v y.val).log = 2 * (Valued.v y.val).log from rfl] at hlog; omega
  have hdec_of_split : ∀ u ∈ S ∪ S_avoid, u ≠ v → ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
      New.decompGroup Gal(New.Ω/F) B ≤ U_gal := by
    intro u hu huv B hB
    have hur : u ≠ r₀ := fun h ↦ hr₀_not (h ▸ hu)
    obtain ⟨p_u, hp_u, alg_u, j_u, ⟨emb_u⟩⟩ := hB.exists_isCompletionEmb Gal(New.Ω/F)
    let := hp_u; let := alg_u; let := emb_u
    obtain ⟨c_u, hc_u⟩ : ∃ c_u : (New.LocField u)ˣ, algebraMap F (New.LocField u) α = c_u.val ^ 2 := by
      simpa [U, huv, hur] using hα_approx u (Finset.mem_insert_of_mem hu)
    intro g hg; rw [h_mem_U]; apply j_u.injective
    let g' : New.decompGroup Gal(New.Ω/F) B := ⟨g, hg⟩; change j_u (g' • θ) = j_u θ
    have hj_sq : (j_u θ) ^ 2 = (algebraMap (New.LocField u) (PadicAlgCl p_u) c_u.val) ^ 2 := by
      rw [← map_pow, hθ, emb_u.map_algebraMap, hc_u, map_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj_sq with h | h <;> simp [emb_u.equivariant g' θ, h, smul_algebraMap]
  have hU_idx : U_gal.index = 2 := by
    rw [← hN_eq_U]
    exact ((New.isClosedEmbedding_galois_restrict (Γ := Gal(New.Ω/F)) (Γ' := Gal(New.Ω/L))
      (K := F) (L := L) (AlgEquiv.restrictScalarsHom F) fun _ _ ↦ rfl).2.2).trans hfin
  have hU_norm : U_gal.Normal := Subgroup.normal_of_index_eq_two hU_idx
  let A₀ : New.ClosurePlace := New.placeOver r₀; have hA₀ : New.IsPlaceOver A₀ r₀ := r₀.isPlaceOver_placeOver
  have h_in_nle : ¬ New.inertiaGroup Gal(New.Ω/F) A₀ ≤ U_gal := fun hle ↦ by
    let θ_u : New.DiscreteUnits New.Ω := Additive.ofMul (Units.mk0 θ hθ_ne)
    let α_u : Fˣ := Units.mk0 α hα_ne
    obtain ⟨n, hn⟩ := hA₀.exists_ordRat_eq_intCast (Γ := Gal(New.Ω/F)) (x := θ_u) fun g hg ↦
      Additive.toMul.injective (Units.ext (h_mem_U.mp (hle hg)))
    have h2θ : (2 : ℕ) • θ_u = New.DiscreteUnits.ofBase Gal(New.Ω/F) New.Ω (Additive.ofMul α_u) :=
      Additive.toMul.injective (Units.ext (by simpa [θ_u, α_u] using hθ))
    have hord2 := congrArg (New.ordRat F A₀) h2θ
    rw [map_nsmul, nsmul_eq_mul, hn, hA₀.ordRat_ofBase (Γ := Gal(New.Ω/F)) α_u] at hord2
    have hval_α : r₀.valuation F α_u = Valued.v (algebraMap F (New.LocField r₀) α) :=
      (New.v_algebraMap_eq_valuation (w := r₀) α).symm
    have hlog_α : (r₀.valuation F α_u).log = -1 + 2 * (Valued.v c_r0.val).log := by
      rw [hval_α, hc_r0, Valuation.map_mul, New.v_uniformizer, map_pow,
        WithZero.log_mul (by simp) (pow_ne_zero 2 (by simp)), WithZero.log_exp, WithZero.log_pow,
        nsmul_eq_mul]; ring
    rw [hlog_α] at hord2
    have hZ : 2 * n = -(-1 + 2 * (Valued.v c_r0.val).log) := by exact_mod_cast hord2
    omega
  refine ⟨L, inferInstance, inferInstance, hL_totReal, inferInstance, inferInstance, inferInstance, hL_gal,
    σ, w_v, hw_v, r₀, A₀, hfin, hσ_ord, hwv_q, hv_uniq, hnorm_eq,
    fun h ↦ hr₀_not (Finset.mem_union_left _ h), fun h ↦ hr₀_not (Finset.mem_union_right _ h),
    hr₀_pr, hA₀, hN_eq_U.symm ▸ hU_open, hN_eq_U.symm ▸ hU_norm, fun u hu huv ↦ ?_,
    fun u hu huv B hB ↦ hN_eq_U.symm ▸ hdec_of_split u (hu.elim (Finset.mem_union_left _) (Finset.mem_union_right _)) huv B hB,
    fun Hgal hIH g ↦ hN_eq_U.symm ▸ norm_group_coset_gen_of_prime_index U_gal Nat.prime_two hU_idx h_in_nle hIH g⟩
  have hu' : u ∈ S ∪ S_avoid := hu.elim (Finset.mem_union_left _) (Finset.mem_union_right _)
  have hB : New.IsPlaceOver (New.placeOver (K := F) u) u := u.isPlaceOver_placeOver
  have hdec := hdec_of_split u hu' huv _ hB
  refine ⟨fun w hw ↦ (hB.q_eq_and_comap_ne_self_of_decompGroup_le hdec w hw).1, ?_⟩
  have hnc2 : {w : New.FinPlace L | w.below F = u}.ncard = 2 := by rw [hB.ncard_above_eq_finrank_of_decompGroup_le (L := L) hdec, hfin]
  obtain ⟨w₁, hw₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : {w : New.FinPlace L | w.below F = u}.ncard ≠ 0)
  obtain ⟨w₂, hw₂⟩ := Set.nonempty_of_ncard_ne_zero (s := {w : New.FinPlace L | w.below F = u} \ {w₁})
    (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hw₁), Set.ncard_singleton, hnc2]; omega)
  exact ⟨w₁, w₂, fun heq ↦ hw₂.2 (heq ▸ rfl), hw₁, hw₂.1⟩

end TotallyRealRamifiedQuad

end Lib.HilbertGalois.BaseChange
