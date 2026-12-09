module

public import Lib.GaloisRep.Main.LocalConditions
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Lib.HilbertGalois.Interface.WildOrdinarity
public import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Lib.HilbertGalois.Carayol.FieldOddDescent
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Integral `GL₂(O')` model and `IsSemisimpleGalRep` over arbitrary `F` (`W3c_Existence`, part 5)

Generalizes `Lib.HilbertGalois.Rational.GlueIntegralModel` from `ℚ` to any number field `F` and
ALL primes `ℓ` (including `ℓ = 2`), and proves `IsSemisimpleGalRep ρ` from
`New.IsTraceNondeg (map j ∘ ρ)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
  Lib.BrumerStark Lib.HilbertGalois.Rational
open scoped NumberField Matrix Topology

namespace Lib.HilbertGalois.Carayol

section IntegralModelAndSemisimplicity

private lemma isTraceNondeg_conj {ℓ : ℕ} [New.ThePrime ℓ] {G : Type} [Group G]
    {r₁ r₂ : G →* GL (Fin 2) (PadicAlgCl ℓ)} (P : GL (Fin 2) (PadicAlgCl ℓ))
    (hconj : ∀ g : G, r₁ g = P * r₂ g * P⁻¹) (hnd : New.IsTraceNondeg r₂) :
    New.IsTraceNondeg r₁ := by
  intro x hx htr_x
  have h1 : ∀ g, (r₁ g).val = P.val * (r₂ g).val * P⁻¹.val := fun g ↦ by
    simpa [Units.val_mul] using congrArg Units.val (hconj g)
  have hy_span : P⁻¹.val * x * P.val ∈
      Submodule.span (PadicAlgCl ℓ) (Set.range fun g : G ↦ (r₂ g).val) := by
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add, add_mul]; exact Submodule.add_mem _ ha hb)
      (fun s a _ ha ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ s ha) hx
    obtain ⟨g, rfl⟩ := hz
    refine Submodule.subset_span ⟨g, ?_⟩
    dsimp only; rw [h1 g]; simp [Matrix.mul_assoc]
  have hy0 : P⁻¹.val * x * P.val = 0 := hnd _ hy_span fun g ↦ by
    have h2 : P⁻¹.val * x * P.val * (r₂ g).val = P⁻¹.val * (x * (r₁ g).val) * P.val := by
      rw [h1 g]; simp [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    exact htr_x g
  simpa [Matrix.mul_assoc] using congrArg (fun M ↦ P.val * M * P⁻¹.val) hy0

private lemma linearIndependent_frac_of_basis {O' : Type*} [CommRing O'] [IsDomain O']
    {L : Submodule O' (Fin 2 → FractionRing O')} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι O' L) :
    LinearIndependent (FractionRing O') (fun i ↦ (b i : Fin 2 → FractionRing O')) := by
  classical
  let K' := FractionRing O'
  rw [linearIndependent_iff']; intro s c hsum i hi
  obtain ⟨⟨d, hd⟩, hdm⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O') (s.image c)
  have hda : ∀ k ∈ s, ∃ a : O', algebraMap O' K' a = algebraMap O' K' d * c k := fun k hk ↦ by
    obtain ⟨a, ha⟩ := hdm (c k) (Finset.mem_image_of_mem c hk)
    exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
  choose a ha using hda
  have hsum' : ∑ k ∈ s, (if h : k ∈ s then a k h else 0) • b k = 0 := by
    apply Subtype.ext; simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
    have hscale := congrArg (algebraMap O' K' d • ·) hsum
    rw [smul_zero, Finset.smul_sum] at hscale; rw [← hscale]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [hk, ↓reduceDIte]; rw [← IsScalarTower.algebraMap_smul K', ha k hk, smul_smul]
  have hzero := (linearIndependent_iff'.mp b.linearIndependent) s
    (fun k ↦ if h : k ∈ s then a k h else 0) hsum' i hi
  simp only [hi, ↓reduceDIte] at hzero
  have hd_ne : algebraMap O' K' d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr (nonZeroDivisors.ne_zero hd)
  have hmul0 := ha i hi; rw [hzero, map_zero] at hmul0
  exact (mul_eq_zero.mp hmul0.symm).resolve_left hd_ne

private lemma isOpen_entries_sub_norm_le {ℓ : ℕ} [New.ThePrime ℓ] {G : Type*} [TopologicalSpace G]
    {f : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)} (hf : Continuous f)
    (c : Fin 2 → Fin 2 → PadicAlgCl ℓ) {r : ℝ} (hr : r ≠ 0) :
    IsOpen {g : G | ∀ i m : Fin 2, ‖f g i m - c i m‖ ≤ r} := by
  rw [show {g : G | ∀ i m : Fin 2, ‖f g i m - c i m‖ ≤ r} =
      ⋂ i, ⋂ m, (fun g ↦ f g i m) ⁻¹' {z | ‖z - c i m‖ ≤ r} from by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun m ↦
    (by simpa [Metric.closedBall, dist_eq_norm] using
      IsUltrametricDist.isOpen_closedBall (c i m) hr : IsOpen {z : PadicAlgCl ℓ | ‖z - c i m‖ ≤ r}).preimage
      ((continuous_apply m).comp ((continuous_apply i).comp hf))

/-- **General odd 2D integral model construction over `GL₂(O')`** for any number field `F` and
any prime `ℓ` (including `ℓ = 2`): combines `exists_field_descent_of_odd_general` with a compact
`Gal(New.Ω/F)`-invariant free rank-2 `O'`-lattice. -/
theorem exists_integral_model_of_odd_general {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (R : New.GalRep ℓ F (Fin 2)) (hR_cont : Continuous R) (hR_nd : New.IsTraceNondeg R)
    (htr : ∀ g : Gal(New.Ω/F), ∃ t : O', (R g).val.trace = j t)
    (hodd : ∃ c : Gal(New.Ω/F), c ^ 2 = 1 ∧ (R c).val.det = -1) :
    ∃ (ρ : Gal(New.Ω/F) →* GL (Fin 2) O') (P : GL (Fin 2) (PadicAlgCl ℓ)),
      IsAdicContinuousRep ρ ∧
      ∀ g : Gal(New.Ω/F),
        Matrix.GeneralLinearGroup.map j.toRingHom (ρ g) = P * R g * P⁻¹ := by
  classical
  let K' := FractionRing O'; let jK : K' →+* PadicAlgCl ℓ := padicFracHom j
  obtain ⟨R_K, P₁, hP₁⟩ := exists_field_descent_of_odd_general j R hR_nd htr hodd
  have hRval : Continuous (fun g ↦ (R g).val) := (Units.continuous_iff.mp hR_cont).1
  have hRK_cont : Continuous (fun g : Gal(New.Ω/F) ↦ (R_K g).val.map jK) := by
    rw [show (fun g ↦ (R_K g).val.map jK) = fun g ↦ P₁.val * (R g).val * P₁⁻¹.val from funext fun g ↦ by simpa using congrArg Units.val (hP₁ g)]; fun_prop
  have hRK_inv_cont : Continuous (fun g : Gal(New.Ω/F) ↦ ((R_K g)⁻¹).val.map jK) :=
    (hRK_cont.comp continuous_inv).congr fun g ↦ by simp [← map_inv]
  have hnorm_mul : ∀ {A B : Matrix (Fin 2) (Fin 2) K'}, (∀ i m, ‖jK (A i m)‖ ≤ 1) →
      (∀ i m, ‖jK (B i m)‖ ≤ 1) → ∀ i m, ‖jK ((A * B) i m)‖ ≤ 1 := fun hA hB i m ↦ by
    rw [Matrix.mul_apply, map_sum]; refine norm_sum_le_of_forall _ _ zero_le_one fun k _ ↦ ?_
    rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hA i k)).trans (hB k m)
  let U : Subgroup Gal(New.Ω/F) :=
    { carrier := {g | (∀ i m, ‖jK ((R_K g).val i m)‖ ≤ 1) ∧ (∀ i m, ‖jK (((R_K g)⁻¹).val i m)‖ ≤ 1)}
      one_mem' := ⟨fun i m ↦ by fin_cases i <;> fin_cases m <;> simp, fun i m ↦ by fin_cases i <;> fin_cases m <;> simp⟩
      mul_mem' := fun ha hb ↦ ⟨fun i m ↦ by rw [map_mul, Units.val_mul]; exact hnorm_mul ha.1 hb.1 i m,
        fun i m ↦ by rw [map_mul, _root_.mul_inv_rev, Units.val_mul]; exact hnorm_mul hb.2 ha.2 i m⟩
      inv_mem' := fun ha ↦ ⟨by simpa [map_inv] using ha.2, by simpa [map_inv] using ha.1⟩ }
  have hU_open : IsOpen (U : Set Gal(New.Ω/F)) := by
    rw [show (U : Set Gal(New.Ω/F)) = {g | ∀ i m, ‖(R_K g).val.map jK i m - 0‖ ≤ 1} ∩ {g | ∀ i m, ‖((R_K g)⁻¹).val.map jK i m - 0‖ ≤ 1} from by ext g; simp [U]]
    exact (isOpen_entries_sub_norm_le hRK_cont 0 one_ne_zero).inter (isOpen_entries_sub_norm_le hRK_inv_cont 0 one_ne_zero)
  have hfin_quot : Finite (Gal(New.Ω/F) ⧸ U) :=
    have : DiscreteTopology (Gal(New.Ω/F) ⧸ U) := QuotientGroup.discreteTopology hU_open
    have : CompactSpace (Gal(New.Ω/F) ⧸ U) := Quotient.compactSpace
    Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  let : Fintype (Gal(New.Ω/F) ⧸ U) := Fintype.ofFinite _
  let reps : Finset Gal(New.Ω/F) := (Finset.univ : Finset (Gal(New.Ω/F) ⧸ U)).image Quotient.out
  have hreps_cover : ∀ g : Gal(New.Ω/F), ∃ s ∈ reps, s⁻¹ * g ∈ U := fun g ↦
    ⟨(QuotientGroup.mk (s := U) g).out, Finset.mem_image_of_mem _ (Finset.mem_univ _), QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩
  let gens : Finset (Fin 2 → K') := reps.biUnion fun s ↦ (Finset.univ : Finset (Fin 2)).image fun i ↦ (R_K s).val *ᵥ Pi.single i 1
  let L : Submodule O' (Fin 2 → K') := Submodule.span O' (gens : Set (Fin 2 → K'))
  have hmem_gens : ∀ s ∈ reps, ∀ i : Fin 2, (R_K s).val *ᵥ Pi.single i 1 ∈ L := fun s hs i ↦
    Submodule.subset_span (by simp only [Finset.mem_coe, gens, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨s, hs, i, rfl⟩)
  have hL_inv : ∀ g : Gal(New.Ω/F), ∀ v ∈ L, (R_K g).val *ᵥ v ∈ L := fun g v hv ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [Matrix.mulVec_add]; exact L.add_mem ha hb)
      (fun c a _ ha ↦ by
        have : (R_K g).val *ᵥ (c • a) = c • ((R_K g).val *ᵥ a) := by ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, Algebra.smul_def]; ring
        exact this ▸ L.smul_mem c ha) hv
    simp only [Finset.mem_coe, gens, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨s, _, i, rfl⟩ := hx; obtain ⟨s', hs', hu⟩ := hreps_cover (g * s); let u := s'⁻¹ * (g * s)
    have hmul : (R_K g).val *ᵥ ((R_K s).val *ᵥ Pi.single i 1) = (R_K s').val *ᵥ ((R_K u).val *ᵥ Pi.single i 1) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, show g * s = s' * u by simp [u]]
    have hu_vec : (R_K u).val *ᵥ Pi.single i 1 = ∑ k : Fin 2, ((R_K u).val k i) • Pi.single k 1 := by ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul, hu_vec, Matrix.mulVec_sum]; refine Submodule.sum_mem _ fun k _ ↦ ?_
    obtain ⟨a, ha⟩ := (mem_range_algebraMap_iff_norm_le_one j ((R_K u).val k i)).mpr (hu.1 k i)
    rw [show (R_K s').val *ᵥ (((R_K u).val k i) • Pi.single k 1) = a • ((R_K s').val *ᵥ Pi.single k 1) by rw [Matrix.mulVec_smul, ← ha, IsScalarTower.algebraMap_smul K']]
    exact L.smul_mem a (hmem_gens s' hs' k)
  have hL_fin : Module.Finite O' L := Module.Finite.span_of_finite O' gens.finite_toSet
  have hL_free : Module.Free O' L := Module.free_of_finite_type_torsion_free'
  have hstd_in_L : ∀ i : Fin 2, Pi.single i (1 : K') ∈ L := fun i ↦ by
    obtain ⟨s, hs, _⟩ := hreps_cover 1; have hmem1 := hL_inv s⁻¹ _ (hmem_gens s hs i)
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec] at hmem1
  have hL_rank : Module.finrank O' L = 2 := by
    let b₀ := Module.Free.chooseBasis O' L
    have hsp : ⊤ ≤ Submodule.span K' (Set.range fun i ↦ (b₀ i : Fin 2 → K')) := fun v _ ↦ by
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
      have hmemL : ∀ x ∈ L, x ∈ Submodule.span K' (Set.range fun i ↦ (b₀ i : Fin 2 → K')) := fun x hx ↦ by
        have hcoe := congrArg Subtype.val (b₀.sum_repr ⟨x, hx⟩).symm; simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe; rw [hcoe]
        exact Submodule.sum_mem _ fun i _ ↦ by rw [← IsScalarTower.algebraMap_smul (R := O') K']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmemL _ (hstd_in_L 0))) (Submodule.smul_mem _ _ (hmemL _ (hstd_in_L 1)))
    rw [Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_basis (Module.Basis.mk (linearIndependent_frac_of_basis b₀) hsp), Module.finrank_fin_fun]
  let bL : Module.Basis (Fin 2) O' L := Module.finBasisOfFinrankEq O' L hL_rank
  let Bmat : Matrix (Fin 2) (Fin 2) K' := Matrix.of fun i m ↦ (bL m : Fin 2 → K') i
  have hdetB : Bmat.det ≠ 0 := fun hd ↦ by
    obtain ⟨w, hw0, hBw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hsum0 : ∑ m : Fin 2, w m • (bL m : Fin 2 → K') = 0 := by
      ext i; simpa [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hBw i
    exact hw0 (funext (Fintype.linearIndependent_iff.mp (linearIndependent_frac_of_basis bL) w hsum0))
  let B : GL (Fin 2) K' := Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hdetB
  let actL : Gal(New.Ω/F) →* (L ≃ₗ[O'] L) :=
    { toFun := fun g ↦
        { toFun := fun v ↦ ⟨(R_K g).val *ᵥ v.1, hL_inv g v.1 v.2⟩
          invFun := fun v ↦ ⟨(R_K g⁻¹).val *ᵥ v.1, hL_inv g⁻¹ v.1 v.2⟩
          left_inv := fun v ↦ Subtype.ext (by dsimp; rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec])
          right_inv := fun v ↦ Subtype.ext (by dsimp; rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec])
          map_add' := fun a b ↦ Subtype.ext (by change (R_K g).val *ᵥ (a.1 + b.1) = _; exact Matrix.mulVec_add _ _ _)
          map_smul' := fun c a ↦ Subtype.ext (by
            change (R_K g).val *ᵥ (c • a.1) = c • ((R_K g).val *ᵥ a.1)
            ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, Algebra.smul_def]; ring) }
      map_one' := LinearEquiv.ext fun v ↦ Subtype.ext (by simp)
      map_mul' := fun g h ↦ LinearEquiv.ext fun v ↦ Subtype.ext (by
        change (R_K (g * h)).val *ᵥ v.1 = (R_K g).val *ᵥ ((R_K h).val *ᵥ v.1); rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]) }
  let matL (g : Gal(New.Ω/F)) : Matrix (Fin 2) (Fin 2) O' := LinearMap.toMatrix bL bL (actL g).toLinearMap
  have hmat1 : matL 1 = 1 := by change LinearMap.toMatrix bL bL (actL 1).toLinearMap = 1; rw [map_one]; exact LinearMap.toMatrix_id bL
  have hmatM : ∀ g h, matL (g * h) = matL g * matL h := fun g h ↦ by
    change LinearMap.toMatrix bL bL (actL (g * h)).toLinearMap = _; rw [map_mul]; exact LinearMap.toMatrix_comp bL bL bL _ _
  let ρ : Gal(New.Ω/F) →* GL (Fin 2) O' :=
    { toFun := fun g ↦ ⟨matL g, matL g⁻¹, by rw [← hmatM, mul_inv_cancel, hmat1], by rw [← hmatM, inv_mul_cancel, hmat1]⟩
      map_one' := Units.ext hmat1
      map_mul' := fun g h ↦ Units.ext (hmatM g h) }
  have hρ_conj : ∀ g : Gal(New.Ω/F), (ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K') = (B⁻¹ * R_K g * B).val := fun g ↦ by
    have hmul : B.val * ((ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K')) = (R_K g).val * B.val := by
      ext i m
      have hev := congrArg (fun v : L ↦ (v : Fin 2 → K') i) (bL.sum_repr (actL g (bL m)))
      have hmat : ∀ k, bL.repr (actL g (bL m)) k = (ρ g : Matrix (Fin 2) (Fin 2) O') k m := fun k ↦
        (LinearMap.toMatrix_apply bL bL (actL g).toLinearMap k m).symm
      simp only [Fin.sum_univ_two, hmat, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply] at hev; simp only [Algebra.smul_def] at hev
      have hact : ((actL g (bL m) : L) : Fin 2 → K') i = (R_K g).val i 0 * (bL m : Fin 2 → K') 0 + (R_K g).val i 1 * (bL m : Fin 2 → K') 1 := by
        change ((R_K g).val *ᵥ (bL m : Fin 2 → K')) i = _; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hact] at hev; change (Bmat * ((ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K'))) i m = ((R_K g).val * Bmat) i m
      simp only [Bmat, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Fin.sum_univ_two]; linear_combination hev
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc B⁻¹.val, ← hmul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  let P : GL (Fin 2) (PadicAlgCl ℓ) := (Matrix.GeneralLinearGroup.map jK B)⁻¹ * P₁
  have hP_eq : ∀ g : Gal(New.Ω/F), Matrix.GeneralLinearGroup.map j.toRingHom (ρ g) = P * R g * P⁻¹ := fun g ↦ Units.ext <| by
    have h1 : (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val = ((ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K')).map jK := by
      ext i m; simp [jK, padicFracHom, IsFractionRing.lift_algebraMap]
    have hBinv : (B⁻¹).val.map jK = ((Matrix.GeneralLinearGroup.map jK B)⁻¹).val := congrArg Units.val (map_inv (Matrix.GeneralLinearGroup.map jK) B)
    have hP₁g : (R_K g).val.map jK = (P₁ * R g * P₁⁻¹).val := congrArg Units.val (hP₁ g)
    rw [h1, hρ_conj g, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, hBinv, hP₁g]
    have hBval : B.val.map jK = (Matrix.GeneralLinearGroup.map jK B).val := rfl; rw [hBval]; simp only [P, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]
  refine ⟨ρ, P, ?_, hP_eq⟩
  obtain ⟨π, hπ, _, hπ_lt⟩ := exists_uniformizer_norm_lt_one j
  have hρ_cont : Continuous (fun g : Gal(New.Ω/F) ↦ (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val) := by
    rw [show (fun g ↦ (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val) =
      fun g ↦ P.val * (R g).val * P⁻¹.val from funext fun g ↦ congrArg Units.val (hP_eq g)]; fun_prop
  intro n
  have hpos : ‖j π‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr fun h0 ↦ hπ.ne_zero (padicAlgHom_injective j (by simpa using h0)))
  rw [show {g : Gal(New.Ω/F) | ∀ i m : Fin 2, (ρ g : Matrix (Fin 2) (Fin 2) O') i m -
        (1 : Matrix (Fin 2) (Fin 2) O') i m ∈ IsLocalRing.maximalIdeal O' ^ n} =
      {g : Gal(New.Ω/F) | ∀ i m : Fin 2, ‖(Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val i m -
        (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i m‖ ≤ ‖j π‖ ^ n} from by
    ext g; simp only [Set.mem_ofPred_eq, mem_maximalIdeal_pow_iff_norm_le j hπ hπ_lt n]
    refine forall₂_congr fun i m ↦ ?_; by_cases him : i = m <;> simp [him, Matrix.one_apply]]
  exact isOpen_entries_sub_norm_le hρ_cont (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) hpos

/-- `New.IsTraceNondeg (map j ∘ ρ)` implies `IsSemisimpleGalRep ρ` over `FractionRing O'`
(every `Gal(New.Ω/F)`-stable subspace of `(FractionRing O')²` admits a stable complement). -/
theorem isSemisimpleGalRep_of_isTraceNondeg {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}
    (hnd : New.IsTraceNondeg ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ)) :
    IsSemisimpleGalRep ρ := by
  classical
  let K' := FractionRing O'; let jK : K' →+* PadicAlgCl ℓ := padicFracHom j
  intro W hW
  have hle : Module.finrank K' W ≤ 2 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
  interval_cases hdim : Module.finrank K' W
  · exact ⟨⊤, fun _ _ _ ↦ trivial, by rw [Submodule.finrank_eq_zero.mp hdim]; exact isCompl_bot_top⟩
  · obtain ⟨e₁', he₁0, hW_eq'⟩ := finrank_eq_one_iff'.mp hdim
    let e₁ : Fin 2 → K' := e₁'.1
    have he₁_ne : e₁ ≠ 0 := fun h ↦ he₁0 (Subtype.ext h)
    have hW_eq : W = K' ∙ e₁ := le_antisymm
      (fun w hw ↦ by obtain ⟨c, hc⟩ := hW_eq' ⟨w, hw⟩; exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr e₁'.2))
    let e₂ : Fin 2 → K' := if e₁ 0 = 0 then ![1, 0] else ![0, 1]
    let Qmat : Matrix (Fin 2) (Fin 2) K' := !![e₁ 0, e₂ 0; e₁ 1, e₂ 1]
    have hdetQ : Qmat.det ≠ 0 := by
      by_cases h0 : e₁ 0 = 0
      · have h1 : e₁ 1 ≠ 0 := fun h1 ↦ he₁_ne (by ext i; fin_cases i <;> assumption)
        simp [Qmat, e₂, h0, Matrix.det_fin_two, h1]
      · simp [Qmat, e₂, h0, Matrix.det_fin_two]
    let Q : GL (Fin 2) K' := Matrix.GeneralLinearGroup.mkOfDetNeZero Qmat hdetQ
    let R : Gal(New.Ω/F) →* GL (Fin 2) K' := (Matrix.GeneralLinearGroup.map (algebraMap O' K')).comp ρ
    let M : Gal(New.Ω/F) →* GL (Fin 2) K' := (MulAut.conj Q⁻¹).toMonoidHom.comp R
    have hM_val : ∀ g, (M g).val = Q⁻¹.val * repMatrixK ρ g * Q.val := fun g ↦ rfl
    have he₁Q : Q.val *ᵥ ![1, 0] = e₁ := by ext i; fin_cases i <;> simp [Q, Qmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hM10 : ∀ g : Gal(New.Ω/F), (M g).val 1 0 = 0 := fun g ↦ by
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (by rw [← hW_eq]; exact hW g e₁ e₁'.2)
      have hmul : (M g).val *ᵥ ![1, 0] = α • ![1, 0] := by
        rw [hM_val, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he₁Q, ← hα, Matrix.mulVec_smul,
          ← he₁Q, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hmul 1
    let M_alg : Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl ℓ) := (Matrix.GeneralLinearGroup.map jK).comp M
    have hM_nd : New.IsTraceNondeg M_alg := by
      refine isTraceNondeg_conj (Matrix.GeneralLinearGroup.map jK Q⁻¹) (fun g ↦ ?_) hnd
      have hRj : Matrix.GeneralLinearGroup.map jK (R g) = Matrix.GeneralLinearGroup.map j.toRingHom (ρ g) :=
        Units.ext (Matrix.ext fun i m ↦ IsFractionRing.lift_algebraMap (padicAlgHom_injective j) _)
      simp [M_alg, M, hRj, map_mul, map_inv, mul_assoc]
    have hc_ex : ∃ c : K', ∀ g : Gal(New.Ω/F), (M g).val 0 0 * c + (M g).val 0 1 = (M g).val 1 1 * c := by
      by_cases hdiff : ∃ g₀ : Gal(New.Ω/F), (M g₀).val 0 0 ≠ (M g₀).val 1 1
      · obtain ⟨g₀, hg₀⟩ := hdiff
        refine ⟨(M g₀).val 0 1 / ((M g₀).val 1 1 - (M g₀).val 0 0), fun g ↦ ?_⟩
        let x : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := (M_alg (g * g₀)).val - (M_alg (g₀ * g)).val
        have hx0 : x = 0 := hM_nd x (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)) fun h ↦ by
          have h10 (u : Gal(New.Ω/F)) : (M_alg u).val 1 0 = 0 := by simp [M_alg, hM10 u]
          simp [x, map_mul, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10]; ring
        have hx01 : ((M g).val 0 0 - (M g).val 1 1) * (M g₀).val 0 1 - ((M g₀).val 0 0 - (M g₀).val 1 1) * (M g).val 0 1 = 0 := jK.injective <| by
          have h01 := congrFun (congrFun hx0 0) 1
          simp only [x, map_mul, Units.val_mul, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h01
          change jK ((M g).val 0 0) * jK ((M g₀).val 0 1) + jK ((M g).val 0 1) * jK ((M g₀).val 1 1) -
            (jK ((M g₀).val 0 0) * jK ((M g).val 0 1) + jK ((M g₀).val 0 1) * jK ((M g).val 1 1)) = 0 at h01
          simp only [map_sub, map_mul, map_zero]; linear_combination h01
        have hsub : (M g₀).val 1 1 - (M g₀).val 0 0 ≠ 0 := sub_ne_zero.mpr hg₀.symm
        rw [← sub_eq_zero, show (M g).val 0 0 * ((M g₀).val 0 1 / ((M g₀).val 1 1 - (M g₀).val 0 0)) + (M g).val 0 1 -
            (M g).val 1 1 * ((M g₀).val 0 1 / ((M g₀).val 1 1 - (M g₀).val 0 0)) =
            (((M g).val 0 0 - (M g).val 1 1) * (M g₀).val 0 1 - ((M g₀).val 0 0 - (M g₀).val 1 1) * (M g).val 0 1) /
              ((M g₀).val 1 1 - (M g₀).val 0 0) by field_simp [hsub]; ring, hx01, zero_div]
      · push Not at hdiff; refine ⟨0, fun g ↦ ?_⟩
        let x : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := (M_alg g).val - jK ((M g).val 0 0) • (M_alg 1).val
        have hx0 : x = 0 := hM_nd x (Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))) fun h ↦ by
          have h10 (u : Gal(New.Ω/F)) : (M_alg u).val 1 0 = 0 := by simp [M_alg, hM10 u]
          have h00 : (M_alg g).val 0 0 = jK ((M g).val 0 0) := rfl
          have h11 : (M_alg g).val 1 1 = jK ((M g).val 0 0) := by change jK ((M g).val 1 1) = _; rw [← hdiff g]
          simp [x, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, h10, h00, h11]
        have h01 : jK ((M g).val 0 1) = 0 := by simpa [x, M_alg] using congrFun (congrFun hx0 0) 1
        simp [jK.injective (h01.trans (map_zero jK).symm)]
    obtain ⟨c, hc⟩ := hc_ex
    let v₂ : Fin 2 → K' := c • e₁ + e₂; let W' : Submodule K' (Fin 2 → K') := K' ∙ v₂
    let Bmat : Matrix (Fin 2) (Fin 2) K' := Q.val * !![1, c; 0, 1]
    have hdetB : Bmat.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdetQ (by simp [Matrix.det_fin_two])
    let B : GL (Fin 2) K' := Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hdetB
    have hBe₁ : B.val *ᵥ ![1, 0] = e₁ := by ext i; fin_cases i <;> simp [B, Bmat, Q, Qmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hBv₂ : B.val *ᵥ ![0, 1] = v₂ := by ext i; fin_cases i <;> simp [B, Bmat, v₂, Q, Qmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    refine ⟨W', fun g x hx ↦ ?_, ?_⟩
    · obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hx; refine Submodule.mem_span_singleton.mpr ⟨β * (M g).val 1 1, ?_⟩
      have hv₂_Q : v₂ = Q.val *ᵥ ![c, 1] := by ext i; fin_cases i <;> simp [v₂, Q, Qmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      have hMv₂ : repMatrixK ρ g *ᵥ v₂ = (M g).val 1 1 • v₂ := by
        calc repMatrixK ρ g *ᵥ v₂ = Q.val *ᵥ ((M g).val *ᵥ ![c, 1]) := by
              rw [hv₂_Q, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
              rw [hM_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
          _ = Q.val *ᵥ ((M g).val 1 1 • ![c, 1]) := by
              congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM10 g]; exact hc g
          _ = (M g).val 1 1 • v₂ := by rw [Matrix.mulVec_smul, hv₂_Q]
      rw [Matrix.mulVec_smul, hMv₂, smul_smul, mul_comm β]
    · rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
      refine ⟨fun x ⟨hx1, hx2⟩ ↦ ?_, fun v _ ↦ ?_⟩
      · rw [hW_eq] at hx1; obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hx1; obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hx2
        have hBinv : α • (![1, 0] : Fin 2 → K') = β • (![0, 1] : Fin 2 → K') := by
          have := congrArg (B⁻¹.val *ᵥ ·) (hα.trans hβ.symm)
          rwa [Matrix.mulVec_smul, Matrix.mulVec_smul, ← hBe₁, ← hBv₂, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at this
        have hβ0 : β = 0 := by simpa using (congrFun hBinv 1).symm
        subst hβ0; simpa using hβ.symm
      · let w := B⁻¹.val *ᵥ v
        have hv : v = w 0 • e₁ + w 1 • v₂ := by
          have hw : w = w 0 • (![1, 0] : Fin 2 → K') + w 1 • (![0, 1] : Fin 2 → K') := by ext i; fin_cases i <;> simp
          have h1 := congrArg (B.val *ᵥ ·) hw
          rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBe₁, hBv₂, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
        rw [hv, hW_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)) (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
  · exact ⟨⊥, fun _ _ hx ↦ by simp_all, by rw [Submodule.eq_top_of_finrank_eq (S := W) (by rw [hdim, Module.finrank_fin_fun])]; exact isCompl_top_bot⟩

/-- Packages the descent of an odd, continuous, trace-nondegenerate `R : New.GalRep ℓ F (Fin 2)`
to an `IsAdicContinuousRep`, `IsSemisimpleGalRep` integral representation
`ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` preserving inertia, arithmetic Frobenius `trace`/`det`, and
`det(ρ c) = -1` for every complex conjugation `c`. -/
theorem exists_integral_semisimple_of_odd_arith {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {R : New.GalRep ℓ F (Fin 2)} (hR_cont : Continuous R) (hR_nd : New.IsTraceNondeg R)
    (htr : ∀ g : Gal(New.Ω/F), ∃ t : O', (R g).val.trace = j t)
    (hc_ex : ∃ c : Gal(New.Ω/F), New.IsComplexConj c ∧ c ^ 2 = 1)
    (hodd : ∀ c : Gal(New.Ω/F), New.IsComplexConj c →
      (R c : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = -1)
    {S : Set (New.FinPlace F)} {a d : New.FinPlace F → O'}
    (hgood : ∀ v : New.FinPlace F, v ∉ S →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧
        (∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
          (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
          (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (d v))) :
    ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) O',
      IsAdicContinuousRep ρ ∧
      IsSemisimpleGalRep ρ ∧
      (∀ v : New.FinPlace F, v ∉ S →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
          (∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            (ρ σ : Matrix (Fin 2) (Fin 2) O').trace = a v ∧
            (ρ σ : Matrix (Fin 2) (Fin 2) O').det = d v)) ∧
      (∀ c : Gal(New.Ω/F), New.IsComplexConj c →
        (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1) := by
  obtain ⟨c₀, hc₀_cc, hc₀_sq⟩ := hc_ex
  obtain ⟨ρ, P, hρ_cont, hP_eq⟩ := exists_integral_model_of_odd_general j R hR_cont hR_nd htr ⟨c₀, hc₀_sq, hodd c₀ hc₀_cc⟩
  have hρ_nd : New.IsTraceNondeg ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ) := isTraceNondeg_conj P hP_eq hR_nd
  have hinj : Function.Injective j := padicAlgHom_injective j
  have htr_eq : ∀ g, j ((ρ g : Matrix (Fin 2) (Fin 2) O').trace) = (R g).val.trace := fun g ↦ by
    have h1 := congrArg Matrix.trace (congrArg Units.val (hP_eq g))
    change ((ρ g : Matrix (Fin 2) (Fin 2) O').map j.toRingHom).trace = (P.val * (R g).val * P⁻¹.val).trace at h1
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at h1
    simpa [Matrix.trace, Fin.sum_univ_two, map_add] using h1
  have hdet_eq : ∀ g, j ((ρ g : Matrix (Fin 2) (Fin 2) O').det) = (R g).val.det := fun g ↦ by
    have h1 := (RingHom.map_det j.toRingHom (ρ g : Matrix (Fin 2) (Fin 2) O')).trans (congrArg Matrix.det (congrArg Units.val (hP_eq g)))
    rwa [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul] at h1
  refine ⟨ρ, hρ_cont, isSemisimpleGalRep_of_isTraceNondeg j hρ_nd, fun v hv A hA ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨hiner, hfrob⟩ := hgood v hv A hA
    refine ⟨fun g hg ↦ Units.ext (Matrix.ext fun i m ↦ hinj ?_), fun σ hσ ↦ ⟨hinj ((htr_eq σ).trans (hfrob σ hσ).1), hinj ((hdet_eq σ).trans (hfrob σ hσ).2)⟩⟩
    have h1 := congrArg (fun u : GL (Fin 2) (PadicAlgCl ℓ) ↦ u.val i m) (hP_eq g)
    change j ((ρ g : Matrix (Fin 2) (Fin 2) O') i m) = (P * R g * P⁻¹).val i m at h1
    rw [h1, hiner g hg, mul_one, mul_inv_cancel, Units.val_one]; by_cases him : i = m <;> simp [him, Matrix.one_apply]
  · exact hinj ((hdet_eq c).trans (by rw [hodd c hc, map_neg, map_one]))

end IntegralModelAndSemisimplicity

end Lib.HilbertGalois.Carayol
