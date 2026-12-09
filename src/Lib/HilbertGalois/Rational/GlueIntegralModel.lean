module

public import Lib.GaloisRep.Main.LocalConditions
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Lib.HilbertGalois.Rational.GlueFieldDescent
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit

/-!
# Odd 2D integral model construction over `GL₂(O')`

Combines `exists_field_descent_of_odd` with a compact `Gal(New.Ω/ℚ)`-invariant free rank-2
`O'`-lattice over the DVR `O'` to construct an `IsAdicContinuousRep` integral model
`ρ : Gal(New.Ω/ℚ) →* GL₂(O')`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Lib.BrumerStark
open scoped NumberField Matrix Topology

namespace Lib.HilbertGalois.Rational

/-- Odd 2D descent to `GL₂(O')`: `diag(1, -1)` descent to `FractionRing O'` + invariant DVR lattice. -/
theorem exists_integral_model_of_odd_padic_aux {ℓ : ℕ} [New.ThePrime ℓ] (_hℓ_odd : Odd ℓ)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    (R : New.GalRep ℓ ℚ (Fin 2)) (hR_cont : Continuous R) (hR_nd : New.IsTraceNondeg R)
    (htr : ∀ g : Gal(New.Ω/ℚ), ∃ t : O', (R g).val.trace = j t)
    (hodd : ∃ c : Gal(New.Ω/ℚ), c ^ 2 = 1 ∧ (R c).val.det = -1) :
    ∃ (ρ : Gal(New.Ω/ℚ) →* GL (Fin 2) O') (P : GL (Fin 2) (PadicAlgCl ℓ)),
      IsAdicContinuousRep ρ ∧
      ∀ g : Gal(New.Ω/ℚ), Matrix.GeneralLinearGroup.map j.toRingHom (ρ g) = P * R g * P⁻¹ := by
  classical
  let K' := FractionRing O'
  let jK : K' →+* PadicAlgCl ℓ := padicFracHom j
  obtain ⟨R_K, P₁, hP₁⟩ := exists_field_descent_of_odd j R hR_nd htr hodd
  have hRK_cont : Continuous (fun g : Gal(New.Ω/ℚ) ↦ (R_K g).val.map jK) := by
    have heq : (fun g : Gal(New.Ω/ℚ) ↦ (R_K g).val.map jK) =
        fun g ↦ P₁.val * (R g).val * P₁⁻¹.val := funext fun g ↦ by
      have := congrArg Units.val (hP₁ g); simpa using this
    rw [heq]
    have hRval : Continuous (fun g ↦ (R g).val) := Units.continuous_iff.mp hR_cont |>.1
    fun_prop
  have hRK_inv_cont : Continuous (fun g : Gal(New.Ω/ℚ) ↦ ((R_K g)⁻¹).val.map jK) := by
    have heq : (fun g : Gal(New.Ω/ℚ) ↦ ((R_K g)⁻¹).val.map jK) =
        (fun g ↦ (R_K g).val.map jK) ∘ Inv.inv := funext fun g ↦ by simp [← map_inv]
    rw [heq]; exact hRK_cont.comp continuous_inv
  let U : Subgroup Gal(New.Ω/ℚ) :=
    { carrier := {g | (∀ i m, ‖jK ((R_K g).val i m)‖ ≤ 1) ∧ (∀ i m, ‖jK (((R_K g)⁻¹).val i m)‖ ≤ 1)}
      one_mem' := ⟨fun i m ↦ by fin_cases i <;> fin_cases m <;> simp,
                   fun i m ↦ by fin_cases i <;> fin_cases m <;> simp⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨fun i m ↦ by
          rw [map_mul, Units.val_mul, Matrix.mul_apply, map_sum]
          refine norm_sum_le_of_forall _ _ zero_le_one fun k _ ↦ ?_
          rw [map_mul, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (ha.1 i k)).trans (hb.1 k m),
        fun i m ↦ by
          rw [map_mul, mul_inv_rev, Units.val_mul, Matrix.mul_apply, map_sum]
          refine norm_sum_le_of_forall _ _ zero_le_one fun k _ ↦ ?_
          rw [map_mul, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hb.2 i k)).trans (ha.2 k m)⟩
      inv_mem' := fun {a} ha ↦ ⟨by simpa [map_inv] using ha.2, by simpa [map_inv] using ha.1⟩ }
  have hU_open : IsOpen (U : Set Gal(New.Ω/ℚ)) := by
    have hball : IsOpen {z : PadicAlgCl ℓ | ‖z‖ ≤ 1} := by
      simpa [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : PadicAlgCl ℓ) one_ne_zero
    have h1 : IsOpen {g : Gal(New.Ω/ℚ) | ∀ i m : Fin 2, ‖jK ((R_K g).val i m)‖ ≤ 1} := by
      have : {g : Gal(New.Ω/ℚ) | ∀ i m : Fin 2, ‖jK ((R_K g).val i m)‖ ≤ 1} =
          ⋂ i : Fin 2, ⋂ m : Fin 2, (fun g ↦ jK ((R_K g).val i m)) ⁻¹' {z : PadicAlgCl ℓ | ‖z‖ ≤ 1} := by
        ext g; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun m ↦
        hball.preimage ((continuous_apply m).comp ((continuous_apply i).comp hRK_cont))
    have h2 : IsOpen {g : Gal(New.Ω/ℚ) | ∀ i m : Fin 2, ‖jK (((R_K g)⁻¹).val i m)‖ ≤ 1} := by
      have : {g : Gal(New.Ω/ℚ) | ∀ i m : Fin 2, ‖jK (((R_K g)⁻¹).val i m)‖ ≤ 1} =
          ⋂ i : Fin 2, ⋂ m : Fin 2, (fun g ↦ jK (((R_K g)⁻¹).val i m)) ⁻¹' {z : PadicAlgCl ℓ | ‖z‖ ≤ 1} := by
        ext g; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun m ↦
        hball.preimage ((continuous_apply m).comp ((continuous_apply i).comp hRK_inv_cont))
    exact h1.inter h2
  have hfin_quot : Finite (Gal(New.Ω/ℚ) ⧸ U) := by
    have : DiscreteTopology (Gal(New.Ω/ℚ) ⧸ U) := QuotientGroup.discreteTopology hU_open
    have : CompactSpace (Gal(New.Ω/ℚ) ⧸ U) := Quotient.compactSpace
    exact Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  let : Fintype (Gal(New.Ω/ℚ) ⧸ U) := Fintype.ofFinite _
  let reps : Finset Gal(New.Ω/ℚ) := (Finset.univ : Finset (Gal(New.Ω/ℚ) ⧸ U)).image Quotient.out
  have hreps_cover : ∀ g : Gal(New.Ω/ℚ), ∃ s ∈ reps, s⁻¹ * g ∈ U := fun g ↦ by
    refine ⟨(QuotientGroup.mk (s := U) g).out, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
  let gens : Finset (Fin 2 → K') :=
    reps.biUnion fun s ↦ (Finset.univ : Finset (Fin 2)).image fun i ↦ (R_K s).val *ᵥ Pi.single i 1
  let L : Submodule O' (Fin 2 → K') := Submodule.span O' (gens : Set (Fin 2 → K'))
  have hL_inv : ∀ g : Gal(New.Ω/ℚ), ∀ v ∈ L, (R_K g).val *ᵥ v ∈ L := fun g v hv ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [Matrix.mulVec_add]; exact L.add_mem ha hb)
      (fun c a _ ha ↦ by
        have : (R_K g).val *ᵥ (c • a) = c • ((R_K g).val *ᵥ a) := by
          ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
            Algebra.smul_def]; ring
        exact this ▸ L.smul_mem c ha) hv
    simp only [Finset.mem_coe, gens, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨s, _, i, rfl⟩ := hx
    obtain ⟨s', hs', hu⟩ := hreps_cover (g * s)
    let u := s'⁻¹ * (g * s)
    have hgs : g * s = s' * u := by simp [u]
    have hmul : (R_K g).val *ᵥ ((R_K s).val *ᵥ Pi.single i 1) =
        (R_K s').val *ᵥ ((R_K u).val *ᵥ Pi.single i 1) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
        ← map_mul, ← map_mul, hgs]
    rw [hmul]
    have hu_vec : (R_K u).val *ᵥ Pi.single i 1 = ∑ k : Fin 2, ((R_K u).val k i) • Pi.single k 1 := by
      ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hu_vec, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    obtain ⟨a, ha⟩ := (mem_range_algebraMap_iff_norm_le_one j ((R_K u).val k i)).mpr (hu.1 k i)
    have hsm : (R_K s').val *ᵥ (((R_K u).val k i) • Pi.single k 1) =
        a • ((R_K s').val *ᵥ Pi.single k 1) := by
      rw [Matrix.mulVec_smul, ← ha, IsScalarTower.algebraMap_smul K']
    rw [hsm]
    refine L.smul_mem a (Submodule.subset_span ?_)
    simp only [Finset.mem_coe, gens, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨s', hs', k, rfl⟩
  have hL_fin : Module.Finite O' L := Module.Finite.span_of_finite O' gens.finite_toSet
  have hL_free : Module.Free O' L := Module.free_of_finite_type_torsion_free'
  have hstd_in_L : ∀ i : Fin 2, ∃ c : O', c ≠ 0 ∧ c • (Pi.single i (1 : K') : Fin 2 → K') ∈ L := fun i ↦ by
    obtain ⟨s, hs, _⟩ := hreps_cover 1
    have h1 : (R_K s⁻¹).val *ᵥ ((R_K s).val *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        Matrix.one_mulVec]
    have hmem_s : (R_K s).val *ᵥ Pi.single i 1 ∈ L := by
      refine Submodule.subset_span ?_
      simp only [Finset.mem_coe, gens, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨s, hs, i, rfl⟩
    have hmem1 := hL_inv s⁻¹ _ hmem_s
    rw [h1] at hmem1
    exact ⟨1, one_ne_zero, by simpa using hmem1⟩
  have hL_rank : Module.finrank O' L = 2 := by
    have hle : Module.finrank O' L ≤ 2 := by
      have h1 := Submodule.finrank_le (R := K') (M := Fin 2 → K') (Submodule.span K' (L : Set (Fin 2 → K')))
      rw [Module.finrank_fin_fun] at h1
      have h2 : Module.finrank O' L = Module.finrank K' (Submodule.span K' (L : Set (Fin 2 → K'))) := by
        let bL := Module.Free.chooseBasis O' L
        have hli : LinearIndependent K' (fun i ↦ (bL i : Fin 2 → K')) := by
          rw [linearIndependent_iff']
          intro s c hsum i hi
          have hden : ∃ d : O', d ≠ 0 ∧ ∀ k ∈ s, ∃ a : O', algebraMap O' K' a = algebraMap O' K' d * c k := by
            obtain ⟨⟨d, hd⟩, hdm⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O') (s.image c)
            refine ⟨d, nonZeroDivisors.ne_zero hd, fun k hk ↦ ?_⟩
            obtain ⟨a, ha⟩ := hdm (c k) (Finset.mem_image_of_mem c hk)
            exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
          obtain ⟨d, hd0, hda⟩ := hden
          choose a ha using hda
          have hsum' : ∑ k ∈ s, (if h : k ∈ s then a k h else 0) • bL k = 0 := by
            apply Subtype.ext
            simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
            have hscale := congrArg (algebraMap O' K' d • ·) hsum
            rw [smul_zero, Finset.smul_sum] at hscale
            rw [← hscale]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp only [hk, ↓reduceDIte]
            rw [← IsScalarTower.algebraMap_smul K', ha k hk, smul_smul]
          have hzero := (linearIndependent_iff'.mp bL.linearIndependent) s
            (fun k ↦ if h : k ∈ s then a k h else 0) hsum' i hi
          simp only [hi, ↓reduceDIte] at hzero
          have hd_ne : algebraMap O' K' d ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr hd0
          have hmul0 := ha i hi
          rw [hzero, map_zero] at hmul0
          exact (mul_eq_zero.mp hmul0.symm).resolve_left hd_ne
        have hsp : Submodule.span K' (Set.range fun i ↦ (bL i : Fin 2 → K')) =
            Submodule.span K' (L : Set (Fin 2 → K')) := by
          apply le_antisymm
          · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Submodule.subset_span (bL i).2)
          · refine Submodule.span_le.mpr fun x hx ↦ ?_
            have hcoe := congrArg Subtype.val (bL.sum_repr ⟨x, hx⟩).symm
            simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
            rw [hcoe]
            refine Submodule.sum_mem _ fun i _ ↦ ?_
            rw [← IsScalarTower.algebraMap_smul (R := O') K']
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [Module.finrank_eq_card_chooseBasisIndex, ← hsp, finrank_span_eq_card hli]
      omega
    have hge : 2 ≤ Module.finrank O' L := by
      have htop : Submodule.span K' (L : Set (Fin 2 → K')) = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
          ext i; fin_cases i <;> simp
        have hsingle : ∀ i : Fin 2, Pi.single i (1 : K') ∈ Submodule.span K' (L : Set (Fin 2 → K')) := fun i ↦ by
          obtain ⟨c, hc0, hcL⟩ := hstd_in_L i
          have hc_ne : algebraMap O' K' c ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr hc0
          have hmem := Submodule.smul_mem _ (algebraMap O' K' c)⁻¹ (Submodule.subset_span hcL)
          rwa [← IsScalarTower.algebraMap_smul (R := O') K' c, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmem
        rw [hv]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hsingle 0)) (Submodule.smul_mem _ _ (hsingle 1))
      let bL := Module.Free.chooseBasis O' L
      have hcard : 2 ≤ Fintype.card (Module.Free.ChooseBasisIndex O' L) := by
        have hsp : Submodule.span K' (Set.range fun i ↦ (bL i : Fin 2 → K')) = ⊤ := by
          rw [← htop]; apply le_antisymm
          · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ Submodule.subset_span (bL i).2)
          · refine Submodule.span_le.mpr fun x hx ↦ ?_
            have hcoe := congrArg Subtype.val (bL.sum_repr ⟨x, hx⟩).symm
            simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
            rw [hcoe]
            refine Submodule.sum_mem _ fun i _ ↦ ?_
            rw [← IsScalarTower.algebraMap_smul (R := O') K']
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have h2 : Module.finrank K' (Fin 2 → K') ≤ (Finset.univ.image fun i ↦ (bL i : Fin 2 → K')).card := by
          rw [← finrank_top K' (Fin 2 → K'), ← hsp]
          simpa [Set.toFinset_range] using finrank_span_le_card (R := K') (Set.range fun i ↦ (bL i : Fin 2 → K'))
        have h3 := h2.trans Finset.card_image_le
        simpa [Module.finrank_fin_fun] using h3
      rwa [Module.finrank_eq_card_chooseBasisIndex]
    omega
  let bL : Module.Basis (Fin 2) O' L := Module.finBasisOfFinrankEq O' L hL_rank
  let Bmat : Matrix (Fin 2) (Fin 2) K' := Matrix.of fun i m ↦ (bL m : Fin 2 → K') i
  have hdetB : Bmat.det ≠ 0 := by
    intro hd
    have hli : LinearIndependent K' (fun m : Fin 2 ↦ (bL m : Fin 2 → K')) := by
      have hsp : Submodule.span K' (Set.range fun m : Fin 2 ↦ (bL m : Fin 2 → K')) = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
          ext i; fin_cases i <;> simp
        have hsingle : ∀ i : Fin 2, Pi.single i (1 : K') ∈
            Submodule.span K' (Set.range fun m : Fin 2 ↦ (bL m : Fin 2 → K')) := fun i ↦ by
          obtain ⟨c, hc0, hcL⟩ := hstd_in_L i
          have hc_ne : algebraMap O' K' c ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr hc0
          have hmem : c • Pi.single i (1 : K') ∈
              Submodule.span K' (Set.range fun m : Fin 2 ↦ (bL m : Fin 2 → K')) := by
            have hcoe := congrArg Subtype.val (bL.sum_repr ⟨_, hcL⟩).symm
            simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
            rw [hcoe]
            refine Submodule.sum_mem _ fun m _ ↦ ?_
            rw [← IsScalarTower.algebraMap_smul (R := O') K']
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
          have hinv := Submodule.smul_mem _ (algebraMap O' K' c)⁻¹ hmem
          rwa [← IsScalarTower.algebraMap_smul (R := O') K' c, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
        rw [hv]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hsingle 0)) (Submodule.smul_mem _ _ (hsingle 1))
      exact linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hsp.symm) (by simp)
    obtain ⟨w, hw0, hBw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hsum0 : ∑ m : Fin 2, w m • (bL m : Fin 2 → K') = 0 := by
      ext i; simpa [Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hBw i
    exact hw0 (funext (Fintype.linearIndependent_iff.mp hli w hsum0))
  let B : GL (Fin 2) K' := Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hdetB
  let actL : Gal(New.Ω/ℚ) →* (L ≃ₗ[O'] L) :=
    { toFun := fun g ↦
        { toFun := fun v ↦ ⟨(R_K g).val *ᵥ v.1, hL_inv g v.1 v.2⟩
          invFun := fun v ↦ ⟨(R_K g⁻¹).val *ᵥ v.1, hL_inv g⁻¹ v.1 v.2⟩
          left_inv := fun v ↦ Subtype.ext (by
            dsimp only
            rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
              Units.val_one, Matrix.one_mulVec])
          right_inv := fun v ↦ Subtype.ext (by
            dsimp only
            rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
              Units.val_one, Matrix.one_mulVec])
          map_add' := fun a b ↦ Subtype.ext (by
            change (R_K g).val *ᵥ (a.1 + b.1) = (R_K g).val *ᵥ a.1 + (R_K g).val *ᵥ b.1
            exact Matrix.mulVec_add _ _ _)
          map_smul' := fun c a ↦ Subtype.ext (by
            change (R_K g).val *ᵥ (c • a.1) = c • ((R_K g).val *ᵥ a.1)
            ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
              Algebra.smul_def]; ring) }
      map_one' := LinearEquiv.ext fun v ↦ Subtype.ext (by simp)
      map_mul' := fun g h ↦ LinearEquiv.ext fun v ↦ Subtype.ext (by
        change (R_K (g * h)).val *ᵥ v.1 = (R_K g).val *ᵥ ((R_K h).val *ᵥ v.1)
        rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]) }
  let matL : Gal(New.Ω/ℚ) → Matrix (Fin 2) (Fin 2) O' :=
    fun g ↦ LinearMap.toMatrix bL bL (actL g).toLinearMap
  have hmatL_one : matL 1 = 1 := by
    change LinearMap.toMatrix bL bL ((actL 1).toLinearMap) = 1
    rw [map_one]; exact LinearMap.toMatrix_id bL
  have hmatL_mul : ∀ g h, matL (g * h) = matL g * matL h := fun g h ↦ by
    change LinearMap.toMatrix bL bL ((actL (g * h)).toLinearMap) =
      LinearMap.toMatrix bL bL ((actL g).toLinearMap) * LinearMap.toMatrix bL bL ((actL h).toLinearMap)
    rw [map_mul]
    exact LinearMap.toMatrix_comp bL bL bL (actL g).toLinearMap (actL h).toLinearMap
  let ρ : Gal(New.Ω/ℚ) →* GL (Fin 2) O' :=
    { toFun := fun g ↦ ⟨matL g, matL g⁻¹,
        by rw [← hmatL_mul, mul_inv_cancel, hmatL_one],
        by rw [← hmatL_mul, inv_mul_cancel, hmatL_one]⟩
      map_one' := Units.ext hmatL_one
      map_mul' := fun g h ↦ Units.ext (hmatL_mul g h) }
  have hρ_conj : ∀ g : Gal(New.Ω/ℚ),
      (ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K') = (B⁻¹ * R_K g * B).val := fun g ↦ by
    have hmul : B.val * ((ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K')) =
        (R_K g).val * B.val := by
      ext i m
      have hev := congrArg (fun v : L ↦ (v : Fin 2 → K') i) (bL.sum_repr (actL g (bL m)))
      have hmat : ∀ k, bL.repr (actL g (bL m)) k = (ρ g : Matrix (Fin 2) (Fin 2) O') k m := fun k ↦
        (LinearMap.toMatrix_apply bL bL (actL g).toLinearMap k m).symm
      simp only [Fin.sum_univ_two, hmat, Submodule.coe_add, SetLike.val_smul, Pi.add_apply,
        Pi.smul_apply] at hev
      simp only [Algebra.smul_def] at hev
      change (Bmat * ((ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K'))) i m =
        ((R_K g).val * Bmat) i m
      simp only [Bmat, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Fin.sum_univ_two]
      have hact : ((actL g (bL m) : L) : Fin 2 → K') i =
          (R_K g).val i 0 * (bL m : Fin 2 → K') 0 + (R_K g).val i 1 * (bL m : Fin 2 → K') 1 := by
        change ((R_K g).val *ᵥ (bL m : Fin 2 → K')) i = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hact] at hev
      linear_combination hev
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc B⁻¹.val, ← hmul, ← Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  let P : GL (Fin 2) (PadicAlgCl ℓ) := (Matrix.GeneralLinearGroup.map jK B)⁻¹ * P₁
  have hP_eq : ∀ g : Gal(New.Ω/ℚ),
      Matrix.GeneralLinearGroup.map j.toRingHom (ρ g) = P * R g * P⁻¹ := fun g ↦ by
    apply Units.ext
    have h1 : (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val =
        ((ρ g : Matrix (Fin 2) (Fin 2) O').map (algebraMap O' K')).map jK := by
      ext i m; simp [jK, padicFracHom, IsFractionRing.lift_algebraMap]
    have hBinv : (B⁻¹).val.map jK = ((Matrix.GeneralLinearGroup.map jK B)⁻¹).val :=
      congrArg Units.val (map_inv (Matrix.GeneralLinearGroup.map jK) B)
    have hP₁g : (R_K g).val.map jK = (P₁ * R g * P₁⁻¹).val := congrArg Units.val (hP₁ g)
    rw [h1, hρ_conj g, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, hBinv, hP₁g]
    have hBval : B.val.map jK = (Matrix.GeneralLinearGroup.map jK B).val := rfl
    rw [hBval]
    simp only [P, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]
  refine ⟨ρ, P, ?_, hP_eq⟩
  obtain ⟨π, hπ, _, hπ_lt⟩ := exists_uniformizer_norm_lt_one j
  have hρ_cont : Continuous (fun g : Gal(New.Ω/ℚ) ↦ (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val) := by
    have heq : (fun g : Gal(New.Ω/ℚ) ↦ (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val) =
        fun g ↦ P.val * (R g).val * P⁻¹.val := funext fun g ↦ congrArg Units.val (hP_eq g)
    rw [heq]
    have hRval : Continuous (fun g ↦ (R g).val) := Units.continuous_iff.mp hR_cont |>.1
    fun_prop
  intro n
  have hpos : ‖j π‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr fun h0 ↦
    hπ.ne_zero (padicAlgHom_injective j (by simpa using h0)))
  have hball : IsOpen {z : PadicAlgCl ℓ | ‖z - 1‖ ≤ ‖j π‖ ^ n} := by
    simpa [Metric.closedBall, dist_eq_norm] using IsUltrametricDist.isOpen_closedBall (1 : PadicAlgCl ℓ) hpos
  have hball0 : IsOpen {z : PadicAlgCl ℓ | ‖z‖ ≤ ‖j π‖ ^ n} := by
    simpa [Metric.closedBall, dist_zero_right] using IsUltrametricDist.isOpen_closedBall (0 : PadicAlgCl ℓ) hpos
  have heq_set : {g : Gal(New.Ω/ℚ) | ∀ i m : Fin 2,
      (ρ g : Matrix (Fin 2) (Fin 2) O') i m - (1 : Matrix (Fin 2) (Fin 2) O') i m ∈
        IsLocalRing.maximalIdeal O' ^ n} =
      ⋂ i : Fin 2, ⋂ m : Fin 2,
        (fun g ↦ (Matrix.GeneralLinearGroup.map j.toRingHom (ρ g)).val i m) ⁻¹'
          (if i = m then {z : PadicAlgCl ℓ | ‖z - 1‖ ≤ ‖j π‖ ^ n}
           else {z : PadicAlgCl ℓ | ‖z‖ ≤ ‖j π‖ ^ n}) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      mem_maximalIdeal_pow_iff_norm_le j hπ hπ_lt n]
    refine forall₂_congr fun i m ↦ ?_
    by_cases him : i = m
    · subst him; simp [Matrix.one_apply_eq]
    · simp [him, Matrix.one_apply_ne]
  rw [heq_set]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun m ↦ ?_
  split_ifs
  · exact hball.preimage ((continuous_apply m).comp ((continuous_apply i).comp hρ_cont))
  · exact hball0.preimage ((continuous_apply m).comp ((continuous_apply i).comp hρ_cont))

end Lib.HilbertGalois.Rational
