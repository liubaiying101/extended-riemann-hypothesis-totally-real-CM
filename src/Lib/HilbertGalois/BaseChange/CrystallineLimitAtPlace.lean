module

public import Lib.GaloisRep.Main.Defs
public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Interface.WildOrdinarity
public import Lib.HilbertGalois.Rational.GlueHelpers
public import Lib.PadicHodge.Limit.TraceLimit
import Lib.ClassField.Global.Chebotarev
import Lib.HilbertGalois.BaseChange.CrystallineLimitAtPlaceAux
import Lib.HilbertGalois.BaseChange.IwahoriSphericalLift
import Lib.HilbertGalois.BaseChange.SiblingPlaceCofinite
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Lib.HilbertGalois.Carayol.FieldOddDescent
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Crystalline limit, Hodge–Tate jumps, and Frobenius polynomial at a spherical place `v ∣ ℓ`

Applies `IwahoriSphericalLift.spherical_lift_of_iwahori_ordinary`,
`QuaternionJLProp.definite_to_indefinite_congruence` (including the `u ∉ S` clause with nonzero
scalars `b_T, b_S`), `CarayolSplitPrimeShimuraProp`, and `New.GaloisRep.local_clauses_of_trace_limit` directly
to the dualized geometric-Frobenius representation `R_geom = dualGL2 ∘ (map j ∘ ρ)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Rational
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section CrystallineLimit

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

private lemma continuous_dualGL2 {ℓ : ℕ} [Fact ℓ.Prime] : Continuous (dualGL2 (R := PadicAlgCl ℓ)) :=
  have hv : Continuous (Units.val : GL (Fin 2) (PadicAlgCl ℓ) → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := Units.continuous_val
  Units.continuous_iff.mpr
    ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp ((continuous_apply j).comp (hv.comp continuous_inv)),
     continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp ((continuous_apply j).comp hv)⟩

private lemma isTraceNondeg_dualGL2 {k G : Type} [Field k] [Group G] {r : G →* GL (Fin 2) k}
    (hr : New.IsTraceNondeg r) : New.IsTraceNondeg (dualGL2.comp r) := fun x hx htr ↦ by
  let T : Matrix (Fin 2) (Fin 2) k →ₗ[k] Matrix (Fin 2) (Fin 2) k :=
    ⟨⟨Matrix.transpose, Matrix.transpose_add⟩, fun c M ↦ Matrix.transpose_smul c M⟩
  have hxT : xᵀ ∈ Submodule.span k (Set.range fun g : G ↦ (r g : Matrix (Fin 2) (Fin 2) k)) :=
    Submodule.span_mono (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g⁻¹, by dsimp [T, dualGL2]; rw [Matrix.transpose_transpose, ← map_inv]⟩)
      ((Submodule.map_span T _).symm ▸ Submodule.mem_map_of_mem hx)
  simpa using congrArg Matrix.transpose <| hr xᵀ hxT fun g ↦ by
    have hg : ((dualGL2 (r g⁻¹)).valᵀ * xᵀ).trace = 0 := by rw [← Matrix.transpose_mul, Matrix.trace_transpose]; exact htr g⁻¹
    rwa [show (dualGL2 (r g⁻¹)).valᵀ = (r g).val from by dsimp [dualGL2]; rw [Matrix.transpose_transpose, ← map_inv, inv_inv],
      Matrix.trace_mul_comm] at hg

private lemma det_col_ne_zero {K : Type*} [Field K] {u v : Fin 2 → K}
    (hu : u ≠ 0) (hlin : ∀ c : K, v ≠ c • u) : (!![u 0, v 0; u 1, v 1] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
  intro hd; have hcol : u 0 * v 1 - v 0 * u 1 = 0 := by simpa [Matrix.det_fin_two, mul_comm] using hd
  rcases eq_or_ne (u 0) 0 with h0 | h0
  · have h1 : u 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> assumption)
    exact hlin (v 1 / u 1) (by ext i; fin_cases i; simp [h0, (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [h0] using hcol))).resolve_right h1]; simp [div_mul_cancel₀ _ h1])
  · exact hlin (v 0 / u 0) (by ext i; fin_cases i; simp [div_mul_cancel₀ _ h0]; change v 1 = (v 0 / u 0) * u 1; rw [div_mul_eq_mul_div, eq_comm, div_eq_iff h0]; linear_combination -hcol)

private lemma span_col_basis {K : Type*} [Field K] {u v : Fin 2 → K}
    (Q : GL (Fin 2) K) (hQ : Q.val = !![u 0, v 0; u 1, v 1]) (w : Fin 2 → K) : ∃ a b : K, w = a • u + b • v := by
  let c := Q⁻¹.val *ᵥ w; refine ⟨c 0, c 1, ?_⟩
  have h1 : Q.val *ᵥ c = w := by dsimp [c]; rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rw [← h1, hQ]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma isTraceNondeg_repMatrixK_of_isSemisimple {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_ss : IsSemisimpleGalRep ρ) :
    New.IsTraceNondeg ((Matrix.GeneralLinearGroup.map (algebraMap O' (FractionRing O'))).comp ρ) := by
  let K' := FractionRing O'; have : CharZero K' := RingHom.charZero (padicFracHom j)
  let ρK : Gal(New.Ω/F) →* GL (Fin 2) K' := (Matrix.GeneralLinearGroup.map (algebraMap O' K')).comp ρ
  intro y hy_span hy_tr; by_contra hy0
  have htr_span : ∀ z ∈ Submodule.span K' (Set.range fun g : Gal(New.Ω/F) ↦ (ρK g).val), (y * z).trace = 0 := fun z hz ↦ by
    refine Submodule.span_induction (fun w hw ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add, Matrix.trace_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [mul_smul_comm, Matrix.trace_smul, ha, smul_zero]) hz; obtain ⟨g, rfl⟩ := hw; exact hy_tr g
  have h1 : y 0 0 + y 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr_span 1 (Submodule.subset_span ⟨1, by simp⟩)
  have h2 : (y * y) 0 0 + (y * y) 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr_span y hy_span
  have hdet0 : y.det = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h2; rw [Matrix.det_fin_two]
    exact mul_left_cancel₀ (two_ne_zero (α := K')) (by linear_combination (y 0 0 + y 1 1) * h1 - h2)
  have hysq : y * y = 0 := by
    ext i m; have hd : y 0 0 * y 1 1 - y 0 1 * y 1 0 = 0 := by rwa [Matrix.det_fin_two] at hdet0
    fin_cases i <;> fin_cases m <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination y 0 0 * h1 - hd | linear_combination y 0 1 * h1 | linear_combination y 1 0 * h1 | linear_combination y 1 1 * h1 - hd
  obtain ⟨e₂, he₁0⟩ : ∃ v : Fin 2 → K', y *ᵥ v ≠ 0 := by
    by_contra hall; push Not at hall; apply hy0; ext i m; simpa [Matrix.mulVec_single] using congrFun (hall (Pi.single m 1)) i
  let e₁ : Fin 2 → K' := y *ᵥ e₂; have hye₁ : y *ᵥ e₁ = 0 := by dsimp [e₁]; rw [Matrix.mulVec_mulVec, hysq, Matrix.zero_mulVec]
  let P := Matrix.GeneralLinearGroup.mkOfDetNeZero !![e₁ 0, e₂ 0; e₁ 1, e₂ 1]
    (det_col_ne_zero he₁0 fun c hc ↦ he₁0 (by rw [hc, Matrix.mulVec_smul, hye₁, smul_zero]))
  have hPy : P⁻¹.val * y * P.val = !![0, 1; 0, 0] := by
    have hmul : y * P.val = P.val * !![0, 1; 0, 0] := by
      ext i m; fin_cases i <;> fin_cases m <;> dsimp <;>
        first | simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hye₁ 0
              | simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hye₁ 1
              | simp [P, e₁, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  let W : Submodule K' (Fin 2 → K') := Submodule.span K' {e₁}
  have hW : ∀ g : Gal(New.Ω/F), ∀ x ∈ W, repMatrixK ρ g *ᵥ x ∈ W := fun g x hx ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; rw [Matrix.mulVec_smul]; refine Submodule.smul_mem W a ?_
    let M : Matrix (Fin 2) (Fin 2) K' := (P⁻¹ * ρK g * P).val
    have h10 : M 1 0 = 0 := by
      have htr0 : ((P⁻¹.val * y * P.val) * M).trace = 0 := by
        have heq : (P⁻¹.val * y * P.val) * M = P⁻¹.val * (y * (ρK g).val) * P.val := by
          simp only [M, Units.val_mul, Matrix.mul_assoc]; congr 1
          rw [← Matrix.mul_assoc P.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
        rw [heq, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]; exact hy_tr g
      rw [hPy] at htr0; simpa [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using htr0
    have he1_P : e₁ = P.val *ᵥ ![1, 0] := by ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hvec : M *ᵥ ![1, 0] = M 0 0 • ![1, 0] := by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
    rw [show repMatrixK ρ g *ᵥ e₁ = M 0 0 • e₁ from calc
      repMatrixK ρ g *ᵥ e₁ = (P.val * P⁻¹.val) *ᵥ ((ρK g).val *ᵥ (P.val *ᵥ ![1, 0])) := by
        rw [← he1_P, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]; rfl
      _ = P.val *ᵥ (M *ᵥ ![1, 0]) := by simp only [M, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = M 0 0 • e₁ := by rw [hvec, Matrix.mulVec_smul, ← he1_P]]
    exact Submodule.smul_mem W _ (Submodule.subset_span rfl)
  obtain ⟨W', hW', hcompl⟩ := hρ_ss W hW
  obtain ⟨v', hv'W', hv'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((by rw [← sup_bot_eq W, ← hbot, hcompl.sup_eq_top] : W = ⊤) ▸ Submodule.mem_top : e₂ ∈ W)
    exact he₁0 (by rw [← hc, Matrix.mulVec_smul, hye₁, smul_zero])
  have hy_W' : y *ᵥ v' ∈ W' := by
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by rw [Matrix.add_mulVec]; exact Submodule.add_mem W' ha hb)
      (fun c a _ ha ↦ by rw [Matrix.smul_mulVec]; exact Submodule.smul_mem W' c ha) hy_span; obtain ⟨g, rfl⟩ := hz; exact hW' g v' hv'W'
  have hyv' : y *ᵥ v' = 0 := by
    obtain ⟨a, b, hab⟩ := span_col_basis P rfl v'
    have hy_W : y *ᵥ v' ∈ W := by rw [hab, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hye₁, smul_zero, zero_add]; exact Submodule.smul_mem W b (Submodule.subset_span rfl)
    have hmem : y *ᵥ v' ∈ W ⊓ W' := ⟨hy_W, hy_W'⟩; rwa [hcompl.inf_eq_bot] at hmem
  let Q := Matrix.GeneralLinearGroup.mkOfDetNeZero !![e₁ 0, v' 0; e₁ 1, v' 1]
    (det_col_ne_zero he₁0 fun c hc ↦ hv'0 (by have hmem : v' ∈ W ⊓ W' := ⟨hc ▸ Submodule.smul_mem W c (Submodule.subset_span rfl), hv'W'⟩; rwa [hcompl.inf_eq_bot] at hmem))
  obtain ⟨c₁, c₂, hc₂⟩ := span_col_basis Q rfl e₂
  exact he₁0 (by rw [hc₂, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hye₁, hyv', smul_zero, smul_zero, add_zero])

/-- In characteristic `0`, a semisimple `O'`-representation `ρ` (`IsSemisimpleGalRep ρ`) yields a
trace-nondegenerate dualized geometric-Frobenius representation `R_geom : New.GalRep ℓ F (Fin 2)`. -/
theorem isTraceNondeg_dualGL2_of_isSemisimpleGalRep {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_ss : IsSemisimpleGalRep ρ) :
    New.IsTraceNondeg (dualGL2.comp ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ)) := by
  refine isTraceNondeg_dualGL2 ?_
  let K' := FractionRing O'; let jK : K' →+* PadicAlgCl ℓ := padicFracHom j
  let ρK : Gal(New.Ω/F) →* GL (Fin 2) K' := (Matrix.GeneralLinearGroup.map (algebraMap O' K')).comp ρ
  have hρK_nd : New.IsTraceNondeg ρK := isTraceNondeg_repMatrixK_of_isSemisimple j hρ_ss
  have hmap (g) : ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ g).val = (ρK g).val.map jK := by
    ext i m; simp [ρK, jK, padicFracHom, IsFractionRing.lift_algebraMap]
  let A_K := Submodule.span K' (Set.range fun g : Gal(New.Ω/F) ↦ (ρK g).val)
  let b := Module.finBasis K' A_K; let n := Module.finrank K' A_K
  intro x hx htr
  have hx_span : x ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun a : Fin n ↦ (b a).1.map jK) := by
    refine Submodule.span_le.mpr ?_ hx; rintro _ ⟨g, rfl⟩
    let c := b.repr ⟨(ρK g).val, Submodule.subset_span ⟨g, rfl⟩⟩
    have hrep : (ρK g).val = ∑ a : Fin n, c a • (b a).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b.sum_repr ⟨(ρK g).val, Submodule.subset_span ⟨g, rfl⟩⟩).symm
    dsimp only; rw [hmap g, hrep, show (∑ a : Fin n, c a • (b a).1).map jK = ∑ a : Fin n, jK (c a) • (b a).1.map jK by
      ext i m; simp [Matrix.sum_apply, map_sum, map_mul]]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_range_iff_exists_fun (PadicAlgCl ℓ) |>.mp hx_span
  let φ (g : Gal(New.Ω/F)) : (Fin n → K') →ₗ[K'] K' :=
    ⟨⟨fun c ↦ ((∑ a : Fin n, c a • (b a).1) * (ρK g).val).trace, fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib, add_mul, Matrix.trace_add]⟩,
      fun s c ↦ by dsimp; simp only [smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul, Matrix.trace_smul]⟩
  have hker : ⨅ g : Gal(New.Ω/F), LinearMap.ker (φ g) = ⊥ := by
    rw [eq_bot_iff]; intro c hc
    have hsum0 := hρK_nd _ (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (b a).2) fun g ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hc g)
    ext a; exact Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext (by simpa using hsum0)) a
  have hlam0 (i : Fin n) : lam i = 0 := by
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (FiniteDimensional.mem_span_of_iInf_ker_le_ker (hker ▸ bot_le) :
      (LinearMap.proj i : (Fin n → K') →ₗ[K'] K') ∈ Submodule.span K' (Set.range φ))
    have h_entry (a : Fin n) : f.sum (fun g cg ↦ cg * ((b a).1 * (ρK g).val).trace) = (Pi.single a (1 : K') : Fin n → K') i := by
      simpa [φ] using LinearMap.congr_fun hf (Pi.single a (1 : K'))
    have h_sum_tr (g) : ∑ a : Fin n, lam a * jK (((b a).1 * (ρK g).val).trace) = 0 := by
      have hg_tr := htr g; rw [← hlam, hmap] at hg_tr
      have htr_m (a : Fin n) : ((b a).1.map jK * (ρK g).val.map jK).trace = jK (((b a).1 * (ρK g).val).trace) := by simp [Matrix.trace, Matrix.mul_apply, map_mul]
      simpa [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, htr_m] using hg_tr
    calc lam i = ∑ a : Fin n, lam a * jK ((Pi.single a (1 : K') : Fin n → K') i) := by simp [Pi.single_apply]
      _ = ∑ a : Fin n, lam a * f.sum fun g cg ↦ jK cg * jK (((b a).1 * (ρK g).val).trace) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [← h_entry a, map_finsuppSum]; simp only [map_mul]
      _ = f.sum fun g cg ↦ jK cg * ∑ a : Fin n, lam a * jK (((b a).1 * (ρK g).val).trace) := by
          simp only [Finsupp.sum, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      _ = 0 := by simp [h_sum_tr]
  simp [← hlam, hlam0]

omit [NumberField F] in
private lemma polyKillsAt_C_mul {ℓ : ℕ} [New.ThePrime ℓ] {r : New.GalRep ℓ F (Fin 2)} {A : New.ClosurePlace}
    {σ : Gal(New.Ω/F)} {P : (PadicAlgCl ℓ)[X]} (b : PadicAlgCl ℓ) (h : New.GaloisRep.PolyKillsAt r A σ P) :
    New.GaloisRep.PolyKillsAt r A σ (C b * P) := by
  refine ⟨fun hA ↦ by simp [h.1 hA], fun {L hs k} hw ↦ ⟨(h.2 hw).1, ?_⟩⟩
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (le_max_left (C b * P).natDegree P.natDegree))]
  simp_rw [coeff_C_mul, map_mul, mul_assoc]; rw [← Finset.mul_sum, ← eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (le_max_right _ _)), (h.2 hw).2, mul_zero]

omit [NumberField F] in
private lemma scale_mem_approxiMonoid {ℓ : ℕ} [New.ThePrime ℓ] {ι : Type}
    {N : Submonoid (PadicAlgCl ℓ × (ι → PadicAlgCl ℓ))} (h_diag : ∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N)
    {a_v : PadicAlgCl ℓ} {a_i : ι → PadicAlgCl ℓ} (hb : ∃ b₀ : PadicAlgCl ℓ, b₀ ≠ 0 ∧ (b₀ * a_v, fun i ↦ b₀ * a_i i) ∈ N) :
    ∃ b : PadicAlgCl ℓ, b ≠ 0 ∧ ‖b‖ ≤ 1 ∧ (b * a_v, fun i ↦ b * a_i i) ∈ N := by
  obtain ⟨b₀, hb0, hbmem⟩ := hb
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖(ℓ : PadicAlgCl ℓ) ^ m * b₀‖ ≤ 1 := by
    by_cases hx : ‖b₀‖ ≤ 1; exact ⟨0, by simpa using hx⟩
    have hpos : 0 < ‖b₀‖ := lt_trans zero_lt_one (not_le.mp hx)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos) (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : ℓ.Prime).one_lt))
    refine ⟨m, ?_⟩; rw [norm_mul, norm_pow, New.norm_p_eq_inv]; exact (mul_le_mul_of_nonneg_right hm.le hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')
  have hpm : ‖(ℓ : PadicAlgCl ℓ) ^ m‖ ≤ 1 := by simpa using New.norm_le_one_of_isIntegral (Int.castRingHom (PadicAlgCl ℓ)) (isIntegral_natCast (ℓ ^ m))
  refine ⟨(ℓ : PadicAlgCl ℓ) ^ m * b₀, mul_ne_zero (pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)) hb0, hm, ?_⟩
  rw [show ((ℓ : PadicAlgCl ℓ) ^ m * b₀ * a_v, fun i ↦ (ℓ : PadicAlgCl ℓ) ^ m * b₀ * a_i i) =
    ((ℓ : PadicAlgCl ℓ) ^ m, fun _ ↦ (ℓ : PadicAlgCl ℓ) ^ m) * (b₀ * a_v, fun i ↦ b₀ * a_i i) from
    Prod.ext (by simp [mul_assoc]) (funext fun i ↦ by simp [mul_assoc])]
  exact N.mul_mem (h_diag _ hpm) hbmem

/-- Helper applying `New.GaloisRep.local_clauses_of_trace_limit` to an approximating monoid `(s, c, N)`
with scaled `b_T, b_S ≠ 0` Frobenius coefficients at a place `A` above `v ∣ ℓ`. -/
theorem local_clauses_of_scaled_approxiMonoid {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {k : ℕ} {v : New.FinPlace F} {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    {R_geom : New.GalRep ℓ F (Fin 2)} (hR_cont : Continuous R_geom)
    (hR_nd : New.IsTraceNondeg R_geom)
    {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ))}
    (h_apx : New.IsApproximatingMonoid s c N)
    (h_diag : ∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N)
    {r_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.GalRep ℓ F (Fin 2)}
    (hr_cont : ∀ i, Continuous (r_i i))
    (hr_good : ∀ i, New.GaloisRep.IsGoodAt (r_i i) A)
    (hr_jumps : ∀ i, New.GaloisRep.HasJumpsAt (r_i i) A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)))
    {a_T_v a_S_v : PadicAlgCl ℓ}
    {a_T_i a_S_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ}
    (hr_kill : ∀ i (σ : Gal(New.Ω/F)), New.IsFrob A v.q σ⁻¹ →
      New.GaloisRep.PolyKillsAt (r_i i) A σ
        (X ^ 2 - C (a_T_i i) * X + C ((v.q : PadicAlgCl ℓ) * a_S_i i)))
    (h_tr_mem : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F,
      ((R_geom p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace,
        fun i ↦ (r_i i p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) ∈ N)
    (hb_T : ∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧ (b_T * a_T_v, fun i ↦ b_T * a_T_i i) ∈ N)
    (hb_S : ∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧ (b_S * a_S_v, fun i ↦ b_S * a_S_i i) ∈ N) :
    New.GaloisRep.IsGoodAt R_geom A ∧
    New.GaloisRep.HasJumpsAt R_geom A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
    ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
      New.GaloisRep.PolyKillsAt R_geom A σ
        (X ^ 2 - C a_T_v * X + C ((v.q : PadicAlgCl ℓ) * a_S_v)) := by
  let _ := hA; have h_mem_all : ∀ g : Gal(New.Ω/F), ((R_geom g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace,
      fun i ↦ (r_i i g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) ∈ N := by
    have htr_c (r : New.GalRep ℓ F (Fin 2)) (hr : Continuous r) :
        Continuous fun g : Gal(New.Ω/F) ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace := by
      have hv := (Units.continuous_val : Continuous (Units.val : GL (Fin 2) (PadicAlgCl ℓ) → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))).comp hr
      rw [show (fun g ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) = fun g ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) 0 0 +
        (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) 1 1 from funext fun g ↦ Matrix.trace_fin_two _]
      exact ((continuous_apply 0).comp ((continuous_apply 0).comp hv)).add ((continuous_apply 1).comp ((continuous_apply 1).comp hv))
    have h_closed := h_apx.isClosed_carrier.preimage ((htr_c R_geom hR_cont).prodMk (continuous_pi fun i ↦ htr_c (r_i i) (hr_cont i)))
    intro g; exact h_closed.closure_subset (by rw [(New.dense_of_mostFrobenii h_tr_mem).closure_eq]; trivial)
  let h_lim : New.GaloisRep.IsTraceLimit R_geom A Filter.atBot c (fun η i ↦ ⟨r_i ⟨η, i⟩⟩) :=
    ⟨hR_cont, hR_nd, fun η i ↦ hr_cont ⟨η, i⟩, fun η i ↦ hr_good ⟨η, i⟩,
      Or.inr ⟨fun _ ↦ {0, (k : ℤ) - 1}, fun η i ↦ hr_jumps ⟨η, i⟩⟩, h_apx.tendstoUniformly.comp fun g ↦ ⟨_, h_mem_all g⟩⟩
  obtain ⟨hgood, hjumps, hkills⟩ := New.GaloisRep.local_clauses_of_trace_limit h_lim
    (R := Eq) (R' := Eq) (J := fun _ ↦ {0, (k : ℤ) - 1}) (J' := fun _ _ _ ↦ {0, (k : ℤ) - 1})
    (fun η i ↦ hr_jumps ⟨η, i⟩) fun _ u x n hx htend ↦ by
      set m := ({0, (k : ℤ) - 1} : Multiset ℤ).count u
      have hm : ‖(m : PadicAlgCl ℓ)‖ ≤ 1 := by simpa using New.norm_le_one_of_isIntegral (Int.castRingHom (PadicAlgCl ℓ)) (isIntegral_natCast m)
      rw [show (fun η ↦ ∑ i : Fin (s η), c η i * (x η i : PadicAlgCl ℓ)) = fun η ↦ ∑ i : Fin (s η), c η i * (m : PadicAlgCl ℓ) from
        funext fun η ↦ Finset.sum_congr rfl fun i _ ↦ by rw [← hx η i]] at htend
      exact Nat.cast_injective (tendsto_nhds_unique (h_apx.tendstoUniformly.tendsto_at ⟨_, h_diag (m : PadicAlgCl ℓ) hm⟩) htend)
  refine ⟨hgood, hjumps, fun σ hσ ↦ ?_⟩
  obtain ⟨b_T, hb_T_ne, hmT, hb_T_mem⟩ := scale_mem_approxiMonoid h_diag hb_T
  obtain ⟨b_S, hb_S_ne, hmS, hb_S_mem⟩ := scale_mem_approxiMonoid h_diag hb_S
  let b := b_T * b_S; have hb_ne : b ≠ 0 := mul_ne_zero hb_T_ne hb_S_ne
  let P := C b * (X ^ 2 - C a_T_v * X + C ((v.q : PadicAlgCl ℓ) * a_S_v))
  let Q (η : Set.Ioi (0 : ℝ)) (i : Fin (s η)) := C b * (X ^ 2 - C (a_T_i ⟨η, i⟩) * X + C ((v.q : PadicAlgCl ℓ) * a_S_i ⟨η, i⟩))
  have hdeg_q (z₁ z₂ : PadicAlgCl ℓ) : (C b * (X ^ 2 - C z₁ * X + C z₂)).natDegree < 3 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le b _) (by compute_degree!)
  have hcoeff_mem (l : ℕ) : (P.coeff l, fun i ↦ (Q i.1 i.2).coeff l) ∈ N := by
    have hq : ‖(v.q : PadicAlgCl ℓ)‖ ≤ 1 := by simpa using New.norm_le_one_of_isIntegral (Int.castRingHom (PadicAlgCl ℓ)) (isIntegral_natCast v.q)
    rcases l with _ | _ | _ | l
    · rw [show (P.coeff 0, fun i ↦ (Q i.1 i.2).coeff 0) = ((v.q : PadicAlgCl ℓ), fun _ ↦ (v.q : PadicAlgCl ℓ)) *
        ((b_T, fun _ ↦ b_T) * (b_S * a_S_v, fun i ↦ b_S * a_S_i i)) from
        Prod.ext (by dsimp [P]; rw [coeff_C_mul]; simp [b]; ring) (funext fun i ↦ by dsimp [Q]; rw [coeff_C_mul]; simp [b]; ring)]
      exact N.mul_mem (h_diag _ hq) (N.mul_mem (h_diag b_T hmT) hb_S_mem)
    · rw [show (P.coeff (0 + 1), fun i ↦ (Q i.1 i.2).coeff (0 + 1)) = ((-1 : PadicAlgCl ℓ), fun _ ↦ -1) *
        ((b_S, fun _ ↦ b_S) * (b_T * a_T_v, fun i ↦ b_T * a_T_i i)) from
        Prod.ext (by dsimp [P]; rw [coeff_C_mul]; simp [b]; ring) (funext fun i ↦ by dsimp [Q]; rw [coeff_C_mul]; simp [b]; ring)]
      exact N.mul_mem (h_diag (-1) (by simp)) (N.mul_mem (h_diag b_S hmS) hb_T_mem)
    · rw [show (P.coeff (0 + 1 + 1), fun i : Σ η : Set.Ioi (0 : ℝ), Fin (s η) ↦ (Q i.1 i.2).coeff (0 + 1 + 1)) = (b, fun _ ↦ b) from
        Prod.ext (by dsimp [P]; rw [coeff_C_mul]; simp) (funext fun i ↦ by dsimp [Q]; rw [coeff_C_mul]; simp)]
      exact h_diag b (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hmT (norm_nonneg _)).trans (by simpa using hmS))
    · rw [show (P.coeff (l + 1 + 1 + 1), fun i : Σ η : Set.Ioi (0 : ℝ), Fin (s η) ↦ (Q i.1 i.2).coeff (l + 1 + 1 + 1)) = (0, fun _ ↦ 0) from
        Prod.ext (by dsimp [P]; rw [coeff_C_mul]; simp) (funext fun i ↦ by dsimp [Q]; rw [coeff_C_mul]; simp)]
      exact h_diag 0 (by simp)
  have hkillP := hkills (s := σ) (n := 3) (P := P) (Q := Q) (hdeg_q _ _)
    (fun η i ↦ ⟨hdeg_q _ _, polyKillsAt_C_mul b (hr_kill ⟨η, i⟩ σ hσ)⟩) fun l ↦ by
      convert h_apx.tendstoUniformly.comp fun g ↦ ⟨_, N.mul_mem (hcoeff_mem l) (h_mem_all g)⟩ using 1; { ext η g; simp [mul_assoc] }; rfl
  rw [show X ^ 2 - C a_T_v * X + C ((v.q : PadicAlgCl ℓ) * a_S_v) = C b⁻¹ * P by simp [P, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb_ne]]
  exact polyKillsAt_C_mul b⁻¹ hkillP

/-- **Crystalline limit at an unramified ordinary place `v ∣ ℓ`**: given even `[F : ℚ] ≥ 2`,
distinct `v ≠ v₀` above `ℓ`, `Q : QuatOrdinaryData` with `localUnitChar Q.ω v = 1`, and a
continuous semisimple `ρ` matching `Q.a_T` at prime-norm places off `S_bad`, the dualized
representation `R_geom = dualGL2 ∘ (map j ∘ ρ)` is crystalline at every `A` over `v`, has
Hodge–Tate jumps `{0, k - 1}`, and is killed by `(X - j α_v)(X - j c_v * v.q^{k-1} / j α_v)`. -/
theorem crystalline_and_polyKillsAt_of_unramified_quat [NumberField.IsTotallyReal F]
    (_hJL : QuaternionJLProp) (hCar : Carayol.CarayolSplitPrimeShimuraProp)
    {ℓ : ℕ} [New.ThePrime ℓ] (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {v v₀ : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hvv₀ : v ≠ v₀) (Q : QuatOrdinaryData ℓ F k O' ι v) (hω_unram : localUnitChar Q.ω v = 1)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (hρ_ss : IsSemisimpleGalRep ρ)
    (ha_T : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob A u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u)
    {c_v : O'ˣ} (hc_v : (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ) = ι (c_v : O') * (v.q : ℂ) ^ (k - 2))
    (A : New.ClosurePlace) (hA : New.IsPlaceOver A v) :
    let R_geom : New.GalRep ℓ F (Fin 2) :=
      dualGL2.comp ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ)
    ∃ (_ : New.PadicIso ℓ),
      New.GaloisRep.IsGoodAt R_geom A ∧
      New.GaloisRep.HasJumpsAt R_geom A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
      ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
        New.GaloisRep.PolyKillsAt R_geom A σ
          ((X - C (j Q.α_v)) *
            (X - C (j (c_v : O') * (v.q : PadicAlgCl ℓ) ^ (k - 1) / j Q.α_v))) := by
  classical
  obtain ⟨ιp, hιp⟩ := Carayol.exists_padicIso_for_fixed_algHom j hι
    (((Set.countable_range Q.a_T).preimage hι).union (Set.toFinite ({Q.α_v, (c_v : O')} : Set O')).countable)
  let : New.PadicIso ℓ := ιp; refine ⟨ιp, ?_⟩
  obtain ⟨f_sph, hK_open, hK_le, hmax_sph, hf_mem, hf_ne, hT_off, hS_off, hT_v, hS_v⟩ :=
    spherical_lift_of_iwahori_ordinary hk3 hι hv Q hω_unram
  let S := Q.S.erase v
  let a_T_sph : New.FinPlace F → ℂ := fun w ↦
    if w = v then ι Q.α_v + (v.q : ℂ) * (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ) / ι Q.α_v else Q.a_T w
  let a_S_sph : New.FinPlace F → ℂ := fun w ↦
    if w = v then (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ) else Q.a_S w
  obtain ⟨s, c, N, r_i, a_T_i, a_S_i, h_apx, h_diag, hr_props, h_mem_away, hb_T, hb_S⟩ :=
    exists_indef_approx_with_full_jumps hCar hdeg heven hk_odd hk3 Q.D_def hK_open hK_le
      (fun w hw ↦ hmax_sph w (by by_cases hwv : w = v; exact Or.inr hwv; exact Or.inl fun h ↦ hw (Finset.mem_erase.mpr ⟨hwv, h⟩)))
      hv hv₀ hvv₀ hA hf_mem.1 hf_ne a_T_sph a_S_sph
      (fun w hw ↦ by dsimp [a_T_sph]; split_ifs with hwv; subst hwv; exact hT_v; exact hT_off w fun h ↦ hw (Finset.mem_erase.mpr ⟨hwv, h⟩))
      (fun w hw ↦ by dsimp [a_S_sph]; split_ifs with hwv; subst hwv; exact hS_v; exact hS_off w fun h ↦ hw (Finset.mem_erase.mpr ⟨hwv, h⟩))
      (Finset.notMem_erase v Q.S)
  let R_geom : New.GalRep ℓ F (Fin 2) := dualGL2.comp ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ)
  have h_tr_mem : ∀ᶠ p : New.FrobeniusDatum F in New.mostFrobenii F,
      ((R_geom p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace, fun i ↦ (r_i i p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) ∈ N := by
    filter_upwards [New.eventually_mostFrobenii (Filter.inter_mem (Filter.inter_mem S_bad.finite_toSet.compl_mem_cofinite (New.finite_natCast_mem ℓ).compl_mem_cofinite) (finite_prime_q_not_hasSiblingPlace hdeg).compl_mem_cofinite) fun _ ↦ id] with p ⟨hp, hsibN⟩
    have hpS : p.place ∉ S := fun h ↦ hp.1 (hS_le (Finset.erase_subset v Q.S h))
    have hpv : p.place ≠ v := fun h ↦ hp.2 (h ▸ hv)
    have hR_tr : (R_geom p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = New.ιℓ (a_T_sph p.place) := by
      have h_tr_O' := ha_T p.place hp.1 p.prime_q hp.2 p.valuationSubring p.isPlaceOver p.frob⁻¹ p.isFrob_inv
      have h_val : (R_geom p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = ((ρ p.frob⁻¹ : Matrix (Fin 2) (Fin 2) O').map j.toRingHom)ᵀ := by
        change (((Matrix.GeneralLinearGroup.map j.toRingHom (ρ p.frob))⁻¹).val)ᵀ = _; rw [← map_inv, ← map_inv]; rfl
      rw [h_val, Matrix.trace_transpose, show ((ρ p.frob⁻¹ : Matrix (Fin 2) (Fin 2) O').map j.toRingHom).trace =
        j (Matrix.trace (ρ p.frob⁻¹ : Matrix (Fin 2) (Fin 2) O')) from by simp [Matrix.trace],
        ← hιp _ (Or.inl ⟨p.place, h_tr_O'.symm⟩), h_tr_O']; simp [a_T_sph, hpv]
    rw [hR_tr, show (fun i ↦ (r_i i p.frob : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) = fun i ↦ New.ιℓ (a_T_i i p.place) from
      funext fun i ↦ (hr_props i).2.2.2.2 p.place hpS hp.2 (by_contra fun h ↦ hsibN ⟨p.prime_q, h⟩) p.valuationSubring p.isPlaceOver p.frob p.isFrob_inv]
    exact (h_mem_away p.place hpS hp.2).1
  obtain ⟨hgood, hjumps, hkills⟩ := local_clauses_of_scaled_approxiMonoid hA (continuous_dualGL2.comp (continuous_of_isAdicContinuousRep j hρ_cont))
    (isTraceNondeg_dualGL2_of_isSemisimpleGalRep j hρ_ss) h_apx h_diag (fun i ↦ (hr_props i).1)
    (fun i ↦ (hr_props i).2.1) (fun i ↦ (hr_props i).2.2.1) (fun i ↦ (hr_props i).2.2.2.1) h_tr_mem hb_T hb_S
  refine ⟨hgood, hjumps, fun σ hσ ↦ ?_⟩
  have hjα : j Q.α_v ≠ 0 := fun h0 ↦ Q.α_v_unit.ne_zero (padicAlgHom_injective j (by simpa using h0))
  have ha_T_eq : New.ιℓ (a_T_sph v) = j Q.α_v + j (c_v : O') * (v.q : PadicAlgCl ℓ) ^ (k - 1) / j Q.α_v := by
    simp only [a_T_sph, ↓reduceIte, hc_v, map_add, map_mul, map_div₀, map_pow, map_natCast, hιp Q.α_v (Or.inr (Or.inl rfl)), hιp (c_v : O') (Or.inr (Or.inr rfl))]
    congr 1; rw [← mul_assoc, mul_comm (v.q : PadicAlgCl ℓ), mul_assoc, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have ha_S_eq : (v.q : PadicAlgCl ℓ) * New.ιℓ (a_S_sph v) = j (c_v : O') * (v.q : PadicAlgCl ℓ) ^ (k - 1) := by
    simp only [a_S_sph, ↓reduceIte, hc_v, map_mul, map_pow, map_natCast, hιp (c_v : O') (Or.inr (Or.inr rfl))]; rw [mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
  exact (show (X - C (j Q.α_v)) * (X - C (j (c_v : O') * (v.q : PadicAlgCl ℓ) ^ (k - 1) / j Q.α_v)) =
    X ^ 2 - C (New.ιℓ (a_T_sph v)) * X + C ((v.q : PadicAlgCl ℓ) * New.ιℓ (a_S_sph v)) by
    rw [ha_T_eq, ha_S_eq, sub_mul, mul_sub, mul_sub, C_add, ← C_mul, ← pow_two, mul_div_cancel₀ _ hjα]; ring) ▸ hkills σ hσ

end CrystallineLimit

end Lib.HilbertGalois.BaseChange
