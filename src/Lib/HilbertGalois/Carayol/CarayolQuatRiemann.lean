module

public import Lib.HilbertGalois.Carayol.CarayolCMOrder
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.Shimura.ThetaModuli.PELThetaTori
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.IntegralModel.PELDataExistence
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Non-commutative Carayol Riemann theta relation and positive-cone padding

Generalizes `carayol_riemann_relation` from `CommRing R` to any finite tuple of `ℂ`-linear
endomorphisms `T_k : V →L[ℂ] V` commuting with `Fcm` and having adjoints preserving `L` with
`∑ T_k† ∘ T_k = r • id`, and uses the open positive-definite cone of `(B, carayolInv P.α)` to
produce an odd `Q`-coprime integer `r ≥ 3` and `m_D > 0` simultaneously padding:
1. `1`, `β_d`, and a `ℤ`-spanning set of `𝓞 E_d` (for `add`, `𝓞 E_d`-action, and `CarayolClassLaws`),
2. `m_D • g_j` for a finite `ℤ`-generating set of `𝒪.carrier` (for `fD_scaled : 𝒪.carrier → (A ⟶ A)`).
-/

@[expose] public section
noncomputable section

open NumberField Complex Submodule QuotientAddGroup
open scoped NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Degree-`|K|` theta product for arbitrary pairs of continuous linear operators `(p k).1, (p k).2`. -/
def carayolOpThetaProduct {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R]
    [IsDomain R] [Module.Finite ℤ R] {L : Submodule ℤ V} {B : New.ThetaTori.LatticeForm L}
    {Fm : R →+* V →L[ℂ] V} {β : R} (h : New.ThetaTori.IsHermitianAction L B Fm β) (θ₀ : V → ℂ)
    {K : Type} [Fintype K] (p : K → (V →L[ℂ] V) × (V →L[ℂ] V)) (μ : K → CarayolDualTorsion B)
    (w z : V) : ℂ :=
  ∏ k : K, carayolThetaCoord h θ₀ (μ k) ((p k).1 z + (p k).2 w)

/-- Induced additive action on `CarayolDualTorsion B` of any operator `T : V →L[ℂ] V` whose
`B`-adjoint `T_adj` preserves `L` (and which itself preserves `L`). -/
def carayolOpDualSmul {V : Type} [New.FinComplexSpace V] {L : Submodule ℤ V}
    {B : New.ThetaTori.LatticeForm L} (T : V →L[ℂ] V) (hT_L : ∀ l ∈ L, T l ∈ L)
    (hT_dual : ∀ x ∈ B.dualLattice, T x ∈ B.dualLattice) :
    CarayolDualTorsion B →+ CarayolDualTorsion B :=
  QuotientAddGroup.lift (L.submoduleOf B.dualLattice).toAddSubgroup
    { toFun x := QuotientAddGroup.mk ⟨T x.1, hT_dual x.1 x.2⟩
      map_zero' := by
        change QuotientAddGroup.mk _ = (0 : CarayolDualTorsion B)
        rw [QuotientAddGroup.eq_zero_iff]; show T 0 ∈ L; simp
      map_add' x y := by simp [map_add]; rfl }
    (fun x hx ↦ by
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk _ = (0 : CarayolDualTorsion B)
      rw [QuotientAddGroup.eq_zero_iff]; exact hT_L x.1 hx)

section Helpers
open New.ThetaTori
variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R]
  {L : Submodule ℤ V} {B : LatticeForm L} {Fm : R →+* V →L[ℂ] V} {β : R}

private lemma op_card_nsmul_mem_L [Fintype (CarayolDualTorsion B)] {x : V} (hx : x ∈ B.dualLattice) : Nat.card (CarayolDualTorsion B) • x ∈ L := by
  have h0 : (Nat.card (CarayolDualTorsion B) • QuotientAddGroup.mk ⟨x, hx⟩ : CarayolDualTorsion B) = 0 := by rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0

private lemma op_rescaled_multiplier_sq (h : IsHermitianAction L B Fm β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {u : V} (hu : u ∈ B.dualLattice) : (carayolRescaledAction h hodd).multiplier u ^ 2 = 1 := by
  obtain ⟨m, hm⟩ := hu _ (h.map_mem β _ (op_card_nsmul_mem_L hu)); have h1 : B.riemannForm (Fm β (Nat.card (CarayolDualTorsion B) • u)) u = -m := by rw [New.riemannForm_swap, hm]
  have h_rf : B.riemannForm (Fm (carayolRescaledBeta B β) u) u = -m := by
    rw [show Fm (carayolRescaledBeta B β) u = Fm β (Nat.card (CarayolDualTorsion B) • u) - (Nat.card (CarayolDualTorsion B) / 2) • u by simp [carayolRescaledBeta, map_nsmul],
      map_sub, LinearMap.sub_apply, h1, map_nsmul, LinearMap.smul_apply, New.riemannForm_self, smul_zero, sub_zero]
  simp only [IsHermitianAction.multiplier, canonicalMultiplier, sq, ← Complex.exp_add, ← two_mul, h_rf, Complex.exp_eq_one_iff]; exact ⟨-m, by push_cast; ring⟩

private lemma op_riemannForm_adj (h_conj : ∀ x y : V, B x y = star (B y x))
    (T Tadj : V →L[ℂ] V) (h_adj : ∀ u v, B (T u) v = B u (Tadj v)) (u v : V) : B.riemannForm (T u) v = B.riemannForm u (Tadj v) := by
  simp only [New.riemannForm_def, h_adj]; rw [show B v (T u) = B (Tadj v) u by rw [h_conj v (T u), h_adj, ← h_conj]]

private lemma op_prod_multiplier (h : IsHermitianAction L B Fm β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {K : Type} [Fintype K] {r : ℕ} {p : K → (V →L[ℂ] V) × (V →L[ℂ] V)} {pAdj : K → V →L[ℂ] V}
    (hp_adj : ∀ k u v, B ((p k).1 u) v = B u (pAdj k v)) (hp_comm : ∀ k u, (p k).1 (Fm (carayolRescaledBeta B β) u) = Fm (carayolRescaledBeta B β) ((p k).1 u))
    (hp_sum : ∀ u, ∑ k, pAdj k ((p k).1 u) = r • u) (u : V) : ∏ k : K, (carayolRescaledAction h hodd).multiplier ((p k).1 u) = (carayolRescaledAction h hodd).multiplier u ^ r := by
  have h_rf (k : K) : B.riemannForm (Fm (carayolRescaledBeta B β) ((p k).1 u)) ((p k).1 u) = B.riemannForm (Fm (carayolRescaledBeta B β) u) (pAdj k ((p k).1 u)) :=
    (hp_comm k u) ▸ op_riemannForm_adj h.conj_symm (p k).1 (pAdj k) (hp_adj k) _ _
  have h_sum : ∑ k : K, B.riemannForm (Fm (carayolRescaledBeta B β) u) (pAdj k ((p k).1 u)) = r * B.riemannForm (Fm (carayolRescaledBeta B β) u) u := by rw [← map_sum, hp_sum u, map_nsmul, nsmul_eq_mul]
  simp only [IsHermitianAction.multiplier, canonicalMultiplier, ← Complex.exp_sum, ← Complex.exp_natCast_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, h_rf, h_sum, Complex.ofReal_mul, Complex.ofReal_natCast]; congr 1; ring

variable [IsDomain R] [Module.Finite ℤ R]

private lemma carayolOpThetaProduct_thetaShift_aux (h : IsHermitianAction L B Fm β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {θ₀ : V → ℂ} {K : Type} [Fintype K] {r : ℕ} {p : K → (V →L[ℂ] V) × (V →L[ℂ] V)} {pAdj : K → V →L[ℂ] V}
    (hpL : ∀ k, ∀ l ∈ L, (p k).1 l ∈ L ∧ pAdj k l ∈ L) (hpD : ∀ k, ∀ x ∈ B.dualLattice, (p k).1 x ∈ B.dualLattice ∧ pAdj k x ∈ B.dualLattice)
    (hp_adj : ∀ k u v, B ((p k).1 u) v = B u (pAdj k v)) (hp_sum : (∀ u, ∑ k, pAdj k ((p k).1 u) = r • u) ∧ ∀ u, ∑ k, pAdj k ((p k).2 u) = 0)
    {μ μ' : K → CarayolDualTorsion B} {t : CarayolDualTorsion B} (hμ : ∑ k, carayolOpDualSmul (pAdj k) (fun l hl ↦ (hpL k l hl).2) (fun x hx ↦ (hpD k x hx).2) (μ k) = t)
    (w u : V) {v : V} (hv : v ∈ B.dualLattice) (c : K → ℂ)
    (h_shift : ∀ k : K, B.thetaShift ((p k).1 u) (carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (μ k)) = (c k * B.riemannPhase ((p k).1 v) ((μ k).out : V)) • carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (μ' k))
    (hc : ∏ k : K, c k = (carayolRescaledAction h hodd).multiplier u ^ r) (z : V) :
    (r • B).thetaShift u (carayolOpThetaProduct (carayolRescaledAction h hodd) θ₀ p μ w) z =
      ((carayolRescaledAction h hodd).multiplier u ^ r * B.riemannPhase v (t.out : V)) * carayolOpThetaProduct (carayolRescaledAction h hodd) θ₀ p μ' w z := by
  let h₁ := carayolRescaledAction h hodd
  have h_norm (z' : V) : ∑ k : K, B u (pAdj k ((p k).1 z')) = r * B u z' := by rw [← map_sum, hp_sum.1 z', map_nsmul, nsmul_eq_mul]
  have h_orth : ∑ k : K, B u (pAdj k ((p k).2 w)) = 0 := by rw [← map_sum, hp_sum.2 w, map_zero]
  have h_adj_add (k : K) : B ((p k).1 u) ((p k).1 z + (p k).2 w) = B u (pAdj k ((p k).1 z)) + B u (pAdj k ((p k).2 w)) := by rw [map_add, hp_adj, hp_adj]
  have h_prod : (r • B).thetaShift u (carayolOpThetaProduct h₁ θ₀ p μ w) z = ∏ k : K, B.thetaShift ((p k).1 u) (carayolThetaCoord h₁ θ₀ (μ k)) ((p k).1 z + (p k).2 w) := by
    simp only [New.thetaShift_apply, smul_apply, nsmul_eq_mul, carayolOpThetaProduct, Finset.prod_mul_distrib, ← Complex.exp_sum]
    refine congrArg₂ (· * ·) (congrArg Complex.exp ?_) (Finset.prod_congr rfl fun k _ ↦ by rw [map_add, add_right_comm])
    simp only [h_adj_add, hp_adj, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_div, h_orth, h_norm, add_zero]
  have h_phase : ∏ k : K, B.riemannPhase ((p k).1 v) ((μ k).out : V) = B.riemannPhase v (t.out : V) := by
    have h_term (k : K) : QuotientAddGroup.mk ⟨pAdj k ((μ k).out : V), (hpD k _ (μ k).out.2).2⟩ = carayolOpDualSmul (pAdj k) (fun l hl ↦ (hpL k l hl).2) (fun x hx ↦ (hpD k x hx).2) (μ k) := by (conv_rhs => rw [← QuotientAddGroup.out_eq' (μ k)]); rfl
    have h0 : QuotientAddGroup.mk (∑ k : K, (⟨pAdj k ((μ k).out : V), (hpD k _ (μ k).out.2).2⟩ : B.dualLattice) - t.out) = (0 : CarayolDualTorsion B) := by simpa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sum, h_term] using sub_eq_zero.mpr hμ
    obtain ⟨m, hm⟩ := hv _ ((QuotientAddGroup.eq_zero_iff _).mp h0 : B.dualLattice.subtype _ ∈ L)
    have h_rf (k : K) : B.riemannForm ((p k).1 v) ((μ k).out : V) = B.riemannForm v (pAdj k ((μ k).out : V)) := op_riemannForm_adj h.conj_symm (p k).1 (pAdj k) (hp_adj k) v _
    have h_sum_eq : ∑ k : K, B.riemannForm v (pAdj k ((μ k).out : V)) = B.riemannForm v (t.out : V) + m := by rw [← map_sum, eq_comm, ← hm, ← map_add, Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_sum, add_sub_cancel]
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, h_rf, h_sum_eq, mul_add, Complex.exp_add, mul_comm _ (m : ℂ)]
  rw [h_prod]; simp only [fun k ↦ congrFun (h_shift k) ((p k).1 z + (p k).2 w), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, hc, h_phase]; rfl

variable [New.IsFullRankLattice L]

private lemma op_isAppellHumbert_of_le (h : IsHermitianAction L B Fm β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {L' : Submodule ℤ V} (hL' : L' ≤ lagrangianLattice B Λ) : New.IsAppellHumbert (L := L') B (carayolRescaledAction h hodd).multiplier := by
  refine isAppellHumbert_canonicalMultiplier (carayolRescaledAction h hodd).riemannForm_apply_beta_eq_sub (fun x y ↦ by rw [h.conj_symm x y, Complex.conj_re]) fun u hu w hw ↦ ?_
  obtain ⟨h_le, -, h_self⟩ := lagrangianLattice_isFullRank_and_selfDual h hΛ
  have hres : Fm (carayolRescaledBeta B β) u ∈ lagrangianLattice B Λ := by
    rw [show Fm (carayolRescaledBeta B β) u = Fm β (Nat.card (CarayolDualTorsion B) • u) - (Nat.card (CarayolDualTorsion B) / 2) • u by simp [carayolRescaledBeta, map_nsmul]]
    exact Submodule.sub_mem _ (h_le (h.map_mem β _ (op_card_nsmul_mem_L fun l hl ↦ (h_self.ge (hL' hu)) l (h_le hl)))) (nsmul_mem (hL' hu) _)
  exact (h_self.ge hres) w (hL' hw)

private lemma op_thetaShift_thetaCoord (h : IsHermitianAction L B Fm β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier) (x : B.dualLattice) (s : CarayolDualTorsion B) :
    B.thetaShift (x : V) (carayolThetaCoord (carayolRescaledAction h hodd) θ₀ s) = ((carayolRescaledAction h hodd).multiplier (x : V) * B.riemannPhase (Fm (carayolRescaledBeta B β) x) (s.out : V)) • carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (QuotientAddGroup.mk x + s) := by
  let h₁ := carayolRescaledAction h hodd; have _ := h₁.isAppellHumbert
  have h_eq {y : B.dualLattice} {t : CarayolDualTorsion B} (hy : QuotientAddGroup.mk y = t) : carayolThetaCoord h₁ θ₀ t = h₁.normShift (y : V) θ₀ := by
    obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add (L.submoduleOf B.dualLattice).toAddSubgroup y
    have h_fixed : h₁.normShift (l.1 : V) θ₀ = θ₀ := (mem_thetaSpace_iff_normalizedShift.mp hθ₀).2 _ ((lagrangianLattice_isFullRank_and_selfDual h hΛ).1 l.2)
    obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₁ (carayolRescaledBeta B β) y.2) _ l.2
    have h_phase : B.riemannPhase (Fm (carayolRescaledBeta B β) y) (l.1 : V) = 1 := by simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, show B.riemannForm (Fm (carayolRescaledBeta B β) y) (l.1 : V) = m from hm, mul_comm _ (m : ℂ)]
    rw [carayolThetaCoord, show (t.out : V) = (y : V) + (l.1 : V) by rw [← hy]; exact congrArg (fun z : B.dualLattice ↦ (z : V)) hl,
      ← one_smul ℂ (h₁.normShift ((y : V) + (l.1 : V)) θ₀), ← h_phase, ← h₁.isAppellHumbert.normalizedShift_normalizedShift h₁.riemannForm_apply_beta_eq_sub, h_fixed]
  rw [show B.thetaShift (x : V) (carayolThetaCoord h₁ θ₀ s) = h₁.multiplier (x : V) • h₁.normShift (x : V) (carayolThetaCoord h₁ θ₀ s) by simp [normalizedShift, canonicalMultiplier, smul_smul],
    carayolThetaCoord, h₁.isAppellHumbert.normalizedShift_normalizedShift h₁.riemannForm_apply_beta_eq_sub, ← Submodule.coe_add x s.out, ← h_eq (by rw [QuotientAddGroup.mk_add, out_eq']), smul_smul]
end Helpers

/-- **Non-commutative Carayol Riemann theta relation**: holds for any finite tuples of `ℂ`-linear
operators `p, q : K → (V →L[ℂ] V) × (V →L[ℂ] V)` commuting with `Fm (carayolRescaledBeta B β)` and
having `B`-adjoints `pAdj, qAdj` preserving `L` with `∑ pAdj_k ∘ p_k.1 = r • id` and
`∑ pAdj_k ∘ p_k.2 = 0` (exact same Schur-orthogonality proof as `carayol_riemann_relation`). -/
theorem carayol_op_riemann_relation {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R]
    [IsDomain R] [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L} {Fm : R →+* V →L[ℂ] V} {β : R}
    (h : New.ThetaTori.IsHermitianAction L B Fm β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier)
    {K : Type} [Fintype K] {r : ℕ} (hr : 2 ≤ r)
    (hL₀_div : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {p q : K → (V →L[ℂ] V) × (V →L[ℂ] V)} {pAdj qAdj : K → V →L[ℂ] V}
    (hpL : ∀ k, ∀ l ∈ L, (p k).1 l ∈ L ∧ pAdj k l ∈ L)
    (hqL : ∀ k, ∀ l ∈ L, (q k).1 l ∈ L ∧ qAdj k l ∈ L)
    (hp_adj : ∀ k u v, B ((p k).1 u) v = B u (pAdj k v))
    (hq_adj : ∀ k u v, B ((q k).1 u) v = B u (qAdj k v))
    (hp_comm : ∀ k u, (p k).1 (Fm (carayolRescaledBeta B β) u) = Fm (carayolRescaledBeta B β) ((p k).1 u))
    (hq_comm : ∀ k u, (q k).1 (Fm (carayolRescaledBeta B β) u) = Fm (carayolRescaledBeta B β) ((q k).1 u))
    (hp_sum : (∀ u, ∑ k, pAdj k ((p k).1 u) = r • u) ∧ ∀ u, ∑ k, pAdj k ((p k).2 u) = 0)
    (hq_sum : (∀ u, ∑ k, qAdj k ((q k).1 u) = r • u) ∧ ∀ u, ∑ k, qAdj k ((q k).2 u) = 0)
    (hpD : ∀ k, ∀ x ∈ B.dualLattice, (p k).1 x ∈ B.dualLattice ∧ pAdj k x ∈ B.dualLattice)
    (hqD : ∀ k, ∀ x ∈ B.dualLattice, (q k).1 x ∈ B.dualLattice ∧ qAdj k x ∈ B.dualLattice)
    {μ μ' : K → CarayolDualTorsion B} {t : CarayolDualTorsion B}
    (hμ : ∑ k, carayolOpDualSmul (pAdj k) (fun l hl ↦ (hpL k l hl).2) (fun x hx ↦ (hpD k x hx).2) (μ k) = t)
    (hμ' : ∑ k, carayolOpDualSmul (qAdj k) (fun l hl ↦ (hqL k l hl).2) (fun x hx ↦ (hqD k x hx).2) (μ' k) = t)
    (w z : V) :
    (Fintype.card (CarayolDualTorsion B) : ℂ) *
        carayolOpThetaProduct (carayolRescaledAction h hodd) θ₀ q μ' w 0 *
        carayolOpThetaProduct (carayolRescaledAction h hodd) θ₀ p μ w z =
      ((carayolRTorsionLattice L r).toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt *
        ∑ s : CarayolDualTorsion B,
          carayolOpThetaProduct (carayolRescaledAction h hodd) θ₀ p
            (fun k ↦ μ k - carayolOpDualSmul (p k).1 (fun l hl ↦ (hpL k l hl).1) (fun x hx ↦ (hpD k x hx).1) s) w 0 *
          carayolOpThetaProduct (carayolRescaledAction h hodd) θ₀ q
            (fun k ↦ μ' k + carayolOpDualSmul (q k).1 (fun l hl ↦ (hqL k l hl).1) (fun x hx ↦ (hqD k x hx).1) s) w z := by
  let h₁ := carayolRescaledAction h hodd; let Lr := carayolRTorsionLattice L r; have hr0 : r ≠ 0 := by omega
  have hL_le : L ≤ Lr := fun _ hx ↦ nsmul_mem hx r; have _ : DiscreteTopology (lagrangianLattice B Λ) := (lagrangianLattice_isFullRank_and_selfDual h hΛ).2.1.toDiscreteTopology
  have _ : DiscreteTopology Lr := DiscreteTopology.of_continuous_injective (continuous_inclusion hL₀_div) (Submodule.inclusion_injective hL₀_div)
  have _ : IsZLattice ℝ Lr := { span_top := eq_top_mono (Submodule.span_mono hL_le) (IsZLattice.span_top (K := ℝ) (L := L)) }
  have h_dual : (r • B).dualLattice (L := Lr) = B.dualLattice := le_antisymm (New.ThetaTori.dualLattice_nsmul_le hr0 fun _ h' ↦ h') fun u hu l hl ↦ by simpa using hu (r • l) hl
  let pt (s : CarayolDualTorsion B) : (r • B).dualLattice (L := Lr) := ⟨s.out, h_dual.ge s.out.2⟩
  have h_perm (u : (r • B).dualLattice (L := Lr)) : ∃ e : CarayolDualTorsion B ≃ CarayolDualTorsion B, ∀ s, ↑(u + pt s - pt (e s)) ∈ Lr := by
    let u' : B.dualLattice := ⟨u.1, h_dual.le u.2⟩; refine ⟨Equiv.addLeft (QuotientAddGroup.mk u'), fun s ↦ hL_le ?_⟩
    exact (QuotientAddGroup.eq_zero_iff _).mp (by change QuotientAddGroup.mk (u' + s.out - (QuotientAddGroup.mk u' + s).out) = (0 : CarayolDualTorsion B); simp)
  have h_prod_mem : ∀ {p₀ : K → (V →L[ℂ] V) × (V →L[ℂ] V)} {p₀Adj : K → V →L[ℂ] V} {μ₀ : K → CarayolDualTorsion B}
      (hp₀L : ∀ k, ∀ l ∈ L, (p₀ k).1 l ∈ L ∧ p₀Adj k l ∈ L) (hp₀D : ∀ k, ∀ x ∈ B.dualLattice, (p₀ k).1 x ∈ B.dualLattice ∧ p₀Adj k x ∈ B.dualLattice),
      (∀ k u v, B ((p₀ k).1 u) v = B u (p₀Adj k v)) → (∀ k u, (p₀ k).1 (Fm (carayolRescaledBeta B β) u) = Fm (carayolRescaledBeta B β) ((p₀ k).1 u)) →
      ((∀ u, ∑ k, p₀Adj k ((p₀ k).1 u) = r • u) ∧ ∀ u, ∑ k, p₀Adj k ((p₀ k).2 u) = 0) → (∑ k, carayolOpDualSmul (p₀Adj k) (fun l hl ↦ (hp₀L k l hl).2) (fun x hx ↦ (hp₀D k x hx).2) (μ₀ k) = t) →
      carayolOpThetaProduct h₁ θ₀ p₀ μ₀ w ∈ (r • B).thetaSpace (L := Lr) fun l ↦ (h₁.multiplier ^ r) l * B.riemannPhase l (t.out : V) := by
    intro p₀ p₀Adj μ₀ hp₀L hp₀D hp₀_adj hp₀_comm hp₀_sum hμ₀
    have _ (s : CarayolDualTorsion B) : Differentiable ℂ (carayolThetaCoord h₁ θ₀ s) := by change Differentiable ℂ ((h₁.multiplier s.out)⁻¹ • B.thetaShift s.out θ₀); exact (New.differentiable_thetaShift B s.out (New.differentiable_of_mem_thetaSpace hθ₀)).const_smul _
    refine ⟨by fun_prop [carayolOpThetaProduct], fun l hl z' ↦ ?_⟩
    have h_ts := carayolOpThetaProduct_thetaShift_aux h hodd hp₀L hp₀D hp₀_adj hp₀_sum hμ₀ w l (fun m hm ↦ ((lagrangianLattice_isFullRank_and_selfDual h hΛ).2.2.ge (hL₀_div hl)) m ((lagrangianLattice_isFullRank_and_selfDual h hΛ).1 hm))
      (fun k ↦ h₁.multiplier ((p₀ k).1 l)) (fun k ↦ New.thetaShift_of_mem (Submodule.smul_mem _ _ ((op_isAppellHumbert_of_le h hodd hΛ le_rfl).thetaShift_mem hθ₀ (μ₀ k).out)) (hL₀_div (show r • (p₀ k).1 l ∈ L by rw [← map_nsmul]; exact (hp₀L k _ hl).1))) (op_prod_multiplier h hodd hp₀_adj hp₀_comm hp₀_sum.1 l) z'
    rw [New.thetaShift_apply] at h_ts; have h_m := congrArg (Complex.exp ((r • B) l z' + (r • B) l l / 2) * ·) h_ts
    simp only [← mul_assoc, ← Complex.exp_add, show (r • B) l z' + (r • B) l l / 2 + (-((r • B) l l / 2) + -(r • B) l z') = 0 by ring, Complex.exp_zero, one_mul] at h_m; simp only [h_m, Pi.pow_apply, div_eq_mul_inv]; ring
  have _ : New.IsPosRiemann (r • B) := New.isPosRiemann_of_re_pos (h₁.nsmul hr0).pos
  have h_appell := ((op_isAppellHumbert_of_le h hodd hΛ hL₀_div).nsmul r).mul_riemannPhase (t.out : V) B |>.sum_shift_mul_shift (CarayolDualTorsion B) pt h_perm ⟨_, h_prod_mem hqL hqD hq_adj hq_comm hq_sum hμ'⟩ ⟨_, h_prod_mem hpL hpD hp_adj hp_comm hp_sum hμ⟩ 0 z
  rw [← congrArg (Lr.toAddSubgroup.relIndex ·) (congrArg Submodule.toAddSubgroup h_dual), ← h_appell]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h_shift_fn (p₀ : K → (V →L[ℂ] V) × (V →L[ℂ] V)) (p₀Adj : K → V →L[ℂ] V) (μ₀ : K → CarayolDualTorsion B)
      (hp₀L : ∀ k, ∀ l ∈ L, (p₀ k).1 l ∈ L ∧ p₀Adj k l ∈ L) (hp₀D : ∀ k, ∀ x ∈ B.dualLattice, (p₀ k).1 x ∈ B.dualLattice ∧ p₀Adj k x ∈ B.dualLattice)
      (hp₀_adj : ∀ k u v, B ((p₀ k).1 u) v = B u (p₀Adj k v)) (hp₀_comm : ∀ k u, (p₀ k).1 (Fm (carayolRescaledBeta B β) u) = Fm (carayolRescaledBeta B β) ((p₀ k).1 u))
      (hp₀_sum : (∀ u, ∑ k, p₀Adj k ((p₀ k).1 u) = r • u) ∧ ∀ u, ∑ k, p₀Adj k ((p₀ k).2 u) = 0) (hμ₀ : ∑ k, carayolOpDualSmul (p₀Adj k) (fun l hl ↦ (hp₀L k l hl).2) (fun x hx ↦ (hp₀D k x hx).2) (μ₀ k) = t) (x : B.dualLattice) (z₀ : V) :
      (r • B).thetaShift (x : V) (carayolOpThetaProduct h₁ θ₀ p₀ μ₀ w) z₀ = (h₁.multiplier (x : V) ^ r * B.riemannPhase (Fm (carayolRescaledBeta B β) x) (t.out : V)) *
          carayolOpThetaProduct h₁ θ₀ p₀ (fun k ↦ μ₀ k + carayolOpDualSmul (p₀ k).1 (fun l hl ↦ (hp₀L k l hl).1) (fun x hx ↦ (hp₀D k x hx).1) (QuotientAddGroup.mk x)) w z₀ := by
    refine carayolOpThetaProduct_thetaShift_aux h hodd hp₀L hp₀D hp₀_adj hp₀_sum hμ₀ w (x : V) (carayol_map_mem_dualLattice h _ x.2) (fun k ↦ h₁.multiplier ((p₀ k).1 x)) (fun k ↦ ?_) (op_prod_multiplier h hodd hp₀_adj hp₀_comm hp₀_sum.1 x) z₀
    have h1 := op_thetaShift_thetaCoord h hodd hΛ hθ₀ ⟨(p₀ k).1 x, (hp₀D k x.1 x.2).1⟩ (μ₀ k); rw [← hp₀_comm k x] at h1
    rwa [show QuotientAddGroup.mk (⟨(p₀ k).1 x, (hp₀D k x.1 x.2).1⟩ : B.dualLattice) = carayolOpDualSmul (p₀ k).1 (fun l hl ↦ (hp₀L k l hl).1) (fun x hx ↦ (hp₀D k x hx).1) (QuotientAddGroup.mk x) from rfl, add_comm] at h1
  have h_mc : h₁.multiplier (s.out : V) ^ r * h₁.multiplier (s.out : V) ^ r = 1 := by rw [← mul_pow, ← sq, op_rescaled_multiplier_sq h hodd s.out.2, one_pow]
  have h_pc : B.riemannPhase (-(Fm (carayolRescaledBeta B β) (s.out : V))) (t.out : V) * B.riemannPhase (Fm (carayolRescaledBeta B β) (s.out : V)) (t.out : V) = 1 := by simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, ← Complex.exp_add]
  rw [show -(pt s : V) = ↑(-s.out) from rfl, h_shift_fn p pAdj μ hpL hpD hp_adj hp_comm hp_sum hμ (-s.out) 0, show (pt s : V) = ↑s.out from rfl, h_shift_fn q qAdj μ' hqL hqD hq_adj hq_comm hq_sum hμ' s.out z]
  simp only [QuotientAddGroup.mk_neg, QuotientAddGroup.out_eq', map_neg, ← sub_eq_add_neg, Submodule.coe_neg, show h₁.multiplier (-(s.out : V)) = h₁.multiplier (s.out : V) by simp [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier]]
  calc _ = (h₁.multiplier (s.out : V) ^ r * h₁.multiplier (s.out : V) ^ r) * (B.riemannPhase (-(Fm (carayolRescaledBeta B β) (s.out : V))) (t.out : V) * B.riemannPhase (Fm (carayolRescaledBeta B β) (s.out : V)) (t.out : V)) *
        (carayolOpThetaProduct h₁ θ₀ p (fun k ↦ μ k - carayolOpDualSmul (p k).1 (fun l hl ↦ (hpL k l hl).1) (fun x hx ↦ (hpD k x hx).1) s) w 0 * carayolOpThetaProduct h₁ θ₀ q (fun k ↦ μ' k + carayolOpDualSmul (q k).1 (fun l hl ↦ (hqL k l hl).1) (fun x hx ↦ (hqD k x hx).1) s) w z) := by ring
    _ = _ := by rw [h_mc, h_pc, one_mul, one_mul]

private lemma carayolOrder_rat_denom {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    (T : Finset (carayolAlg D (cmCompositum F d))) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ T, (N : ℤ) • x ∈ carayolOrder 𝒪 d := by
  classical
  have h1 : ∀ x : carayolAlg D (cmCompositum F d), ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x ∈ carayolOrder 𝒪 d := fun x ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ ∃ n : ℕ, 0 < n ∧ (n : ℤ) • y ∈ carayolOrder 𝒪 d) (fun y hy ↦ ⟨1, one_pos, by simpa using hy⟩) ⟨1, one_pos, by simp⟩ ?_ ?_ (carayolOrder_span_rat 𝒪 d ▸ Submodule.mem_top)
    · rintro y₁ y₂ _ _ ⟨n₁, hn₁, hy₁⟩ ⟨n₂, hn₂, hy₂⟩; refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
      simp only [Nat.cast_mul, smul_add, mul_smul]; rw [smul_comm (n₁ : ℤ) (n₂ : ℤ) y₁]
      exact (carayolOrder 𝒪 d).add_mem ((carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₁ (n₂ : ℤ)) ((carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy₂ (n₁ : ℤ))
    · rintro q y _ ⟨n, hn, hy⟩; refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
      have hq : ((n * q.den : ℕ) : ℚ) * q = (q.num : ℚ) * (n : ℚ) := by rw [Nat.cast_mul, mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]; ring
      rw [show ((n * q.den : ℕ) : ℤ) • (q • y) = q.num • ((n : ℤ) • y) by simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_smul, hq]]
      exact (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem hy _
  choose n hn_pos hn_mem using h1; refine ⟨∏ x ∈ T, n x, Finset.prod_pos fun x _ ↦ hn_pos x, fun x hx ↦ ?_⟩
  rw [← Finset.mul_prod_erase T n hx, Nat.cast_mul, mul_comm (n x : ℤ), mul_smul]; exact (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem (hn_mem x) _

private lemma clear_rat_denom {q₀ : ℕ} (hq₀ : 0 < q₀) {x : ℚ} (hx : 0 < x) (hdvd : x.den ∣ q₀) : ∃ p : ℕ, 0 < p ∧ (p : ℚ) = (q₀ : ℚ) * x := by
  refine ⟨(q₀ / x.den) * x.num.natAbs, Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq₀ hdvd) x.den_pos) (Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne'), ?_⟩
  have h1 : ((q₀ / x.den : ℕ) : ℚ) * (x.den : ℚ) = (q₀ : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
  have h2 : (x.num.natAbs : ℚ) = (x.num : ℚ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le]
  calc ((q₀ / x.den * x.num.natAbs : ℕ) : ℚ) = ((q₀ / x.den : ℕ) : ℚ) * (x * (x.den : ℚ)) := by rw [Nat.cast_mul, h2, Rat.mul_den_eq_num]
    _ = (((q₀ / x.den : ℕ) : ℚ) * (x.den : ℚ)) * x := by ring
    _ = (q₀ : ℚ) * x := by rw [h1]

/-- **Positive-cone padding in `(carayolOrder 𝒪 d, carayolInv P.α)`**: produces a SINGLE odd
`Q`-coprime integer `r ≥ 3`, `m_D > 0`, a finite `ℤ`-generating set of `𝓞 E_d` padded to `r`,
padding of `β_d` to `r` (for `CarayolClassLaws`), and a finite `ℤ`-generating set `G_D` of
`𝒪.carrier` whose `m_D`-multiples each satisfy `a† a + ∑ b_k† b_k = r • 1` with all terms and
their `carayolInv P.α`-adjoints lying in `carayolOrder 𝒪 d`. -/
theorem exists_carayol_padding_rank_and_tuples {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ∃ (r m_D : ℕ), 3 ≤ r ∧ Odd r ∧ (∀ q ∈ Q, ¬ q ∣ r) ∧ 0 < m_D ∧
      New.Variety.HasPadding (cmCompositum F d) r 1 ∧ New.Variety.HasPadding (cmCompositum F d) r (carayolHalfInt F d) ∧
      ∃ (ι_D : Type) (_ : Fintype ι_D) (g_D : ι_D → 𝒪.carrier), AddSubgroup.closure (Set.range g_D) = ⊤ ∧
        ∀ j : ι_D, ∃ (n_j : ℕ) (b_j : Fin n_j → carayolAlg D (cmCompositum F d)),
          let a_j : carayolAlg D (cmCompositum F d) := (m_D : ℤ) • quatMap (algebraMap F (cmCompositum F d)) (g_D j).val
          a_j ∈ carayolOrder 𝒪 d ∧ carayolInv P.α a_j ∈ carayolOrder 𝒪 d ∧ (∀ k, b_j k ∈ carayolOrder 𝒪 d ∧ carayolInv P.α (b_j k) ∈ carayolOrder 𝒪 d) ∧
          (∃ l₁ l₂ : Fin n_j, l₁ ≠ l₂ ∧ b_j l₁ = 1 ∧ b_j l₂ = 1) ∧
          carayolInv P.α a_j * a_j + ∑ k : Fin n_j, carayolInv P.α (b_j k) * b_j k = (r : carayolAlg D (cmCompositum F d)) := by
  classical
  let _ := hindef; let E := cmCompositum F d; have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
  have hinv_invol : ∀ x : carayolAlg D E, carayolInv P.α (carayolInv P.α x) = x := carayolInv_involutive ha hb P.α_herm
  have hinv_mul : ∀ x y : carayolAlg D E, carayolInv P.α (x * y) = carayolInv P.α y * carayolInv P.α x := carayolInv_mul ha hb P.α
  have hinv_one : carayolInv P.α (1 : carayolAlg D E) = 1 := by
    rw [carayolInv, show carayolStar (1 : carayolAlg D E) = 1 from by ext <;> simp [carayolStar], mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv_add (x y : carayolAlg D E) : carayolInv P.α (x + y) = carayolInv P.α x + carayolInv P.α y := by
    rcases x with ⟨x₀, x₁, x₂, x₃⟩; rcases y with ⟨y₀, y₁, y₂, y₃⟩
    have hs : carayolStar (⟨x₀ + y₀, x₁ + y₁, x₂ + y₂, x₃ + y₃⟩ : carayolAlg D E) = carayolStar ⟨x₀, x₁, x₂, x₃⟩ + carayolStar ⟨y₀, y₁, y₂, y₃⟩ := by
      ext <;> simp [carayolStar, add_comm]
    change carayolInv P.α ⟨x₀ + y₀, x₁ + y₁, x₂ + y₂, x₃ + y₃⟩ = _; simp [carayolInv, hs, mul_add, add_mul]
  have hinv_qsmul (q : ℚ) (x : carayolAlg D E) : carayolInv P.α (q • x) = q • carayolInv P.α x := by
    have hs : carayolStar (q • x) = q • carayolStar x := by
      rcases x with ⟨_, _, _, _⟩; rw [Algebra.smul_def, Algebra.smul_def, show algebraMap ℚ (carayolAlg D E) q = ⟨algebraMap ℚ E q, 0, 0, 0⟩ from rfl]
      ext <;> simp [carayolStar]
    simp [carayolInv, hs]
  have hinv_zsmul (n : ℤ) (x : carayolAlg D E) : carayolInv P.α (n • x) = n • carayolInv P.α x := by simpa [← Int.cast_smul_eq_zsmul ℚ] using hinv_qsmul (n : ℚ) x
  have hinv_herm_mul (x : carayolAlg D E) : carayolInv P.α (carayolInv P.α x * x) = carayolInv P.α x * x := by rw [hinv_mul, hinv_invol]
  obtain ⟨s₀, hs₀_mem, hs₀_span⟩ := 𝒪.exists_fg; let bF := RingOfIntegers.basis F; let ι_D := Module.Free.ChooseBasisIndex ℤ (𝓞 F) × s₀
  let g_D : ι_D → 𝒪.carrier := fun ⟨i, y⟩ ↦ ⟨((bF i : 𝓞 F) : F) • (y : D.Carrier), by rw [Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem (bF i)) (hs₀_mem y.1 y.2)⟩
  have hg_span : AddSubgroup.closure (Set.range g_D) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _; obtain ⟨c, hc⟩ := hs₀_span x hx
    have hx_eq : (⟨x, hx⟩ : 𝒪.carrier) = ∑ y : s₀, ∑ i, (bF.repr (c y) i) • g_D (i, y) := by
      refine Subtype.ext ?_; dsimp only; rw [hc]; push_cast; refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcy : (c y : F) = ∑ i, (bF.repr (c y) i : F) * ((bF i : 𝓞 F) : F) := by simpa [map_sum, map_zsmul, zsmul_eq_mul] using (congrArg (algebraMap (𝓞 F) F) (bF.sum_repr (c y))).symm
      rw [hcy, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [g_D, mul_smul, ← Int.cast_smul_eq_zsmul F]
    rw [hx_eq]; exact AddSubgroup.sum_mem _ fun y _ ↦ AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self (i, y))) _
  let B_herm : Submodule ℚ (carayolAlg D E) :=
    { carrier := {x | carayolInv P.α x = x}, add_mem' := fun hx hy ↦ by rw [Set.mem_ofPred_eq, hinv_add, hx, hy]
      zero_mem' := by simp [carayolInv, show carayolStar (0 : carayolAlg D E) = 0 from by ext <;> simp [carayolStar]]
      smul_mem' := fun q _ hx ↦ by rw [Set.mem_ofPred_eq, hinv_qsmul, hx] }
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have _ : 0 < Module.finrank ℚ F := Module.finrank_pos
  have _ : Module.Finite ℚ (carayolAlg D E) := Module.finite_of_finrank_pos (by rw [carayolAlg_finrank_rat D E (cmCompositum_finrank_eq_two F hd)]; positivity)
  let bH := Module.finBasis ℚ B_herm; let m : ℕ := Module.finrank ℚ B_herm
  have hm_pos : 0 < m := by have : Nontrivial B_herm := ⟨⟨⟨1, hinv_one⟩, 0, by simp [Subtype.ext_iff]⟩⟩; exact Module.finrank_pos
  let z_val : Fin m → carayolAlg D E := fun i ↦ (bH i).1; have hz_herm (i : Fin m) : carayolInv P.α (z_val i) = z_val i := (bH i).2
  have hz_sq_mem : ∑ k : Fin m, z_val k * z_val k ∈ B_herm := B_herm.sum_mem fun k _ ↦ by change carayolInv P.α (z_val k * z_val k) = z_val k * z_val k; rw [hinv_mul, hz_herm]
  let c : Fin m → ℚ := fun i ↦ bH.repr ⟨∑ k : Fin m, z_val k * z_val k, hz_sq_mem⟩ i
  have hc_sum : ∑ i : Fin m, c i • z_val i = ∑ k : Fin m, z_val k * z_val k := by simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bH.sum_repr ⟨∑ k : Fin m, z_val k * z_val k, hz_sq_mem⟩)
  let g_map (j : ι_D) : carayolAlg D E := quatMap (algebraMap F E) (g_D j).val; let u (j : ι_D) (i : Fin m) : ℚ := bH.repr ⟨carayolInv P.α (g_map j) * g_map j, hinv_herm_mul _⟩ i
  have hu_sum (j : ι_D) : ∑ i : Fin m, u j i • z_val i = carayolInv P.α (g_map j) * g_map j := by simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (bH.sum_repr ⟨carayolInv P.α (g_map j) * g_map j, hinv_herm_mul _⟩)
  let C_max : ℚ := ∑ i : Fin m, |c i| + 1; let ε : ℚ := 1 / (2 * C_max); have hC_pos : 0 < C_max := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos; have hε_pos : 0 < ε := by positivity
  let U_max : ℚ := (∑ j : ι_D, ∑ i : Fin m, |u j i|) + 1; let δ : ℚ := ε / (m * U_max); have hU_pos : 0 < U_max := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  have hmQ_pos : (0 : ℚ) < m := Nat.cast_pos.mpr hm_pos; have hδ_pos : 0 < δ := by positivity
  let β_pos (j : ι_D) (i : Fin m) : ℚ := 1 / (2 * m) - ε * c i / (4 * m) - δ * u j i / (4 * ε); let β_neg (j : ι_D) (i : Fin m) : ℚ := 1 / (2 * m) + ε * c i / (4 * m) + δ * u j i / (4 * ε)
  have hβ_pos (j : ι_D) (i : Fin m) : 0 < β_pos j i ∧ 0 < β_neg j i := by
    have hc_lt : |c i| < C_max := (Finset.single_le_sum (f := fun k ↦ |c k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans_lt (lt_add_one _)
    have hu_lt : |u j i| < U_max := ((Finset.single_le_sum (f := fun k ↦ |u j k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j' ↦ ∑ k, |u j' k|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))).trans_lt (lt_add_one _)
    have h1 : |ε * c i / (4 * m)| < 1 / (4 * m) := by rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos (by positivity : (0 : ℚ) < 4 * m)]; calc ε * |c i| / (4 * m) < ε * C_max / (4 * m) := by gcongr
      _ = 1 / (8 * m) := by dsimp [ε]; field_simp [hC_pos.ne', hmQ_pos.ne']; ring
      _ < 1 / (4 * m) := by gcongr; norm_num
    have h2 : |δ * u j i / (4 * ε)| < 1 / (4 * m) := by rw [abs_div, abs_mul, abs_of_pos hδ_pos, abs_of_pos (by positivity : (0 : ℚ) < 4 * ε)]; calc δ * |u j i| / (4 * ε) < δ * U_max / (4 * ε) := by gcongr
      _ = 1 / (4 * m) := by dsimp [δ]; field_simp [hε_pos.ne', hmQ_pos.ne', hU_pos.ne']
    rcases abs_lt.mp h1 with ⟨_, _⟩; rcases abs_lt.mp h2 with ⟨_, _⟩
    exact ⟨by dsimp [β_pos]; linarith [show 1 / (2 * (m : ℚ)) = 1 / (4 * m) + 1 / (4 * m) by ring], by dsimp [β_neg]; linarith [show 1 / (2 * (m : ℚ)) = 1 / (4 * m) + 1 / (4 * m) by ring]⟩
  let w_pos (i : Fin m) : carayolAlg D E := 1 + ε • z_val i; let w_neg (i : Fin m) : carayolAlg D E := 1 - ε • z_val i
  have hw_herm (i : Fin m) : carayolInv P.α (w_pos i) = w_pos i ∧ carayolInv P.α (w_neg i) = w_neg i :=
    ⟨by simp [w_pos, hinv_add, hinv_one, hinv_qsmul, hz_herm], by simp [w_neg, sub_eq_add_neg, hinv_add, hinv_one, show carayolInv P.α (-(ε • z_val i)) = -(ε • z_val i) by rw [← neg_smul, hinv_qsmul, hz_herm, neg_smul]]⟩
  have hid (j : ι_D) : δ • (carayolInv P.α (g_map j) * g_map j) + ∑ i : Fin m, (β_pos j i • (w_pos i * w_pos i) + β_neg j i • (w_neg i * w_neg i)) = 1 := by
    have hterm (i : Fin m) : β_pos j i • (w_pos i * w_pos i) + β_neg j i • (w_neg i * w_neg i) = (1 / (m : ℚ)) • (1 : carayolAlg D E) + (ε ^ 2 / (m : ℚ)) • (z_val i * z_val i) - (ε ^ 2 * c i / (m : ℚ) + δ * u j i) • z_val i := by
      have hp : w_pos i * w_pos i = 1 + (2 * ε) • z_val i + (ε ^ 2) • (z_val i * z_val i) := by simp only [w_pos, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      have hn : w_neg i * w_neg i = 1 - (2 * ε) • z_val i + (ε ^ 2) • (z_val i * z_val i) := by simp only [w_neg, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      have hs1 : β_pos j i + β_neg j i = 1 / (m : ℚ) := by dsimp [β_pos, β_neg]; ring
      have hs2 : (β_pos j i - β_neg j i) * (2 * ε) = -(ε ^ 2 * c i / (m : ℚ) + δ * u j i) := by dsimp [β_pos, β_neg]; field_simp [hε_pos.ne', hmQ_pos.ne']; ring
      rw [hp, hn]; calc β_pos j i • (1 + (2 * ε) • z_val i + ε ^ 2 • (z_val i * z_val i)) + β_neg j i • (1 - (2 * ε) • z_val i + ε ^ 2 • (z_val i * z_val i))
          = (β_pos j i + β_neg j i) • (1 : carayolAlg D E) + ((β_pos j i + β_neg j i) * ε ^ 2) • (z_val i * z_val i) + ((β_pos j i - β_neg j i) * (2 * ε)) • z_val i := by module
        _ = _ := by rw [hs1, hs2]; module
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_smul, mul_div_cancel₀ _ hmQ_pos.ne', one_smul, ← Finset.smul_sum]
    have hsm : ∑ x : Fin m, (ε ^ 2 * c x / (m : ℚ) + δ * u j x) • z_val x = (ε ^ 2 / (m : ℚ)) • (∑ x : Fin m, c x • z_val x) + δ • (∑ x : Fin m, u j x • z_val x) := by
      simp_rw [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    rw [hsm, hc_sum, hu_sum j]; module
  obtain ⟨s₀, hs₀_pos, hs₀_mem'⟩ := carayolOrder_rat_denom 𝒪 d ((Finset.univ.image w_pos) ∪ (Finset.univ.image w_neg) ∪ (Finset.univ.image fun j ↦ carayolInv P.α (g_map j)))
  have hw_ord (i : Fin m) : (s₀ : ℤ) • w_pos i ∈ carayolOrder 𝒪 d ∧ (s₀ : ℤ) • w_neg i ∈ carayolOrder 𝒪 d :=
    ⟨hs₀_mem' _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))), hs₀_mem' _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
  have hg_inv_ord (j : ι_D) : (s₀ : ℤ) • carayolInv P.α (g_map j) ∈ carayolOrder 𝒪 d := hs₀_mem' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let q₀ : ℕ := δ⁻¹.den * ∏ j : ι_D, ∏ i : Fin m, ((δ⁻¹ * β_pos j i).den * (δ⁻¹ * β_neg j i).den)
  have hq₀_pos : 0 < q₀ := Nat.mul_pos δ⁻¹.den_pos (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.mul_pos (Rat.den_nz _ |> Nat.pos_of_ne_zero) (Rat.den_nz _ |> Nat.pos_of_ne_zero))
  obtain ⟨r_δ, _, hr_δ⟩ := clear_rat_denom hq₀_pos (inv_pos.mpr hδ_pos) (dvd_mul_right _ _)
  choose p_pos _ hp_pos_eq using fun j i ↦ clear_rat_denom hq₀_pos (mul_pos (inv_pos.mpr hδ_pos) (hβ_pos j i).1)
    (dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (Finset.dvd_prod_of_mem (fun j' ↦ ∏ i', (δ⁻¹ * β_pos j' i').den * (δ⁻¹ * β_neg j' i').den) (Finset.mem_univ j)))) _)
  choose p_neg _ hp_neg_eq using fun j i ↦ clear_rat_denom hq₀_pos (mul_pos (inv_pos.mpr hδ_pos) (hβ_pos j i).2)
    (dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (Finset.dvd_prod_of_mem (fun j' ↦ ∏ i', (δ⁻¹ * β_pos j' i').den * (δ⁻¹ * β_neg j' i').den) (Finset.mem_univ j)))) _)
  let m_D : ℕ := q₀ * s₀; let r₀ : ℕ := (q₀ * s₀ ^ 2) * r_δ
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (New.Variety.eventually_hasPadding (1 : 𝓞 E)); obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (New.Variety.eventually_hasPadding (carayolHalfInt F d))
  let M_Q : ℕ := 2 * ∏ q ∈ Q, q; have hMQ_ge2 : 2 ≤ M_Q := Nat.le_mul_of_pos_right 2 (Finset.prod_pos fun q hq ↦ (hQ q hq).pos)
  let t₀ : ℕ := max 3 (max R₁ (max R₂ r₀)); let r : ℕ := 1 + t₀ * M_Q; have hr_ge : t₀ ≤ r := (Nat.le_mul_of_pos_right t₀ (lt_of_lt_of_le (by decide) hMQ_ge2)).trans (Nat.le_add_left _ 1)
  refine ⟨r, m_D, (le_max_left _ _).trans hr_ge, ⟨t₀ * ∏ q ∈ Q, q, by dsimp [r, M_Q]; ring⟩,
    fun q hq hdiv ↦ (hQ q hq).not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) 2) t₀)).mp (by simpa [add_comm] using hdiv)),
    Nat.mul_pos hq₀_pos hs₀_pos, hR₁ r ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hr_ge),
    hR₂ r ((le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans hr_ge), ι_D, inferInstance, g_D, hg_span, fun j ↦ ?_⟩
  let k₀ : ℕ := r - r₀; have hr0_le : r₀ ≤ t₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hk₀_ge : 2 ≤ k₀ := by have h3 : 3 ≤ t₀ := le_max_left _ _; have h2t : t₀ * 2 ≤ t₀ * M_Q := Nat.mul_le_mul_left t₀ hMQ_ge2; dsimp only [k₀, r]; omega
  have hr_eq : r₀ + k₀ = r := Nat.add_sub_cancel' (hr0_le.trans hr_ge)
  let κ_j := (Σ i : Fin m, Fin (q₀ * p_pos j i)) ⊕ (Σ i : Fin m, Fin (q₀ * p_neg j i)) ⊕ Fin k₀
  let f_j : κ_j → carayolAlg D E := Sum.elim (fun ⟨i, _⟩ ↦ (s₀ : ℤ) • w_pos i) (Sum.elim (fun ⟨i, _⟩ ↦ (s₀ : ℤ) • w_neg i) (fun _ ↦ 1))
  let e_j := (Fintype.equivFin κ_j).symm
  refine ⟨Fintype.card κ_j, f_j ∘ e_j, (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem (Subring.subset_closure (Or.inr ⟨(g_D j).1, (g_D j).2, rfl⟩)) _,
    by rw [hinv_zsmul, show (m_D : ℤ) = (q₀ : ℤ) * (s₀ : ℤ) by push_cast [m_D]; ring, mul_smul]; exact (carayolOrder 𝒪 d).toAddSubgroup.zsmul_mem (hg_inv_ord j) _,
    fun k ↦ by rcases hk_eq : e_j k with ⟨i, _⟩ | ⟨i, _⟩ | _ <;> simp only [Function.comp_apply, hk_eq, f_j, Sum.elim_inl, Sum.elim_inr] <;>
      [exact ⟨(hw_ord i).1, by rw [hinv_zsmul, (hw_herm i).1]; exact (hw_ord i).1⟩; exact ⟨(hw_ord i).2, by rw [hinv_zsmul, (hw_herm i).2]; exact (hw_ord i).2⟩;
      exact ⟨(carayolOrder 𝒪 d).one_mem, by rw [hinv_one]; exact (carayolOrder 𝒪 d).one_mem⟩],
    ⟨e_j.symm (.inr (.inr ⟨0, by omega⟩)), e_j.symm (.inr (.inr ⟨1, by omega⟩)), fun h ↦ Nat.zero_ne_one (congrArg Fin.val (Sum.inr.inj (Sum.inr.inj (e_j.symm.injective h)))), by change f_j (e_j (e_j.symm _)) = 1; rw [e_j.apply_symm_apply]; rfl, by change f_j (e_j (e_j.symm _)) = 1; rw [e_j.apply_symm_apply]; rfl⟩, ?_⟩
  rw [show (∑ k, carayolInv P.α ((f_j ∘ e_j) k) * (f_j ∘ e_j) k) = ∑ x : κ_j, carayolInv P.α (f_j x) * f_j x from Fintype.sum_equiv e_j _ _ (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [f_j, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hinv_one, one_mul, hinv_zsmul, (hw_herm _).1, (hw_herm _).2, nsmul_eq_mul]
  have h_scaled := congrArg (((m_D : ℚ) ^ 2 * δ⁻¹) • ·) (hid j)
  have h_lhs_rat : ((m_D : ℚ) ^ 2 * δ⁻¹) • (δ • (carayolInv P.α (g_map j) * g_map j) + ∑ i : Fin m, (β_pos j i • (w_pos i * w_pos i) + β_neg j i • (w_neg i * w_neg i))) =
      ((m_D : ℤ) • carayolInv P.α (g_map j)) * ((m_D : ℤ) • g_map j) +
        (∑ i : Fin m, (q₀ * p_pos j i : ℕ) • (((s₀ : ℤ) • w_pos i) * ((s₀ : ℤ) • w_pos i)) + ∑ i : Fin m, (q₀ * p_neg j i : ℕ) • (((s₀ : ℤ) • w_neg i) * ((s₀ : ℤ) • w_neg i))) := by
    simp only [smul_add, Finset.smul_sum, smul_smul]
    have hA : (m_D : ℚ) ^ 2 * δ⁻¹ * δ = ((m_D : ℤ) : ℚ) * ((m_D : ℤ) : ℚ) := by rw [mul_assoc, inv_mul_cancel₀ hδ_pos.ne', mul_one]; push_cast; ring
    have hB (i : Fin m) : (m_D : ℚ) ^ 2 * δ⁻¹ * β_pos j i = ((q₀ * p_pos j i : ℕ) : ℚ) * ((s₀ : ℤ) : ℚ) * ((s₀ : ℤ) : ℚ) := by push_cast [m_D]; rw [hp_pos_eq j i]; ring
    have hC (i : Fin m) : (m_D : ℚ) ^ 2 * δ⁻¹ * β_neg j i = ((q₀ * p_neg j i : ℕ) : ℚ) * ((s₀ : ℤ) : ℚ) * ((s₀ : ℤ) : ℚ) := by push_cast [m_D]; rw [hp_neg_eq j i]; ring
    simp_rw [hA, hB, hC, Finset.sum_add_distrib]; congr 1
    · simp only [smul_mul_assoc, mul_smul_comm, ← IsScalarTower.algebraMap_smul ℚ (m_D : ℤ), smul_smul, eq_intCast]
    · congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
      · simp only [smul_mul_assoc, mul_smul_comm, ← IsScalarTower.algebraMap_smul ℚ (q₀ * p_pos j i : ℕ), ← IsScalarTower.algebraMap_smul ℚ (s₀ : ℤ), smul_smul, eq_natCast, eq_intCast, mul_assoc]
      · simp only [smul_mul_assoc, mul_smul_comm, ← IsScalarTower.algebraMap_smul ℚ (q₀ * p_neg j i : ℕ), ← IsScalarTower.algebraMap_smul ℚ (s₀ : ℤ), smul_smul, eq_natCast, eq_intCast, mul_assoc]
  have h_rhs_rat : ((m_D : ℚ) ^ 2 * δ⁻¹) • (1 : carayolAlg D E) = (r₀ : carayolAlg D E) := by
    have hr0_eq : (m_D : ℚ) ^ 2 * δ⁻¹ = (r₀ : ℚ) := by push_cast [m_D, r₀]; rw [hr_δ]; ring
    rw [hr0_eq, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  rw [h_lhs_rat, h_rhs_rat] at h_scaled
  have h_scaled' : ((m_D : ℤ) • carayolInv P.α (g_map j)) * ((m_D : ℤ) • g_map j) +
      (∑ x : Fin m, ((q₀ * p_pos j x : ℕ) : carayolAlg D E) * (((s₀ : ℤ) • w_pos x) * ((s₀ : ℤ) • w_pos x)) +
       ∑ x : Fin m, ((q₀ * p_neg j x : ℕ) : carayolAlg D E) * (((s₀ : ℤ) • w_neg x) * ((s₀ : ℤ) • w_neg x))) = (r₀ : carayolAlg D E) := by
    simpa only [nsmul_eq_mul] using h_scaled
  dsimp only [g_map] at h_scaled'
  calc _ = (((m_D : ℤ) • carayolInv P.α (quatMap (algebraMap F E) (g_D j).val)) * ((m_D : ℤ) • quatMap (algebraMap F E) (g_D j).val) +
        (∑ x : Fin m, ((q₀ * p_pos j x : ℕ) : carayolAlg D E) * (((s₀ : ℤ) • w_pos x) * ((s₀ : ℤ) • w_pos x)) +
         ∑ x : Fin m, ((q₀ * p_neg j x : ℕ) : carayolAlg D E) * (((s₀ : ℤ) • w_neg x) * ((s₀ : ℤ) • w_neg x)))) + (k₀ : carayolAlg D E) := by simp only [mul_one]; abel
    _ = (r₀ : carayolAlg D E) + (k₀ : carayolAlg D E) := congrArg (· + (k₀ : carayolAlg D E)) h_scaled'
    _ = (r : carayolAlg D E) := by rw [← Nat.cast_add, hr_eq]

end Lib.HilbertGalois.Carayol
