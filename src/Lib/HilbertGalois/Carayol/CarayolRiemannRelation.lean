module

public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.HilbertGalois.Carayol.CarayolThetaNullFamily
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Speed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Self-contained Carayol Riemann theta relation & good-reduction cut-out ideals (PEL-free)

Proves the three analytic theta-relation engines on any `New.ThetaTori.IsHermitianAction L B F β`
with odd dual-torsion cardinality (zero `New.PEL E`, zero `WeilData`):
* `carayol_riemann_relation`: explicit bilinear Riemann theta relation (matching `RiemannRelation.lean:328`),
* `carayol_exists_peak_valuation`: peak-valuation theta-null indices (`u, -u, s - u`) for `3 ≤ r`,
* `carayol_theta_isCutOut_reduction`: `New.Variety.ThetaNull.IsCutOut` under `HasGoodReduction`.
-/

@[expose] public section

noncomputable section

open Complex Submodule QuotientAddGroup NNReal
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

private lemma val_eq_one_of_pow_eq_one {v : Valuation ℂ NNReal} {c : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hc : c ^ n = 1) : v c = 1 := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (pow_lt_one₀ zero_le hlt hn).ne (by rw [← map_pow, hc, map_one])
  · exact (one_lt_pow₀ hgt hn).ne' (by rw [← map_pow, hc, map_one])

section Helpers
open New.ThetaTori
variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R] [Module.Finite ℤ R]
  {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}

private abbrev IsLag (B : LatticeForm L) (Λ : AddSubgroup (CarayolDualTorsion B)) : Prop :=
  ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1
omit [IsDomain R] [Module.Finite ℤ R] in
private lemma carayolDualTorsionSmul_one (h : IsHermitianAction L B F β) (t : CarayolDualTorsion B) : carayolDualTorsionSmul h 1 t = t := by
  induction t using QuotientAddGroup.induction_on with | _ x => exact congrArg QuotientAddGroup.mk (by ext; simp)
private lemma card_nsmul_mem_L [Fintype (CarayolDualTorsion B)] {x : V} (hx : x ∈ B.dualLattice) : Nat.card (CarayolDualTorsion B) • x ∈ L := by
  have h0 : (Nat.card (CarayolDualTorsion B) • QuotientAddGroup.mk ⟨x, hx⟩ : CarayolDualTorsion B) = 0 := by rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
omit [IsDomain R] [Module.Finite ℤ R] in
private lemma carayolRescaled_multiplier_sq (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {u : V} (hu : u ∈ B.dualLattice) : (carayolRescaledAction h hodd).multiplier u ^ 2 = 1 := by
  obtain ⟨m, hm⟩ := hu _ (h.map_mem β _ (card_nsmul_mem_L hu))
  have h1 : B.riemannForm (F β (Nat.card (CarayolDualTorsion B) • u)) u = -m := by rw [New.riemannForm_swap, hm]
  have h_rf : B.riemannForm (F (carayolRescaledBeta B β) u) u = -m := by
    rw [show F (carayolRescaledBeta B β) u = F β (Nat.card (CarayolDualTorsion B) • u) - (Nat.card (CarayolDualTorsion B) / 2) • u by simp [carayolRescaledBeta, map_nsmul],
      map_sub, LinearMap.sub_apply, h1, map_nsmul, LinearMap.smul_apply, New.riemannForm_self, smul_zero, sub_zero]
  simp only [IsHermitianAction.multiplier, canonicalMultiplier, sq, ← Complex.exp_add, ← two_mul, h_rf, Complex.exp_eq_one_iff]; exact ⟨-m, by push_cast; ring⟩
private lemma carayolThetaProduct_thetaShift_aux (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {θ₀ : V → ℂ} {K : Type} [Fintype K] {r : ℕ} {p : K → R × R}
    {μ μ' : K → CarayolDualTorsion B} {t : CarayolDualTorsion B}
    (hp : ∑ k : K, star (p k).1 * (p k).1 = (r : R) ∧ ∑ k : K, star (p k).1 * (p k).2 = 0)
    (hμ : ∑ k : K, carayolDualTorsionSmul h (star (p k).1) (μ k) = t) (w u : V) {v : V} (hv : v ∈ B.dualLattice) (c : K → ℂ)
    (h_shift : ∀ k : K, B.thetaShift (F (p k).1 u) (carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (μ k)) =
      (c k * B.riemannPhase (F (p k).1 v) ((μ k).out : V)) • carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (μ' k))
    (hc : ∏ k : K, c k = (carayolRescaledAction h hodd).multiplier u ^ r) (z : V) :
    (r • B).thetaShift u (carayolThetaProduct (carayolRescaledAction h hodd) θ₀ p μ w) z =
      ((carayolRescaledAction h hodd).multiplier u ^ r * B.riemannPhase v (t.out : V)) * carayolThetaProduct (carayolRescaledAction h hodd) θ₀ p μ' w z := by
  let h₁ := carayolRescaledAction h hodd
  have h_norm (z' : V) : ∑ k : K, B u (F (star (p k).1 * (p k).1) z') = r * B u z' := by simpa [map_sum, Finset.mul_sum, map_mul, mul_apply_eq_comp] using congrArg (fun a : R ↦ B u (F a z')) hp.1
  have h_orth : ∑ k : K, B u (F (star (p k).1 * (p k).2) w) = 0 := by simpa [map_sum, map_mul, mul_apply_eq_comp] using congrArg (fun a : R ↦ B u (F a w)) hp.2
  have h_adj_add (k : K) : B (F (p k).1 u) (F (p k).1 z + F (p k).2 w) = B u (F (star (p k).1 * (p k).1) z) + B u (F (star (p k).1 * (p k).2) w) := by
    rw [map_add, h.adjoint, h.adjoint, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  have h_adj_self (k : K) : B (F (p k).1 u) (F (p k).1 u) = B u (F (star (p k).1 * (p k).1) u) := by rw [h.adjoint, map_mul, mul_apply_eq_comp]
  have h_prod : (r • B).thetaShift u (carayolThetaProduct h₁ θ₀ p μ w) z = ∏ k : K, B.thetaShift (F (p k).1 u) (carayolThetaCoord h₁ θ₀ (μ k)) (F (p k).1 z + F (p k).2 w) := by
    simp only [New.thetaShift_apply, smul_apply, nsmul_eq_mul, carayolThetaProduct, Finset.prod_mul_distrib, ← Complex.exp_sum]
    refine congrArg₂ (· * ·) (congrArg Complex.exp ?_) (Finset.prod_congr rfl fun k _ ↦ by rw [map_add, add_right_comm])
    simp only [h_adj_add, h_adj_self, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_div, h_orth, h_norm, add_zero]
  have h_phase : ∏ k : K, B.riemannPhase (F (p k).1 v) ((μ k).out : V) = B.riemannPhase v (t.out : V) := by
    have h_term (k : K) : QuotientAddGroup.mk ⟨F (star (p k).1) ((μ k).out : V), carayol_map_mem_dualLattice h _ (μ k).out.2⟩ =
        carayolDualTorsionSmul h (star (p k).1) (μ k) := by (conv_rhs => rw [← QuotientAddGroup.out_eq' (μ k)]); rfl
    have h0 : QuotientAddGroup.mk (∑ k : K, (⟨F (star (p k).1) ((μ k).out : V), carayol_map_mem_dualLattice h _ (μ k).out.2⟩ : B.dualLattice) - t.out) = (0 : CarayolDualTorsion B) := by
      simpa [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sum, h_term] using sub_eq_zero.mpr hμ
    obtain ⟨m, hm⟩ := hv _ ((QuotientAddGroup.eq_zero_iff _).mp h0 : B.dualLattice.subtype _ ∈ L)
    have h_rf (k : K) : B.riemannForm (F (p k).1 v) ((μ k).out : V) = B.riemannForm v (F (star (p k).1) ((μ k).out : V)) := by simp [New.riemannForm_def, h.adjoint, star_star]
    have h_sum_eq : ∑ k : K, B.riemannForm v (F (star (p k).1) ((μ k).out : V)) = B.riemannForm v (t.out : V) + m := by
      rw [← map_sum, eq_comm, ← hm, ← map_add, Submodule.coe_subtype, Submodule.coe_sub, Submodule.coe_sum, add_sub_cancel]
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, h_rf, h_sum_eq, mul_add, Complex.exp_add, mul_comm _ (m : ℂ)]
  rw [h_prod]; simp only [fun k ↦ congrFun (h_shift k) (F (p k).1 z + F (p k).2 w), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, hc, h_phase]; rfl
omit [IsDomain R] [Module.Finite ℤ R] in
private lemma prod_carayolMultiplier (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {K : Type} [Fintype K] {r : ℕ} {a : K → R} (ha : ∑ k : K, star (a k) * a k = (r : R)) (u : V) :
    ∏ k : K, (carayolRescaledAction h hodd).multiplier (F (a k) u) = (carayolRescaledAction h hodd).multiplier u ^ r := by
  have h1 (k : K) : F (carayolRescaledBeta B β * (star (a k) * a k)) u = F (star (a k)) (F (carayolRescaledBeta B β) (F (a k) u)) := by
    rw [show carayolRescaledBeta B β * (star (a k) * a k) = star (a k) * (carayolRescaledBeta B β * a k) by ring, map_mul, map_mul]; rfl
  have h_rf (k : K) : B.riemannForm (F (carayolRescaledBeta B β) (F (a k) u)) (F (a k) u) = B.riemannForm (F (carayolRescaledBeta B β * (star (a k) * a k)) u) u := by
    simp only [New.riemannForm_def, show B (F (carayolRescaledBeta B β * (star (a k) * a k)) u) u = B (F (carayolRescaledBeta B β) (F (a k) u)) (F (a k) u) by rw [h1, h.adjoint, star_star],
      show B u (F (carayolRescaledBeta B β * (star (a k) * a k)) u) = B (F (a k) u) (F (carayolRescaledBeta B β) (F (a k) u)) by rw [h1, ← h.adjoint (a k)]]
  have h_sum : ∑ k : K, B.riemannForm (F (carayolRescaledBeta B β * (star (a k) * a k)) u) u = r * B.riemannForm (F (carayolRescaledBeta B β) u) u := by
    simpa [Finset.mul_sum, map_sum, nsmul_eq_mul] using congrArg (fun c : R ↦ B.riemannForm (F (carayolRescaledBeta B β * c) u) u) ha
  simp only [IsHermitianAction.multiplier, canonicalMultiplier, ← Complex.exp_sum, ← Complex.exp_natCast_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, h_rf, h_sum, Complex.ofReal_mul, Complex.ofReal_natCast]; congr 1; ring
private lemma carayolThetaCoord_ne_zero (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {θ₀ : V → ℂ} (hθ₀_ne : θ₀ ≠ 0) (t : CarayolDualTorsion B) :
    carayolThetaCoord (carayolRescaledAction h hodd) θ₀ t ≠ 0 := fun h0 ↦ hθ₀_ne <| by
  let h₁ := carayolRescaledAction h hodd; simp only [carayolThetaCoord, IsHermitianAction.normShift, normalizedShift, LinearMap.smul_apply] at h0
  have h1 := congrArg (B.thetaShift (-t.out)) h0; rw [map_smul, map_zero, show B.thetaShift (-t.out) (B.thetaShift t.out θ₀) = θ₀ from by simpa using h₁.isAppellHumbert.thetaShift_thetaShift (-t.out) t.out (f := θ₀)] at h1
  exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero (Complex.exp_ne_zero _))
variable [New.IsFullRankLattice L]
private lemma rescaled_map_mem_lagrangian (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : IsLag B Λ) {u : V} (hu : u ∈ lagrangianLattice B Λ) : F (carayolRescaledBeta B β) u ∈ lagrangianLattice B Λ := by
  obtain ⟨h_le, -, h_self⟩ := lagrangianLattice_isFullRank_and_selfDual h hΛ
  rw [show F (carayolRescaledBeta B β) u = F β (Nat.card (CarayolDualTorsion B) • u) - (Nat.card (CarayolDualTorsion B) / 2) • u by simp [carayolRescaledBeta, map_nsmul]]
  exact Submodule.sub_mem _ (h_le (h.map_mem β _ (card_nsmul_mem_L fun l hl ↦ (h_self.ge hu) l (h_le hl)))) (nsmul_mem hu _)
private lemma carayol_isAppellHumbert_of_le (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : IsLag B Λ)
    {L' : Submodule ℤ V} (hL' : L' ≤ lagrangianLattice B Λ) : New.IsAppellHumbert (L := L') B (carayolRescaledAction h hodd).multiplier :=
  isAppellHumbert_canonicalMultiplier (carayolRescaledAction h hodd).riemannForm_apply_beta_eq_sub (fun x y ↦ by rw [h.conj_symm x y, Complex.conj_re])
    fun u hu w hw ↦ ((lagrangianLattice_isFullRank_and_selfDual h hΛ).2.2.ge (rescaled_map_mem_lagrangian h hΛ (hL' hu))) w (hL' hw)
private lemma carayolThetaCoord_eq_normShift (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : IsLag B Λ)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier)
    {x : B.dualLattice} {t : CarayolDualTorsion B} (hx : QuotientAddGroup.mk x = t) : carayolThetaCoord (carayolRescaledAction h hodd) θ₀ t = (carayolRescaledAction h hodd).normShift (x : V) θ₀ := by
  let h₁ := carayolRescaledAction h hodd; have _ := h₁.isAppellHumbert
  obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add (L.submoduleOf B.dualLattice).toAddSubgroup x
  have h_fixed : h₁.normShift (l.1 : V) θ₀ = θ₀ := (mem_thetaSpace_iff_normalizedShift.mp hθ₀).2 _ ((lagrangianLattice_isFullRank_and_selfDual h hΛ).1 l.2)
  obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₁ (carayolRescaledBeta B β) x.2) _ l.2
  have h_phase : B.riemannPhase (F (carayolRescaledBeta B β) x) (l.1 : V) = 1 := by simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, show B.riemannForm (F (carayolRescaledBeta B β) x) (l.1 : V) = m from hm, mul_comm _ (m : ℂ)]
  rw [carayolThetaCoord, show (t.out : V) = (x : V) + (l.1 : V) by rw [← hx]; exact congrArg (fun z : B.dualLattice ↦ (z : V)) hl, ← one_smul ℂ (h₁.normShift ((x : V) + (l.1 : V)) θ₀),
    ← h_phase, ← h₁.isAppellHumbert.normalizedShift_normalizedShift h₁.riemannForm_apply_beta_eq_sub, h_fixed]
private lemma thetaShift_carayolThetaCoord (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : IsLag B Λ)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier) (x : B.dualLattice) (s : CarayolDualTorsion B) :
    B.thetaShift (x : V) (carayolThetaCoord (carayolRescaledAction h hodd) θ₀ s) =
      ((carayolRescaledAction h hodd).multiplier (x : V) * B.riemannPhase (F (carayolRescaledBeta B β) x) (s.out : V)) • carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (QuotientAddGroup.mk x + s) := by
  let h₁ := carayolRescaledAction h hodd; rw [show B.thetaShift (x : V) (carayolThetaCoord h₁ θ₀ s) = h₁.multiplier (x : V) • h₁.normShift (x : V) (carayolThetaCoord h₁ θ₀ s) by
    simp [normalizedShift, canonicalMultiplier, smul_smul], carayolThetaCoord, h₁.isAppellHumbert.normalizedShift_normalizedShift h₁.riemannForm_apply_beta_eq_sub,
    ← Submodule.coe_add x s.out, ← carayolThetaCoord_eq_normShift h hodd hΛ hθ₀ (by rw [QuotientAddGroup.mk_add, out_eq']), smul_smul]
private lemma thetaNorm_carayolThetaCoord (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : IsLag B Λ)
    {v : Valuation ℂ NNReal} {r : ℕ} (hG : HasGoodReduction B (carayolRescaledAction h hodd).multiplier v r)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier) (t : CarayolDualTorsion B) :
    B.thetaNorm v (carayolThetaCoord (carayolRescaledAction h hodd) θ₀ t) = B.thetaNorm v (carayolThetaCoord (carayolRescaledAction h hodd) θ₀ 0) := by
  let h₁ := carayolRescaledAction h hodd; have h_ts := thetaShift_carayolThetaCoord h hodd hΛ hθ₀ t.out 0; rw [add_zero, QuotientAddGroup.out_eq'] at h_ts
  have h_val_m : v (h₁.multiplier (t.out : V)) = 1 := val_eq_one_of_pow_eq_one (n := 2) (by positivity) (carayolRescaled_multiplier_sq h hodd t.out.2)
  obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₁ (carayolRescaledBeta B β) t.out.2) _ ((QuotientAddGroup.eq_zero_iff _).mp (QuotientAddGroup.out_eq' (0 : CarayolDualTorsion B)))
  have h_val_p : v (B.riemannPhase (F (carayolRescaledBeta B β) t.out) ((0 : CarayolDualTorsion B).out : V)) = 1 := by
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, show B.riemannForm (F (carayolRescaledBeta B β) t.out) ((0 : CarayolDualTorsion B).out : V) = m from hm, mul_comm _ (m : ℂ)]
  calc B.thetaNorm v (carayolThetaCoord h₁ θ₀ t) = B.thetaNorm v (B.thetaShift (t.out : V) (carayolThetaCoord h₁ θ₀ 0)) := by rw [h_ts, thetaNorm_smul, map_mul, h_val_m, h_val_p, mul_one, one_mul]
    _ = B.thetaNorm v (carayolThetaCoord h₁ θ₀ 0) := hG.thetaNorm_thetaShift t.out.2
end Helpers

section CarayolRiemannTheorems
open New.ThetaTori MvPolynomial
variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R] [Module.Finite ℤ R]
  {L : Submodule ℤ V} [New.IsFullRankLattice L] {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}

/-- **Explicit bilinear Riemann theta relation** (Carayol PEL-free version of
`RiemannRelation.lean:328`): for `h₁ = carayolRescaledAction h hodd`, `r ≥ 2`, `L_r ≤ L_Λ`,
and Riemann tuples `p, q : K → R × R` with matching weighted index sums `t`,
`|T| · P_q(μ'; 0) · P_p(μ; z) = √[B∨ : L_r] · ∑_{s ∈ T} P_p(μ - a s; 0) · P_q(μ' + a' s; z)`. -/
theorem carayol_riemann_relation (h : New.ThetaTori.IsHermitianAction L B F β)
    [Fintype (CarayolDualTorsion B)] (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier)
    {K : Type} [Fintype K] {r : ℕ} (hr : 2 ≤ r)
    (hL₀_div : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {p q : K → R × R} {μ μ' : K → CarayolDualTorsion B} {t : CarayolDualTorsion B}
    (hp : ∑ k : K, star (p k).1 * (p k).1 = (r : R) ∧ ∑ k : K, star (p k).1 * (p k).2 = 0)
    (hq : ∑ k : K, star (q k).1 * (q k).1 = (r : R) ∧ ∑ k : K, star (q k).1 * (q k).2 = 0)
    (hμ : ∑ k : K, carayolDualTorsionSmul h (star (p k).1) (μ k) = t)
    (hμ' : ∑ k : K, carayolDualTorsionSmul h (star (q k).1) (μ' k) = t)
    (w z : V) :
    (Fintype.card (CarayolDualTorsion B) : ℂ) *
        carayolThetaProduct (carayolRescaledAction h hodd) θ₀ q μ' w 0 *
        carayolThetaProduct (carayolRescaledAction h hodd) θ₀ p μ w z =
      ((carayolRTorsionLattice L r).toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt *
        ∑ s : CarayolDualTorsion B,
          carayolThetaProduct (carayolRescaledAction h hodd) θ₀ p
            (fun k ↦ μ k - carayolDualTorsionSmul h (p k).1 s) w 0 *
          carayolThetaProduct (carayolRescaledAction h hodd) θ₀ q
            (fun k ↦ μ' k + carayolDualTorsionSmul h (q k).1 s) w z := by
  let h₁ := carayolRescaledAction h hodd; let Lr := carayolRTorsionLattice L r; have hr0 : r ≠ 0 := by omega
  have hL_le : L ≤ Lr := fun _ hx ↦ nsmul_mem hx r; have _ : DiscreteTopology (lagrangianLattice B Λ) := (lagrangianLattice_isFullRank_and_selfDual h hΛ).2.1.toDiscreteTopology
  have _ : DiscreteTopology Lr := DiscreteTopology.of_continuous_injective (continuous_inclusion hL₀_div) (Submodule.inclusion_injective hL₀_div)
  have _ : IsZLattice ℝ Lr := { span_top := eq_top_mono (Submodule.span_mono hL_le) (IsZLattice.span_top (K := ℝ) (L := L)) }
  have h_dual : (r • B).dualLattice (L := Lr) = B.dualLattice := le_antisymm (dualLattice_nsmul_le hr0 fun _ h' ↦ h') fun u hu l hl ↦ by simpa using hu (r • l) hl
  let pt (s : CarayolDualTorsion B) : (r • B).dualLattice (L := Lr) := ⟨s.out, h_dual.ge s.out.2⟩
  have h_perm (u : (r • B).dualLattice (L := Lr)) : ∃ e : CarayolDualTorsion B ≃ CarayolDualTorsion B, ∀ s, ↑(u + pt s - pt (e s)) ∈ Lr := by
    let u' : B.dualLattice := ⟨u.1, h_dual.le u.2⟩; refine ⟨Equiv.addLeft (QuotientAddGroup.mk u'), fun s ↦ hL_le ?_⟩
    exact (QuotientAddGroup.eq_zero_iff _).mp (by change QuotientAddGroup.mk (u' + s.out - (QuotientAddGroup.mk u' + s).out) = (0 : CarayolDualTorsion B); simp)
  have h_prod_mem : ∀ {p₀ : K → R × R} {μ₀ : K → CarayolDualTorsion B},
      (∑ k : K, star (p₀ k).1 * (p₀ k).1 = (r : R) ∧ ∑ k : K, star (p₀ k).1 * (p₀ k).2 = 0) → (∑ k : K, carayolDualTorsionSmul h (star (p₀ k).1) (μ₀ k) = t) →
      carayolThetaProduct h₁ θ₀ p₀ μ₀ w ∈ (r • B).thetaSpace (L := Lr) fun l ↦ (h₁.multiplier ^ r) l * B.riemannPhase l (t.out : V) := by
    intro p₀ μ₀ hp₀ hμ₀
    have _ (s : CarayolDualTorsion B) : Differentiable ℂ (carayolThetaCoord h₁ θ₀ s) := by
      change Differentiable ℂ ((h₁.multiplier s.out)⁻¹ • B.thetaShift s.out θ₀); exact (New.differentiable_thetaShift B s.out (New.differentiable_of_mem_thetaSpace hθ₀)).const_smul _
    refine ⟨by fun_prop [carayolThetaProduct], fun l hl z' ↦ ?_⟩
    have h_ts := carayolThetaProduct_thetaShift_aux h hodd hp₀ hμ₀ w l
      (fun m hm ↦ ((lagrangianLattice_isFullRank_and_selfDual h hΛ).2.2.ge (hL₀_div hl)) m ((lagrangianLattice_isFullRank_and_selfDual h hΛ).1 hm))
      (fun k ↦ h₁.multiplier (F (p₀ k).1 l)) (fun k ↦ New.thetaShift_of_mem
        (Submodule.smul_mem _ _ ((carayol_isAppellHumbert_of_le h hodd hΛ le_rfl).thetaShift_mem hθ₀ (μ₀ k).out))
        (hL₀_div (show r • F (p₀ k).1 l ∈ L by rw [← map_nsmul]; exact h.map_mem _ _ hl))) (prod_carayolMultiplier h hodd hp₀.1 l) z'
    rw [New.thetaShift_apply] at h_ts; have h_m := congrArg (Complex.exp ((r • B) l z' + (r • B) l l / 2) * ·) h_ts
    simp only [← mul_assoc, ← Complex.exp_add, show (r • B) l z' + (r • B) l l / 2 + (-((r • B) l l / 2) + -(r • B) l z') = 0 by ring, Complex.exp_zero, one_mul] at h_m
    simp only [h_m, Pi.pow_apply, div_eq_mul_inv]; ring
  have _ : New.IsPosRiemann (r • B) := New.isPosRiemann_of_re_pos (h₁.nsmul hr0).pos
  have h_appell := ((carayol_isAppellHumbert_of_le h hodd hΛ hL₀_div).nsmul r).mul_riemannPhase (t.out : V) B
    |>.sum_shift_mul_shift (CarayolDualTorsion B) pt h_perm ⟨_, h_prod_mem hq hμ'⟩ ⟨_, h_prod_mem hp hμ⟩ 0 z
  rw [← congrArg (Lr.toAddSubgroup.relIndex ·) (congrArg Submodule.toAddSubgroup h_dual), ← h_appell]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h_shift_fn (p₀ : K → R × R) (μ₀ : K → CarayolDualTorsion B) (hμ₀ : ∑ k : K, carayolDualTorsionSmul h (star (p₀ k).1) (μ₀ k) = t)
      (hp₀ : ∑ k : K, star (p₀ k).1 * (p₀ k).1 = (r : R) ∧ ∑ k : K, star (p₀ k).1 * (p₀ k).2 = 0) (x : B.dualLattice) (z₀ : V) :
      (r • B).thetaShift (x : V) (carayolThetaProduct h₁ θ₀ p₀ μ₀ w) z₀ = (h₁.multiplier (x : V) ^ r * B.riemannPhase (F (carayolRescaledBeta B β) x) (t.out : V)) *
        carayolThetaProduct h₁ θ₀ p₀ (fun k ↦ μ₀ k + carayolDualTorsionSmul h (p₀ k).1 (QuotientAddGroup.mk x)) w z₀ := by
    refine carayolThetaProduct_thetaShift_aux h hodd hp₀ hμ₀ w (x : V) (carayol_map_mem_dualLattice h _ x.2) (fun k ↦ h₁.multiplier (F (p₀ k).1 x)) (fun k ↦ ?_) (prod_carayolMultiplier h hodd hp₀.1 x) z₀
    have h1 := thetaShift_carayolThetaCoord h hodd hΛ hθ₀ ⟨F (p₀ k).1 x, carayol_map_mem_dualLattice h _ x.2⟩ (μ₀ k); rw [action_comm (carayolRescaledBeta B β) (p₀ k).1 (x : V)] at h1
    rwa [show QuotientAddGroup.mk (⟨F (p₀ k).1 x, carayol_map_mem_dualLattice h _ x.2⟩ : B.dualLattice) =
      carayolDualTorsionSmul h (p₀ k).1 (QuotientAddGroup.mk x) from rfl, add_comm (carayolDualTorsionSmul h (p₀ k).1 (QuotientAddGroup.mk x))] at h1
  have h_smul_neg (a : R) : carayolDualTorsionSmul h a (-s) = -carayolDualTorsionSmul h a s := by
    induction s using QuotientAddGroup.induction_on with | _ x =>
    change QuotientAddGroup.mk (⟨F a (-x.1), _⟩ : B.dualLattice) = -QuotientAddGroup.mk (⟨F a x.1, _⟩ : B.dualLattice); rw [← QuotientAddGroup.mk_neg]; congr 1; ext; simp
  have h_mc : h₁.multiplier (s.out : V) ^ r * h₁.multiplier (s.out : V) ^ r = 1 := by rw [← mul_pow, ← sq, carayolRescaled_multiplier_sq h hodd s.out.2, one_pow]
  have h_pc : B.riemannPhase (F (carayolRescaledBeta B β) (-s.out : V)) (t.out : V) * B.riemannPhase (F (carayolRescaledBeta B β) (s.out : V)) (t.out : V) = 1 := by
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, ← Complex.exp_add]
  rw [show -(pt s : V) = ↑(-s.out) from rfl, h_shift_fn p μ hμ hp (-s.out) 0, show (pt s : V) = ↑s.out from rfl, h_shift_fn q μ' hμ' hq s.out z]
  simp only [QuotientAddGroup.mk_neg, QuotientAddGroup.out_eq', h_smul_neg, ← sub_eq_add_neg, Submodule.coe_neg,
    show h₁.multiplier (-(s.out : V)) = h₁.multiplier (s.out : V) by simp [IsHermitianAction.multiplier, canonicalMultiplier]]
  calc _ = (h₁.multiplier (s.out : V) ^ r * h₁.multiplier (s.out : V) ^ r) * (B.riemannPhase (F (carayolRescaledBeta B β) (-s.out : V)) (t.out : V) *
        B.riemannPhase (F (carayolRescaledBeta B β) (s.out : V)) (t.out : V)) * (carayolThetaProduct h₁ θ₀ p (fun k ↦ μ k - carayolDualTorsionSmul h (p k).1 s) w 0 *
          carayolThetaProduct h₁ θ₀ q (fun k ↦ μ' k + carayolDualTorsionSmul h (q k).1 s) w z) := by ring
    _ = _ := by rw [h_mc, h_pc, one_mul, one_mul]

/-- **Peak-valuation theta-null indices**: under `HasGoodReduction`, `3 ≤ r`, odd `#T`, and
`v (#T) = 1`, for every `s ∈ CarayolDualTorsion B` there exists `o` such that `o`, `-o`, and
`s - o` simultaneously maximize `v (carayolThetaNull h₁ θ₀ t)`. -/
theorem carayol_exists_peak_valuation (h : New.ThetaTori.IsHermitianAction L B F β)
    [Fintype (CarayolDualTorsion B)] (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {v : Valuation ℂ NNReal} {r : ℕ} (hr3 : 3 ≤ r)
    (hG : New.ThetaTori.HasGoodReduction B (carayolRescaledAction h hodd).multiplier v r)
    (hvT : v (Nat.card (CarayolDualTorsion B)) = 1)
    (hL₀_div : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {θ₀ : V → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier)
    (hθ₀_ne : θ₀ ≠ 0)
    (h_nonvan0 : ∃ t : CarayolDualTorsion B,
      carayolThetaNull (carayolRescaledAction h hodd) θ₀ t ≠ 0)
    (s : CarayolDualTorsion B) :
    ∃ o : CarayolDualTorsion B, ∀ t : CarayolDualTorsion B,
      (t = o ∨ t = -o ∨ t = s - o) →
      ∀ t' : CarayolDualTorsion B,
        v (carayolThetaNull (carayolRescaledAction h hodd) θ₀ t') ≤
          v (carayolThetaNull (carayolRescaledAction h hodd) θ₀ t) := by
  let h₁ := carayolRescaledAction h hodd; obtain ⟨k, hr_eq⟩ : ∃ k : ℕ, r = 2 + k + 1 := Nat.exists_eq_add_of_lt hr3
  obtain ⟨o, ho⟩ := Finite.exists_max fun t : CarayolDualTorsion B ↦ v (carayolThetaNull h₁ θ₀ t)
  obtain ⟨u, hu⟩ := Finite.exists_max fun t : CarayolDualTorsion B ↦ v (carayolThetaNull h₁ θ₀ (s - t)) ⊓ v (carayolThetaNull h₁ θ₀ (-t))
  set top : ℝ≥0 := v (carayolThetaNull h₁ θ₀ o); set best : ℝ≥0 := v (carayolThetaNull h₁ θ₀ (s - u)) ⊓ v (carayolThetaNull h₁ θ₀ (-u))
  have h_top : carayolThetaNull h₁ θ₀ o ≠ 0 := by obtain ⟨t₀, ht₀⟩ := h_nonvan0; exact fun h0 ↦ ht₀ (by simpa [top, h0] using ho t₀)
  have h_mem (t : CarayolDualTorsion B) : carayolThetaCoord h₁ θ₀ t ∈ B.thetaSpace h₁.multiplier := (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀ hθ₀_ne).1 t
  set ρ : ℝ≥0 := B.thetaNorm v (carayolThetaCoord h₁ θ₀ 0); have hρ : 0 < ρ := hG.thetaNorm_pos (h_mem 0) (carayolThetaCoord_ne_zero h hodd hθ₀_ne 0)
  have h_size_mem (t : CarayolDualTorsion B) : B.sizeAt v (carayolThetaCoord h₁ θ₀ t) ∈ B.sizes v := .of_mem_thetaSpace hG.toIsAmpleType (h_mem t)
  have h_le (t : CarayolDualTorsion B) (z : torsionPoints L) : v (carayolThetaCoord h₁ θ₀ t z) ≤ v (Complex.exp (B z z / 2)) * ρ := by
    simpa [LatticeForm.sizeAt, field, thetaNorm_carayolThetaCoord h hodd hΛ hG hθ₀ t, New.thetaShift_apply, Complex.exp_neg, Valuation.pos_iff] using le_iSup_of_mem_sizes (h_size_mem t) z
  let φ := B.sizeAt v (carayolThetaCoord h₁ θ₀ s) * B.sizeAt v (carayolThetaCoord h₁ θ₀ (r • o - s)) * ((k + 1) • B).sizeAt v (carayolThetaCoord h₁ θ₀ 0 ^ (k + 1))
  have h_norm : iSup φ = ρ ^ r := by
    have h_sz_mul : B.sizeAt v (carayolThetaCoord h₁ θ₀ s) * B.sizeAt v (carayolThetaCoord h₁ θ₀ (r • o - s)) ∈ (B + B).sizes v := by
      simpa [Pi.mul_def] using mul_shift_mem_sizes (h_size_mem s) (h_size_mem (r • o - s)) 0
    rw [hG.hasMultiplicativeNorm h_sz_mul (.of_mem_thetaSpace (hG.nsmul k.succ_ne_zero) (New.thetaSpace.pow (h_mem 0) _)), hG.hasMultiplicativeNorm (h_size_mem _) (h_size_mem _)]
    change (B.thetaNorm v (carayolThetaCoord h₁ θ₀ s) * B.thetaNorm v (carayolThetaCoord h₁ θ₀ (r • o - s))) * ((k + 1) • B).thetaNorm v (carayolThetaCoord h₁ θ₀ 0 ^ (k + 1)) = ρ ^ r
    simp only [thetaNorm_pow, thetaNorm_carayolThetaCoord h hodd hΛ hG hθ₀]; change ρ * ρ * ρ ^ (k + 1) = ρ ^ r; rw [hr_eq]; ring
  have h_best : top ≤ best := by
    rw [← mul_le_mul_iff_left₀ (pow_pos hρ r)]; (conv_lhs => rw [← h_norm]); refine mul_iSup_le fun z : torsionPoints L ↦ ?_
    let κ : Type := Option (Fin 2 ⊕ Fin k); let μ : κ → CarayolDualTorsion B := fun i ↦ i.elim (r • o - s) (Sum.elim ![s, 0] 0); let oneZero : κ → R × R := Function.const κ (1, 0)
    have hp1 : ∑ i : κ, star (oneZero i).1 * (oneZero i).1 = (r : R) ∧ ∑ i : κ, star (oneZero i).1 * (oneZero i).2 = 0 := by simp [oneZero, κ, hr_eq]
    have hμ : ∑ i : κ, carayolDualTorsionSmul h (star (oneZero i).1) (μ i) = ∑ i : κ, carayolDualTorsionSmul h (star (oneZero i).1) (Function.const κ o i) := by simp [oneZero, κ, μ, carayolDualTorsionSmul_one, hr_eq]
    have h_bound : v ((Fintype.card (CarayolDualTorsion B) : ℂ) * carayolThetaProduct h₁ θ₀ oneZero (Function.const κ o) 0 0 *
        carayolThetaProduct h₁ θ₀ oneZero μ 0 z) ≤ best * top ^ (k + 2) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := by
      rw [carayol_riemann_relation h hodd hΛ hθ₀ (by omega) hL₀_div hp1 hp1 hμ rfl 0 z]; change _ ∈ v.leSubmodule _; refine Submodule.smul_mem _ (Nat.cast _) (sum_mem fun t _ ↦ ?_)
      have h_pair : v (carayolThetaNull h₁ θ₀ (s - t)) * v (carayolThetaNull h₁ θ₀ (-t)) ≤ best * top := by grw [← min_mul_max, hu t, max_le (ho (s - t)) (ho (-t))]
      calc v _ = v (carayolThetaNull h₁ θ₀ (r • o - s - t)) * (v (carayolThetaNull h₁ θ₀ (s - t)) * v (carayolThetaNull h₁ θ₀ (-t)) * v (carayolThetaNull h₁ θ₀ (-t)) ^ k) *
            v (carayolThetaCoord h₁ θ₀ (o + t) z) ^ r := by simp [carayolThetaProduct, carayolThetaNull, oneZero, κ, μ, hr_eq, carayolDualTorsionSmul_one]
        _ ≤ top * (best * top * top ^ k) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := by grw [h_pair, ho (r • o - s - t), ho (-t), h_le]
        _ = _ := by ring
    have h_φ : φ z * v (Complex.exp (B z z / 2)) ^ r = v (carayolThetaProduct h₁ θ₀ oneZero μ 0 z) := by
      simp only [φ, Pi.mul_apply, sizeAt_pow, Pi.pow_apply]; simp [LatticeForm.sizeAt, carayolThetaProduct, oneZero, κ, μ, hr_eq, New.thetaShift_apply, Complex.exp_neg, field, pow_add, mul_pow]
    have h_const : v ((Fintype.card (CarayolDualTorsion B) : ℂ) * carayolThetaProduct h₁ θ₀ oneZero (Function.const κ o) 0 0) = top ^ r := by
      have hv' : v (Fintype.card (CarayolDualTorsion B) : ℂ) = 1 := by simpa [Nat.card_eq_fintype_card] using hvT
      simp [carayolThetaProduct, carayolThetaNull, oneZero, κ, hv', hr_eq, top]
    have h_top_pos : 0 < top := (by simpa [top, Valuation.pos_iff] using h_top)
    have h_e_pos : 0 < v (Complex.exp (B z z / 2)) := (by simp [Valuation.pos_iff, Complex.exp_ne_zero])
    refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos h_top_pos (k + 2)) (pow_pos h_e_pos r))
    calc top ^ (k + 2) * v (Complex.exp (B z z / 2)) ^ r * (top * φ z) = v ((Fintype.card (CarayolDualTorsion B) : ℂ) * carayolThetaProduct h₁ θ₀ oneZero (Function.const κ o) 0 0 * carayolThetaProduct h₁ θ₀ oneZero μ 0 z) := by rw [map_mul, h_const, ← h_φ, hr_eq]; ring
      _ ≤ best * top ^ (k + 2) * (v (Complex.exp (B z z / 2)) * ρ) ^ r := h_bound
      _ = top ^ (k + 2) * v (Complex.exp (B z z / 2)) ^ r * (best * ρ ^ r) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℂ, ∀ t : CarayolDualTorsion B, carayolThetaNull h₁ θ₀ t = η * carayolThetaNull h₁ θ₀ (-t) := by
    have hθ_neg : (fun z : V ↦ θ₀ (-z)) ∈ B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier := by
      refine ⟨(New.differentiable_of_mem_thetaSpace hθ₀).comp differentiable_id.neg, fun l hl z ↦ ?_⟩
      have h_at := New.apply_add_of_mem_thetaSpace hθ₀ (neg_mem hl) (-z); rw [← neg_add] at h_at; simpa [IsHermitianAction.multiplier, canonicalMultiplier] using h_at
    have h_dim : Module.finrank ℂ (B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier) = 1 := (exists_unique_lagrangianTheta h₁ hΛ fun _ hl ↦ rescaled_map_mem_lagrangian h hΛ hl).1
    have _ : Module.Finite ℂ (B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier) := Module.finite_of_finrank_eq_succ h_dim
    have h_span : Submodule.span ℂ ({⟨θ₀, hθ₀⟩} : Set (B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [h_dim, finrank_span_singleton (by simpa [Subtype.ext_iff] using hθ₀_ne)])
    obtain ⟨η, hη_eq⟩ := Submodule.mem_span_singleton.mp (h_span ▸ Submodule.mem_top : (⟨fun z ↦ θ₀ (-z), hθ_neg⟩ : B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier) ∈ _)
    refine ⟨η, fun t ↦ ?_⟩; have h_refl : θ₀ (t.out : V) = η * θ₀ (-(t.out : V)) := by simpa using (congrFun (congrArg Subtype.val hη_eq) (-(t.out : V))).symm
    rw [carayolThetaNull, carayolThetaCoord, carayolThetaNull, carayolThetaCoord_eq_normShift h hodd hΛ hθ₀ (x := -t.out) (t := -t) (by simp)]
    simp [IsHermitianAction.normShift, normalizedShift, canonicalMultiplier, New.thetaShift_apply, h_refl, mul_left_comm]
  refine ⟨u, fun t ht t' ↦ ?_⟩; rcases ht with htu | htu | htu <;> rw [htu]
  · calc v (carayolThetaNull h₁ θ₀ t') = v η * v (carayolThetaNull h₁ θ₀ (-t')) := by rw [hη, map_mul]
      _ ≤ v η * v (carayolThetaNull h₁ θ₀ (-u)) := by grw [ho (-t'), h_best.trans inf_le_right]
      _ = v (carayolThetaNull h₁ θ₀ u) := by rw [hη u, map_mul]
  · exact (ho t').trans (h_best.trans inf_le_right)
  · exact (ho t').trans (h_best.trans inf_le_left)

/-- Under `HasGoodReduction`, the normalized reduction at `v` of the Carayol theta points
`z ↦ carayolThetaCoord h₁ θ₀ · z` has `IsCutOut` ideals in every chart `c ∈ T` with ranks
matching `B.thetaSpace` in every degree `r^j`. -/
theorem carayol_theta_isCutOut_reduction (h : New.ThetaTori.IsHermitianAction L B F β)
    [Fintype (CarayolDualTorsion B)] (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {v : Valuation ℂ NNReal} {r i : ℕ}
    (hG : New.ThetaTori.HasGoodReduction B (carayolRescaledAction h hodd).multiplier v r)
    (hvT : v (Nat.card (CarayolDualTorsion B)) = 1)
    (hL₀_div : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {θ₀ : V → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier)
    (hθ₀_ne : θ₀ ≠ 0)
    {I : Type} {pt : I → V}
    (hpt : ∀ (j : ℕ), j ≤ i → ∀ x : V, r ^ j • x ∈ B.dualLattice → ∃ a : I, pt a - x ∈ L)
    (h_nonvan : ∀ z : V, ∃ t : CarayolDualTorsion B,
      carayolThetaCoord (carayolRescaledAction h hodd) θ₀ t z ≠ 0)
    {k : Type} [Field k] {φ : v.valuationSubring →+* k} (hφ : Function.Surjective φ)
    {p : I → CarayolDualTorsion B → v.valuationSubring}
    (hp : ∀ a : I, New.ThetaTori.IsIntegralCoords
      (fun t ↦ carayolThetaCoord (carayolRescaledAction h hodd) θ₀ t (pt a)) (p a)) :
    ∃ Z : Set (CarayolDualTorsion B → k),
      ∀ c : CarayolDualTorsion B,
        New.Variety.ThetaNull.IsCutOut r i
          (fun j ↦ Module.finrank ℂ
            ((r ^ j • B).thetaSpace ((carayolRescaledAction h hodd).multiplier ^ r ^ j))) c
          (fun a t ↦ φ (p a t))
          (⨅ w ∈ {w ∈ Z | w c ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c)) := by
  let _ := hvT; let h₁ := carayolRescaledAction h hodd; have h_ne := carayolThetaCoord_ne_zero h hodd hθ₀_ne
  have h_mem (t : CarayolDualTorsion B) : carayolThetaCoord h₁ θ₀ t ∈ B.thetaSpace h₁.multiplier := (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀ hθ₀_ne).1 t
  have hq_ex (z : V) : ∃ qz : CarayolDualTorsion B → v.valuationSubring, IsIntegralCoords (fun t ↦ carayolThetaCoord h₁ θ₀ t z) qz := by
    obtain ⟨t₀, ht₀⟩ := h_nonvan z; obtain ⟨tm, htm⟩ := Finite.exists_max fun t ↦ v (carayolThetaCoord h₁ θ₀ t z); have htm_ne : carayolThetaCoord h₁ θ₀ tm z ≠ 0 := fun h0 ↦ ht₀ (by simpa [h0] using htm t₀)
    refine ⟨fun t ↦ ⟨carayolThetaCoord h₁ θ₀ t z / carayolThetaCoord h₁ θ₀ tm z, by rw [Valuation.mem_valuationSubring_iff, map_div₀]; exact div_le_one_of_le₀ (htm t) zero_le⟩,
      carayolThetaCoord h₁ θ₀ tm z, fun _ ↦ rfl, tm, by simp [htm_ne]⟩
  choose q hq_coords using hq_ex; refine ⟨Set.range (fun z : V ↦ φ ∘ q z), fun c ↦ ?_⟩
  let J : Ideal (MvPolynomial (CarayolDualTorsion B) k) := ⨅ w ∈ {w ∈ Set.range (fun z : V ↦ φ ∘ q z) | w c ≠ 0}, RingHom.ker (eval fun t ↦ w t / w c)
  have h_ball (j : ℕ) : ((aeval (carayolThetaCoord h₁ θ₀)).toLinearMap.domRestrict (homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring (r ^ j))).range =
      HasGoodReduction.normBall (r ^ j • B) (h₁.multiplier ^ r ^ j) v (carayolThetaCoord h₁ θ₀ c ^ r ^ j) := by
    rw [LinearMap.range_domRestrict, map_homogeneousSubmodule_eq_formSpan]
    have h_shift (u : V) (hu : u ∈ B.dualLattice) : B.thetaShift u (carayolThetaCoord h₁ θ₀ c) ∈ Submodule.span v.valuationSubring (Set.range (carayolThetaCoord h₁ θ₀)) := by
      have h1 : v (h₁.multiplier u) = 1 := val_eq_one_of_pow_eq_one (n := 2) (by positivity) (carayolRescaled_multiplier_sq h hodd hu)
      have h2 : v (B.riemannPhase (F (carayolRescaledBeta B β) u) (c.out : V)) = 1 := by
        obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₁ (carayolRescaledBeta B β) hu) _ (card_nsmul_mem_L c.out.2); rw [map_nsmul, nsmul_eq_mul] at hm
        refine val_eq_one_of_pow_eq_one (Nat.card_pos (α := CarayolDualTorsion B)).ne' ?_; rw [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
        exact ⟨m, by linear_combination 2 * Real.pi * Complex.I * (by exact_mod_cast hm : (Nat.card (CarayolDualTorsion B) : ℂ) * (B.riemannForm (F (carayolRescaledBeta B β) u) (c.out : V) : ℂ) = m)⟩
      rw [thetaShift_carayolThetaCoord h hodd hΛ hθ₀ ⟨u, hu⟩ c]
      exact Submodule.smul_mem _ (⟨_, (by rw [map_mul, h1, h2, mul_one] : v (h₁.multiplier u * B.riemannPhase (F (carayolRescaledBeta B β) u) (c.out : V)) = 1).le⟩ : v.valuationSubring) (Submodule.subset_span ⟨_, rfl⟩)
    have h_span : Submodule.span v.valuationSubring (Set.range (carayolThetaCoord h₁ θ₀)) = HasGoodReduction.normBall B h₁.multiplier v (carayolThetaCoord h₁ θ₀ c) :=
      Submodule.span_eq_of_le _ (by simp [hG.mem_normBall, thetaNorm_carayolThetaCoord h hodd hΛ hG hθ₀, Set.range_subset_iff, h_mem]) fun f hf ↦ hG.mem_of_mem_normBall (h_mem c) le_rfl hG.isAppellHumbert (h_mem c) hf.1 h_shift hf
    have _ := (lagrangianLattice_isFullRank_and_selfDual h hΛ).2.1; rw [formSpan, h_span]
    exact hG.normBall_pow_pow (h_mem c) ((carayol_isAppellHumbert_of_le h hodd hΛ le_rfl).mul_riemannPhase (c.out : V) B)
      (Submodule.smul_mem _ _ ((carayol_isAppellHumbert_of_le h hodd hΛ le_rfl).thetaShift_mem hθ₀ c.out)) (fun _ hu ↦ hL₀_div hu) j
  have h_small_eval (j : ℕ) {J₀ : Type} {a : J₀ → V} {p₀ : J₀ → CarayolDualTorsion B → v.valuationSubring}
      (ha : ∀ u : (r ^ j • B).dualLattice, ∃ b : J₀, a b - u ∈ L) (hp₀ : ∀ b : J₀, IsIntegralCoords (fun t ↦ carayolThetaCoord h₁ θ₀ t (a b)) (p₀ b))
      (f : homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring (r ^ j)) :
      (r ^ j • B).thetaNorm v (aeval (carayolThetaCoord h₁ θ₀) f.val) < B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ j ↔ ∀ b : J₀, (f.val.map φ).eval (φ ∘ p₀ b) = 0 := by
    have h_max (y : v.valuationSubring) : φ y = 0 ↔ v y < 1 := by simp [← v.mem_maximalIdeal_iff, ← IsLocalRing.ker_eq_maximalIdeal φ hφ]
    have h_aff (b : J₀) : IsIntegralCoords (fun g : homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring (r ^ j) ↦ aeval (carayolThetaCoord h₁ θ₀) g.val (a b)) fun g ↦ g.val.eval (p₀ b) := by
      obtain ⟨s₀, hs₀, t₀, ht₀⟩ := hp₀ b; refine ⟨s₀ ^ r ^ j, fun g ↦ ?_, ⟨_, isHomogeneous_X_pow t₀ _⟩, by simp [ht₀]⟩; simpa [eval_eq, aeval_def, eval₂_eq, hs₀, div_eq_inv_mul] using g.property.eval₂_const_mul (algebraMap ..) _ s₀⁻¹
    simpa [thetaNorm_pow, ← h_max, map_eval] using (hG.pow j).thetaNorm_lt_iff_coords (New.thetaSpace.pow (h_mem c) _) (pow_ne_zero _ (h_ne c)) (h_ball j) ha h_aff f
  have h_small_J (j : ℕ) (f : homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring (r ^ j)) :
      (r ^ j • B).thetaNorm v (aeval (carayolThetaCoord h₁ θ₀) f.val) < B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ j ↔ f.val.map φ ∈ J := by
    obtain ⟨e, he_pos, h_deg⟩ := lt_iff_exists_add.mp (Nat.pow_lt_pow_succ (n := j) hG.one_lt)
    let f' : homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring (r ^ (j + 1)) := ⟨f.val * X c ^ e, by simpa [h_deg] using f.property.mul (isHomogeneous_X_pow c e)⟩
    have h_mul : (r ^ (j + 1) • B).thetaNorm v (aeval (carayolThetaCoord h₁ θ₀) f'.val) = (r ^ j • B).thetaNorm v (aeval (carayolThetaCoord h₁ θ₀) f.val) * B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ e := by
      rw [show f'.val = f.val * X c ^ e from rfl, map_mul, map_pow, aeval_X, h_deg, add_smul, ← thetaNorm_pow, LatticeForm.thetaNorm, sizeAt_mul]
      exact hG.hasMultiplicativeNorm (.of_mem_thetaSpace (hG.pow j).toIsAmpleType (Submodule.mem_inf.mp ((h_ball j).le ⟨f, rfl⟩)).1) (.of_mem_thetaSpace (hG.nsmul he_pos.ne') (New.thetaSpace.pow (h_mem c) e))
    rw [show (r ^ j • B).thetaNorm v (aeval (carayolThetaCoord h₁ θ₀) f.val) < B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ j ↔
        (r ^ (j + 1) • B).thetaNorm v (aeval (carayolThetaCoord h₁ θ₀) f'.val) < B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ (j + 1) by
        simp_rw [h_mul, h_deg, pow_add, mul_lt_mul_iff_left₀ (pow_pos (hG.thetaNorm_pos (h_mem c) (h_ne c)) e)], h_small_eval (j + 1) (fun u ↦ ⟨(u : V), by simp⟩) hq_coords f']
    simp +contextual [J, f', he_pos.ne', or_iff_not_imp_right, f.property.eval₂_const_mul, div_eq_inv_mul]
  refine ⟨by simp +contextual, fun j ↦ ?_, fun j hj f₀ hf₀ ↦ ?_⟩
  · let red : homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring (r ^ j) →ₛₗ[φ] MvPolynomial (CarayolDualTorsion B) k ⧸ J :=
      { toFun g := Ideal.Quotient.mk J (g.val.map φ), map_add' := by simp, map_smul' c' g := by simp [Algebra.smul_def, show algebraMap k (MvPolynomial (CarayolDualTorsion B) k ⧸ J) (φ c') = Ideal.Quotient.mk J (C (φ c')) from rfl] }
    have h_surj (d : ℕ) : Function.Surjective fun g : homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring d ↦ (⟨g.val.map φ, g.property.map φ⟩ : homogeneousSubmodule (CarayolDualTorsion B) k d) := by
      rintro ⟨g, hg⟩; obtain ⟨f, hf⟩ := map_surjective φ hφ g; exact ⟨⟨homogeneousComponent d f, homogeneousComponent_mem _ _⟩, Subtype.ext (by simpa [map_homogeneousComponent, hf] using homogeneousComponent_eq_self hg)⟩
    rw [show New.Variety.ThetaNull.imageMod J (homogeneousSubmodule (CarayolDualTorsion B) k (r ^ j)) = Submodule.span k (Set.range red) by
      rw [← (New.Variety.ThetaNull.imageMod ..).span_eq, Submodule.map_coe, Set.image_eq_range, ← (h_surj (r ^ j)).range_comp]; rfl]
    exact (hG.pow j).finrank_reduction_eq (New.thetaSpace.pow (h_mem c) _) (pow_ne_zero _ (h_ne c)) (h_ball j) hφ fun g ↦ by rw [thetaNorm_pow]; exact Ideal.Quotient.eq_zero_iff_mem.trans (h_small_J j g).symm
  · obtain ⟨f_raw, hf_raw⟩ := map_surjective φ hφ f₀; let f : homogeneousSubmodule (CarayolDualTorsion B) v.valuationSubring (r ^ j) := ⟨homogeneousComponent (r ^ j) f_raw, homogeneousComponent_mem _ _⟩
    have hf_eq : f.val.map φ = f₀ := by simpa [f, map_homogeneousComponent, hf_raw] using homogeneousComponent_eq_self hf₀
    rw [← hf_eq, ← h_small_J j f, h_small_eval j (fun u ↦ hpt j hj u.1 (mem_dualLattice_nsmul.mp u.2)) hp f]; rfl

end CarayolRiemannTheorems
end Lib.HilbertGalois.Carayol
