module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolPeakCharts
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.HilbertGalois.Carayol.CarayolUniversalAbelian
import Lib.HilbertGalois.Carayol.CarayolAbelianExt
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseFamily
import Lib.HilbertGalois.Carayol.CarayolQuatActDescent
import Lib.HilbertGalois.Carayol.CarayolQuatRiemann
import Lib.HilbertGalois.Carayol.CarayolUnitAlpha
import Mathlib.RingTheory.PiTensorProduct

/-! Local `IsThetaStructure` law and construction of `CarayolThetaFamily`,
`CarayolFlatClosureDatum`, and complex torus uniformizations. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex MonoidalCategory CartesianMonoidalCategory
open scoped NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Helpers
open New.ThetaTori
variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R] {L : Submodule ℤ V} {B : LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}
private lemma carayol_card_nsmul_mem [Fintype (CarayolDualTorsion B)] {u : V} (hu : u ∈ B.dualLattice) : Nat.card (CarayolDualTorsion B) • u ∈ L := by
  have h0 : (Nat.card (CarayolDualTorsion B) • QuotientAddGroup.mk ⟨u, hu⟩ : CarayolDualTorsion B) = 0 := by rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
private lemma carayol_riemannPhase_eq_of_sub_mem {x y₁ y₂ : V} (hx : x ∈ B.dualLattice) (hy : y₁ - y₂ ∈ L) : B.riemannPhase x y₁ = B.riemannPhase x y₂ := by
  obtain ⟨m, hm⟩ := hx _ hy; have h_eq : B.riemannForm x y₁ = B.riemannForm x y₂ + m := by rw [← hm, ← map_add, add_sub_cancel]
  simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, h_eq, mul_add, Complex.exp_add, mul_comm _ (m : ℂ)]
private lemma carayol_riemannPhase_rescaledBeta [New.IsFullRankLattice L] (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)] {u v : V} (hu : u ∈ B.dualLattice) (hv : v ∈ B.dualLattice) :
    B.riemannPhase (F (carayolRescaledBeta B β) u) v = B.riemannPhase v ((Nat.card (CarayolDualTorsion B) / 2) • u) := by
  obtain ⟨m, hm⟩ := hv _ (h.map_mem β _ (carayol_card_nsmul_mem hu))
  have h_res : F (carayolRescaledBeta B β) u = F β (Nat.card (CarayolDualTorsion B) • u) - (Nat.card (CarayolDualTorsion B) / 2) • u := by simp [carayolRescaledBeta, map_nsmul]
  have h_rf : B.riemannForm (F (carayolRescaledBeta B β) u) v = -(m : ℝ) + B.riemannForm v ((Nat.card (CarayolDualTorsion B) / 2) • u) := by
    rw [h_res, map_sub, LinearMap.sub_apply, New.riemannForm_swap v ((F β) _), hm, map_nsmul, LinearMap.smul_apply, New.riemannForm_swap v u]; simp [nsmul_eq_mul]
  rw [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, h_rf, Complex.ofReal_add, mul_add, Complex.exp_add,
    show (2 : ℂ) * Real.pi * I * ((-m : ℝ) : ℂ) = (-m : ℤ) * (2 * Real.pi * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul, New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp]
private lemma carayolThetaCoord_eq_normShift' [IsDomain R] [Module.Finite ℤ R] [New.IsFullRankLattice L] (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier) {x : B.dualLattice} {t : CarayolDualTorsion B} (hx : QuotientAddGroup.mk x = t) :
    carayolThetaCoord (carayolRescaledAction h hodd) θ₀ t = (carayolRescaledAction h hodd).normShift (x : V) θ₀ := by
  let h₁ := carayolRescaledAction h hodd; have _ := h₁.isAppellHumbert; obtain ⟨l, hl⟩ := QuotientAddGroup.mk_out_eq_add (L.submoduleOf B.dualLattice).toAddSubgroup x
  have h_fixed : h₁.normShift (l.1 : V) θ₀ = θ₀ := (mem_thetaSpace_iff_normalizedShift.mp hθ₀).2 _ ((lagrangianLattice_isFullRank_and_selfDual h hΛ).1 l.2)
  obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₁ _ x.2) _ l.2
  have h_phase : B.riemannPhase (F (carayolRescaledBeta B β) x) (l.1 : V) = 1 := Complex.exp_eq_one_iff.mpr ⟨m, by rw [show B.riemannForm (F (carayolRescaledBeta B β) x) (l.1 : V) = m from hm]; push_cast; ring⟩
  rw [carayolThetaCoord, show (t.out : V) = (x : V) + (l.1 : V) by rw [← hx]; exact congrArg (fun z : B.dualLattice ↦ (z : V)) hl,
    ← one_smul ℂ (h₁.normShift ((x : V) + (l.1 : V)) θ₀), ← h_phase, ← h₁.isAppellHumbert.normalizedShift_normalizedShift h₁.riemannForm_apply_beta_eq_sub, h_fixed]
private lemma carayolThetaCoord_add_pt [IsDomain R] [Module.Finite ℤ R] [New.IsFullRankLattice L] (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier) {H : Type} [AddCommGroup H] (eT : CarayolDualTorsion B ≃+ H) {pt_s : V} {s : H}
    (hpt : pt_s - ((eT.symm s).out : V) ∈ L) (k : H) (u : V) :
    carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (eT.symm k) (u + pt_s) = (Complex.exp (B pt_s u + B pt_s pt_s / 2) * (carayolRescaledAction h hodd).multiplier pt_s) *
      B.riemannPhase (F (carayolRescaledBeta B β) ((eT.symm s).out : V)) ((eT.symm k).out : V) * carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (eT.symm (s + k)) u := by
  let h₁ := carayolRescaledAction h hodd; have _ := h₁.isAppellHumbert
  have hpt_dual : pt_s ∈ B.dualLattice := by rw [← sub_add_cancel pt_s ((eT.symm s).out : V)]; exact B.dualLattice.add_mem (h₁.isAppellHumbert.le_dualLattice hpt) (eT.symm s).out.2
  have hmk : QuotientAddGroup.mk ⟨pt_s, hpt_dual⟩ = eT.symm s := by rw [← QuotientAddGroup.out_eq' (eT.symm s), eq_comm, QuotientAddGroup.eq_iff_sub_mem]; exact show ((eT.symm s).out : V) - pt_s ∈ L from by simpa [neg_sub] using L.neg_mem hpt
  have h_ts : B.thetaShift pt_s (carayolThetaCoord h₁ θ₀ (eT.symm k)) = (h₁.multiplier pt_s * B.riemannPhase (F (carayolRescaledBeta B β) pt_s) ((eT.symm k).out : V)) • carayolThetaCoord h₁ θ₀ (eT.symm (s + k)) := by
    rw [show B.thetaShift pt_s (carayolThetaCoord h₁ θ₀ (eT.symm k)) = h₁.multiplier pt_s • h₁.normShift pt_s (carayolThetaCoord h₁ θ₀ (eT.symm k)) by simp [normalizedShift, canonicalMultiplier, smul_smul],
      carayolThetaCoord, h₁.isAppellHumbert.normalizedShift_normalizedShift h₁.riemannForm_apply_beta_eq_sub, ← Submodule.coe_add ⟨pt_s, hpt_dual⟩ (eT.symm k).out,
      ← carayolThetaCoord_eq_normShift' h hodd hΛ hθ₀ (by rw [QuotientAddGroup.mk_add, hmk, QuotientAddGroup.out_eq', ← map_add]), smul_smul]
  obtain ⟨m, hm⟩ := (eT.symm k).out.2 _ (h₁.map_mem (carayolRescaledBeta B β) _ hpt)
  rw [New.riemannForm_swap ((F (carayolRescaledBeta B β)) (pt_s - ((eT.symm s).out : V)))] at hm
  have h_rf : B.riemannForm (F (carayolRescaledBeta B β) pt_s) ((eT.symm k).out : V) = B.riemannForm (F (carayolRescaledBeta B β) ((eT.symm s).out : V)) ((eT.symm k).out : V) - m := by
    rw [show F (carayolRescaledBeta B β) pt_s = F (carayolRescaledBeta B β) ((eT.symm s).out : V) + F (carayolRescaledBeta B β) (pt_s - ((eT.symm s).out : V)) by rw [← map_add, add_sub_cancel], map_add, LinearMap.add_apply]; linarith [hm]
  have h_phase : B.riemannPhase (F (carayolRescaledBeta B β) pt_s) ((eT.symm k).out : V) = B.riemannPhase (F (carayolRescaledBeta B β) ((eT.symm s).out : V)) ((eT.symm k).out : V) := by
    rw [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, h_rf, sub_eq_add_neg, Complex.ofReal_add, mul_add, Complex.exp_add,
      show (2 : ℂ) * Real.pi * I * ((-m : ℝ) : ℂ) = (-m : ℤ) * (2 * Real.pi * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one, New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp]
  have h_eval := congrFun h_ts u; rw [New.thetaShift_apply, Pi.smul_apply, smul_eq_mul, h_phase] at h_eval
  calc carayolThetaCoord h₁ θ₀ (eT.symm k) (u + pt_s) = Complex.exp (B pt_s u + B pt_s pt_s / 2) * (Complex.exp (-(B pt_s pt_s / 2) + -B pt_s u) * carayolThetaCoord h₁ θ₀ (eT.symm k) (u + pt_s)) := by
        rw [← mul_assoc, ← Complex.exp_add, show (B pt_s u + B pt_s pt_s / 2) + (-(B pt_s pt_s / 2) + -B pt_s u) = 0 by ring, Complex.exp_zero, one_mul]
    _ = _ := by rw [h_eval]; ring
private lemma carayol_exists_thetaCoord_sign_smul [IsDomain R] [Module.Finite ℤ R] [New.IsFullRankLattice L] (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)]
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)} (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : V → ℂ} (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction h hodd).multiplier) {H : Type} [AddCommGroup H] (eT : CarayolDualTorsion B ≃+ H) (ε : ℤˣ) :
    ∃ ρ : ℂ, ∀ (u : V) (t : H), carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (eT.symm t) ((ε : ℤ) • u) = ρ * carayolThetaCoord (carayolRescaledAction h hodd) θ₀ (eT.symm ((ε : ℤ) • t)) u := by
  let h₁ := carayolRescaledAction h hodd; rcases Int.units_eq_one_or ε with rfl | rfl; · exact ⟨1, by simp⟩
  by_cases h0 : θ₀ = 0; · exact ⟨1, fun u t ↦ by simp [carayolThetaCoord, h0, normalizedShift]⟩
  have h_neg_mem : (fun z : V ↦ θ₀ (-z)) ∈ B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier :=
    ⟨(New.differentiable_of_mem_thetaSpace hθ₀).comp differentiable_fun_id.neg, fun l hl z ↦ by simpa [add_comm (-z), neg_add, canonicalMultiplier] using New.apply_add_of_mem_thetaSpace hθ₀ (Submodule.neg_mem _ hl) (-z)⟩
  have h_stab : ∀ l ∈ lagrangianLattice B Λ, F (carayolRescaledBeta B β) l ∈ lagrangianLattice B Λ := fun l hl ↦ by
    obtain ⟨h_le, -, h_self⟩ := lagrangianLattice_isFullRank_and_selfDual h hΛ
    rw [show F (carayolRescaledBeta B β) l = F β (Nat.card (CarayolDualTorsion B) • l) - (Nat.card (CarayolDualTorsion B) / 2) • l by simp [carayolRescaledBeta, map_nsmul]]
    exact Submodule.sub_mem _ (h_le (h.map_mem β _ (carayol_card_nsmul_mem fun m hm ↦ (h_self.ge hl) m (h_le hm)))) (nsmul_mem hl _)
  have h_dim := (exists_unique_lagrangianTheta h₁ hΛ h_stab).1
  have : FiniteDimensional ℂ (B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier) := Module.finite_of_finrank_pos (h_dim ▸ Nat.zero_lt_one)
  have h_span : Submodule.span ℂ ({(⟨θ₀, hθ₀⟩ : B.thetaSpace (L := lagrangianLattice B Λ) h₁.multiplier)} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (fun he ↦ h0 (congrArg Subtype.val he)), h_dim])
  obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.mp (h_span ▸ Submodule.mem_top : ⟨fun z ↦ θ₀ (-z), h_neg_mem⟩ ∈ Submodule.span ℂ _)
  have hρ_apply : ∀ z : V, θ₀ (-z) = ρ * θ₀ z := fun z ↦ congrFun (congrArg Subtype.val hρ.symm) z
  refine ⟨ρ, fun u t ↦ ?_⟩; simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
  rw [carayolThetaCoord_eq_normShift' h hodd hΛ hθ₀ (t := eT.symm (-t)) (x := -(eT.symm t).out) (by rw [QuotientAddGroup.mk_neg, QuotientAddGroup.out_eq', map_neg])]
  simp only [carayolThetaCoord, IsHermitianAction.normShift, normalizedShift, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_neg, canonicalMultiplier, New.thetaShift_apply]
  rw [show -u + (eT.symm t).out.1 = -(u + -(eT.symm t).out.1) by abel, hρ_apply]; simp [map_neg]; ring
private lemma carayol_bicharacter_neg_eq_swap [New.IsFullRankLattice L] (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)] {H : Type} [AddCommGroup H] (eT : CarayolDualTorsion B ≃+ H) (s m : H) :
    B.riemannPhase (F (carayolRescaledBeta B β) ((eT.symm s).out : V)) ((eT.symm (-m)).out : V) = B.riemannPhase (F (carayolRescaledBeta B β) ((eT.symm m).out : V)) ((eT.symm s).out : V) := by
  have hsub : ((eT.symm (-m)).out : V) - -((eT.symm m).out : V) ∈ L := by
    have hq : ((eT.symm (-m)).out + (eT.symm m).out : B.dualLattice) ∈ (L.submoduleOf B.dualLattice).toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', map_neg, neg_add_cancel])
    change ((eT.symm (-m)).out : V) + ((eT.symm m).out : V) ∈ L at hq; rwa [sub_neg_eq_add]
  rw [carayol_riemannPhase_eq_of_sub_mem (carayol_map_mem_dualLattice h _ (eT.symm s).out.2) hsub,
    carayol_riemannPhase_rescaledBeta h (eT.symm s).out.2 (B.dualLattice.neg_mem (eT.symm m).out.2), carayol_riemannPhase_rescaledBeta h (eT.symm m).out.2 (eT.symm s).out.2]
  simp [New.RealComplexForm.riemannPhase, New.riemannForm_swap ((eT.symm m).out : V)]
private lemma carayol_sum_bicharacter_sq_eq_zero [New.IsFullRankLattice L] (h : IsHermitianAction L B F β) [Fintype (CarayolDualTorsion B)] (hodd : Odd (Nat.card (CarayolDualTorsion B))) {H : Type} [AddCommGroup H]
    (eT : CarayolDualTorsion B ≃+ H) {Lg : AddSubgroup H} [Fintype Lg] (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Lg.comap eT.toAddMonoidHom ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Lg.comap eT.toAddMonoidHom → B.riemannPhase x y = 1)
    {s : H} (hs : s ∉ Lg) : ∑ l : Lg, (B.riemannPhase (F (carayolRescaledBeta B β) ((eT.symm s).out : V)) ((eT.symm l.1).out : V)) ^ 2 = 0 := by
  let b_s : AddChar H ℂ :=
    { toFun := fun m ↦ B.riemannPhase (F (carayolRescaledBeta B β) ((eT.symm s).out : V)) ((eT.symm m).out : V)
      map_zero_eq_one' := by
        have hq : (eT.symm 0).out ∈ (L.submoduleOf B.dualLattice).toAddSubgroup := (QuotientAddGroup.eq_zero_iff _).mp (by rw [QuotientAddGroup.out_eq', map_zero])
        change ((eT.symm 0).out : V) ∈ L at hq
        exact (carayol_riemannPhase_eq_of_sub_mem (carayol_map_mem_dualLattice h _ (eT.symm s).out.2) (by rw [sub_zero]; exact hq)).trans (by simp [New.RealComplexForm.riemannPhase])
      map_add_eq_mul' := fun m₁ m₂ ↦ by
        have hsub : ((eT.symm (m₁ + m₂)).out : V) - (((eT.symm m₁).out : V) + ((eT.symm m₂).out : V)) ∈ L :=
          (QuotientAddGroup.eq_zero_iff _).mp (show QuotientAddGroup.mk ((eT.symm (m₁ + m₂)).out - ((eT.symm m₁).out + (eT.symm m₂).out)) =
            (0 : CarayolDualTorsion B) by rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', map_add, sub_self])
        rw [carayol_riemannPhase_eq_of_sub_mem (carayol_map_mem_dualLattice h _ (eT.symm s).out.2) hsub]; simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, mul_add, Complex.exp_add] }
  let ψ : AddChar Lg ℂ := (b_s ^ 2).compAddMonoidHom Lg.subtype; refine ψ.sum_eq_zero_iff_ne_zero.mpr fun h0 ↦ hs ?_
  have h_mem : QuotientAddGroup.mk (eT.symm s).out ∈ Lg.comap eT.toAddMonoidHom := by
    rw [hΛ]; intro y hy; let l : H := eT (QuotientAddGroup.mk y)
    have hsub : ((eT.symm l).out : V) - (y : V) ∈ L := (QuotientAddGroup.eq_zero_iff _).mp
      (show QuotientAddGroup.mk ((eT.symm l).out - y) = (0 : CarayolDualTorsion B) by rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', AddEquiv.symm_apply_apply, sub_self])
    have hb_sq : b_s l ^ 2 = B.riemannPhase ((eT.symm s).out : V) (y : V) := by
      change B.riemannPhase (F (carayolRescaledBeta B β) ((eT.symm s).out : V)) ((eT.symm l).out : V) ^ 2 = B.riemannPhase ((eT.symm s).out : V) (y : V)
      rw [carayol_riemannPhase_eq_of_sub_mem (carayol_map_mem_dualLattice h _ (eT.symm s).out.2) hsub, carayol_riemannPhase_rescaledBeta h (eT.symm s).out.2 y.2]
      obtain ⟨k, hk⟩ := hodd; have hdiv : Nat.card (CarayolDualTorsion B) / 2 = k := by omega
      obtain ⟨m, hm⟩ := y.2 _ (carayol_card_nsmul_mem (eT.symm s).out.2)
      let a : ℝ := B.riemannForm (y : V) (k • ((eT.symm s).out : V)); let c : ℝ := B.riemannForm ((eT.symm s).out : V) (y : V)
      have h_rf : (2 : ℝ) * a = m + c := by
        have hk' : ((Nat.card (CarayolDualTorsion B) : ℕ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
        rw [map_nsmul, nsmul_eq_mul, New.riemannForm_swap ((eT.symm s).out : V), hk', add_mul, one_mul] at hm
        dsimp only [a, c]; rw [map_nsmul, nsmul_eq_mul, New.riemannForm_swap ((eT.symm s).out : V)]; linarith
      have h_exp : ((2 : ℕ) : ℂ) * (2 * Real.pi * I * (a : ℂ)) = (m : ℤ) * (2 * Real.pi * I) + 2 * Real.pi * I * (c : ℂ) := by
        have h_rfC : (2 : ℂ) * (a : ℂ) = (m : ℂ) + (c : ℂ) := by exact_mod_cast h_rf
        push_cast; linear_combination (2 * Real.pi * I) * h_rfC
      rw [hdiv, New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp]
      calc Complex.exp (2 * Real.pi * I * (a : ℂ)) ^ 2 = Complex.exp (((2 : ℕ) : ℂ) * (2 * Real.pi * I * (a : ℂ))) := (Complex.exp_natCast_mul 2 _).symm
        _ = Complex.exp ((m : ℤ) * (2 * Real.pi * I) + 2 * Real.pi * I * (c : ℂ)) := congrArg Complex.exp h_exp
        _ = Complex.exp (2 * Real.pi * I * (c : ℂ)) := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have h1 : b_s l ^ 2 = 1 := by simpa [ψ] using DFunLike.congr_fun h0 ⟨l, by simpa [l] using hy⟩
    rw [← hb_sq]; exact h1
  simpa using h_mem
private lemma carayol_law_alg {a b c d x y z : ℂ} (h : z * d * (y * x) ≠ 0) : a * (c * b⁻¹) = d * (x * b⁻¹) * (z * a * (y * c) * (z * d * (y * x))⁻¹) := by
  have h1 := mul_ne_zero_iff.mp h; have h2 := mul_ne_zero_iff.mp h1.1; have h3 := mul_ne_zero_iff.mp h1.2; field_simp [h2.1, h2.2, h3.1, h3.2]
end Helpers

theorem carayol_exists_isThetaStructure {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H Lev κ : Type} [AddCommGroup H] [Fintype H] [AddCommGroup Lev]
    [Module (𝓞 (cmCompositum F d)) Lev] (Lg : AddSubgroup H) (incl : H →+ Lev)
    {M : Scheme} [AlgebraicGeometry.IsReduced M]
    {P : Lev → New.LineBundle M H} (hP : ∀ a, (P a).IsLinearSystem)
    {η : κ → (Spec (CommRingCat.of ℂ) ⟶ M)} (hη_sep : New.IsSeparatingFamily η)
    {A : Over M} [New.IsAbelianScheme A] [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {N : New.LineBundle A.left H} (hN : N.IsProjEmbedding A.hom)
    (e : ∀ n : κ, carayolTangentSpace F →+ (Over.mk (η n) ⟶ A))
    (he_sep : New.IsSeparatingFamily fun s : κ × carayolTangentSpace F ↦ (e s.1 s.2).left)
    {σ : Lev →ₗ[𝓞 (cmCompositum F d)] (𝟙_ (Over M) ⟶ A)}
    {L : κ → Submodule ℤ (carayolTangentSpace F)} [∀ i, New.IsFullRankLattice (L i)]
    {B_f : ∀ i, New.ThetaTori.LatticeForm (L i)}
    {Fcm : κ → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : ∀ i, New.ThetaTori.IsHermitianAction (L i) (B_f i) (Fcm i) (carayolHalfInt F d))
    (hodd : ∀ i, Odd (Nat.card (CarayolDualTorsion (B_f i))))
    (eT : ∀ i, CarayolDualTorsion (B_f i) ≃+ H)
    (hΛ : ∀ i (x : (B_f i).dualLattice), QuotientAddGroup.mk x ∈ Lg.comap (eT i).toAddMonoidHom ↔
      ∀ y : (B_f i).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT i).toAddMonoidHom → (B_f i).riemannPhase x y = 1)
    {θ₀ : κ → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ i, θ₀ i ∈ (B_f i).thetaSpace (L := lagrangianLattice (B_f i) (Lg.comap (eT i).toAddMonoidHom))
      (carayolRescaledAction (hact i) (hodd i)).multiplier)
    {pt : κ → Lev → carayolTangentSpace F}
    (hpt_incl : ∀ i (t : H), pt i (incl t) - ((eT i).symm t).out.val ∈ L i)
    (hpt_zero : ∀ i, pt i (incl 0) ∈ L i)
    (hσ : ∀ (l : Lev) (i : κ), toUnit (Over.mk (η i)) ≫ σ l = e i (pt i l))
    (he_coords : ∀ i u, N.IsHomogeneousCoords (e i u).left fun t : H ↦
      carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i) ((eT i).symm t) u)
    (hP_coords : ∀ i a, (P a).IsHomogeneousCoords (η i) fun t : H ↦
      carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i) ((eT i).symm t) (pt i a))
    (h_index : ∀ (s : M) (a : H), ∃ o : H,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    {B : Type} [CommRing B] [IsLocalRing B] (hT : IsUnit (Nat.card H : B))
    (t : Spec (CommRingCat.of B) ⟶ M)
    {T : Over (Spec (CommRingCat.of B))} [New.AddObj T] [New.ModuleObj (𝓞 (cmCompositum F d)) T]
    {q : (Over.map t).obj T ⟶ A} (hq : New.IsGroupBaseChange t (B := T) q) :
    ∃ c : H → AddChar H B,
      New.Variety.IsThetaStructure Lg
        ((hq.pullSection ∘ₗ σ).toAddMonoidHom.comp incl)
        (hN.isLinearSystem.pull q.left) c := by
  have _ := ‹NumberField.IsTotallyReal F›
  let _ (i : κ) : Fintype (CarayolDualTorsion (B_f i)) := Fintype.ofEquiv H (eT i).symm.toEquiv
  obtain ⟨W, r, hW, hr, hr_val⟩ := exists_carayol_isRegularOn_bicharacter incl hP hact hodd eT hΛ hθ₀ hpt_incl hpt_zero hP_coords h_index t
  have h_ext {r₁ r₂ : New.PointFn M} (h₁ : r₁.IsRegularOn W) (h₂ : r₂.IsRegularOn W) (h : ∀ i, New.LandsIn (η i) W → r₁ (.of ℂ) (η i) = r₂ (.of ℂ) (η i)) : r₁ (.of B) t = r₂ (.of B) t :=
    hη_sep.pointFn_ext h₁ h₂ h _ t hW
  have hC_zero (s : H) : r s 0 (.of B) t = (1 : New.PointFn M) (.of B) t := h_ext (hr s 0) (by simp [New.PointFn.IsRegularOn]) fun i hi ↦ by
    change r s 0 (.of ℂ) (η i) = 1; rw [hr_val i s 0 hi]
    have hq : ((eT i).symm 0).out ∈ ((L i).submoduleOf (B_f i).dualLattice).toAddSubgroup :=
      (QuotientAddGroup.eq_zero_iff (N := ((L i).submoduleOf (B_f i).dualLattice).toAddSubgroup) _).mp (by rw [QuotientAddGroup.out_eq', map_zero])
    change ((eT i).symm 0).out.1 ∈ L i at hq
    exact (carayol_riemannPhase_eq_of_sub_mem (carayol_map_mem_dualLattice (hact i) _ ((eT i).symm s).out.2) (by rw [sub_zero]; exact hq)).trans (by simp [New.RealComplexForm.riemannPhase])
  have hC_add (s m m' : H) : r s (m + m') (.of B) t = (r s m * r s m') (.of B) t := h_ext (hr s (m + m')) (by simp +contextual [New.PointFn.IsRegularOn, hr _ _ _]) fun i hi ↦ by
    change r s (m + m') (.of ℂ) (η i) = r s m (.of ℂ) (η i) * r s m' (.of ℂ) (η i); rw [hr_val i s _ hi, hr_val i s m hi, hr_val i s m' hi]
    have hsub : ((eT i).symm (m + m')).out.1 - (((eT i).symm m).out.1 + ((eT i).symm m').out.1) ∈ L i :=
      (QuotientAddGroup.eq_zero_iff (N := ((L i).submoduleOf (B_f i).dualLattice).toAddSubgroup)
        (((eT i).symm (m + m')).out - (((eT i).symm m).out + ((eT i).symm m').out))).mp
        (by rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', map_add, sub_self])
    rw [carayol_riemannPhase_eq_of_sub_mem (carayol_map_mem_dualLattice (hact i) _ ((eT i).symm s).out.2) hsub]
    simp [New.RealComplexForm.riemannPhase, New.coe_fourierChar_eq_exp, mul_add, Complex.exp_add]
  let C (s : H) : AddChar H B := .mk (fun m ↦ r s m (.of B) t) (hC_zero s) (hC_add s)
  refine ⟨C, fun s m ↦ h_ext (hr s (-m)) (hr m s) fun i hi ↦ by simpa [hr_val i _ _ hi] using carayol_bicharacter_neg_eq_swap (hact i) (eT i) s m, fun ε s ↦ ?_, fun s hs ↦ ?_, hT, fun s hs ↦ ?_⟩
  · refine New.Variety.exists_isSectionLift_coordSection _ _ fun l m _ y hl hm ↦ ⟨⟨(ε : ℤ) • l - s, ?_⟩, fun k ↦ ?_⟩
    · simp only [↓New.Variety.H0_smul, Over.map_obj_left, New.Variety.coordSection, add_sub_cancel, smul_smul, Int.units_coe_mul_self,
        one_smul, New.LineBundle.pull_transition, New.PointFn.pull, New.landsIn_preimage.1 hl, N.transition_self, mul_one, AddChar.val_isUnit, IsUnit.map]
    · let tr : A ⟶ A := New.translation (σ (incl s))
      have h_comm : ((ε : ℤ) • 𝟙 T).left ≫ (New.translation (hq.pullSection (σ (incl s)))).left ≫ q.left = q.left ≫ ((ε : ℤ) • 𝟙 A).left ≫ tr.left := by
        simpa [tr, ← hq.translation_comp, Int.cast_smul_eq_zsmul] using hq.smul_id_comp (ε : ℤ) =≫ tr.left
      have h_reg (m : H) : (New.PointFn.pull A.hom (r s m) * N.transition l ((ε : ℤ) • (s + m))).IsRegularOn (A.hom ⁻¹ᵁ W ⊓ N.opens l) :=
        ((hr s m).pull A.hom).mul (hN.isLinearSystem.isRegularOn_transition l _)
      choose ρ h_neg using fun i ↦ carayol_exists_thetaCoord_sign_smul (hact i) (hodd i) (hΛ i) (hθ₀ i) (eT i) ε
      have h_law : (New.PointFn.pull A.hom (r s k) * N.transition l ((ε : ℤ) • (s + k))) _ (y ≫ q.left) =
          (New.PointFn.pull A.hom (r s m) * N.transition l ((ε : ℤ) • (s + m)) * New.PointFn.pull (((ε : ℤ) • 𝟙 A) ≫ tr).left (N.transition m k)) _ (y ≫ q.left) := by
        refine he_sep.pointFn_ext ((h_reg k).mono inf_le_left) ((h_reg m).mul ((hN.isLinearSystem.isRegularOn_transition m k).pull (((ε : ℤ) • 𝟙 A) ≫ tr).left)) ?_ _ _ ?_
        · rintro ⟨i, u⟩ hi
          have h_tr_pt : (e i u).left ≫ (((ε : ℤ) • 𝟙 A) ≫ tr).left = (e i ((ε : ℤ) • u + pt i (incl s))).left :=
            congrArg CommaMorphism.left (show e i u ≫ (((ε : ℤ) • 𝟙 A) ≫ tr) = e i ((ε : ℤ) • u + pt i (incl s)) by rw [← Category.assoc, AddGrpObj.comp_zsmul, Category.comp_id, New.comp_translation, hσ, map_add, map_zsmul])
          have hi1 := New.landsIn_inf.mp hi; have hi2 := New.landsIn_inf.mp hi1.1
          have hiW : New.LandsIn (η i) W := by simpa [New.LandsIn.comp, (e i u).w] using hi2.1
          have hiM : New.LandsIn (e i ((ε : ℤ) • u + pt i (incl s))).left (N.opens m) := by simpa [New.LandsIn.comp, ← Over.comp_left, h_tr_pt] using hi1.2
          have h_add_pt (k' : H) := carayolThetaCoord_add_pt (hact i) (hodd i) (hΛ i) (hθ₀ i) (eT i) (hpt_incl i s) k' ((ε : ℤ) • u)
          have hl_u := (he_coords i u).landsIn_iff_isUnit l |>.mp hi2.2; have hm_u := (he_coords i _).landsIn_iff_isUnit m |>.mp hiM
          have hm_prod_ne := hm_u.ne_zero; rw [h_add_pt m, h_neg] at hm_prod_ne
          change r s k (.of ℂ) ((e i u).left ≫ A.hom) * N.transition l ((ε : ℤ) • (s + k)) (.of ℂ) (e i u).left =
            r s m (.of ℂ) ((e i u).left ≫ A.hom) * N.transition l ((ε : ℤ) • (s + m)) (.of ℂ) (e i u).left * N.transition m k (.of ℂ) ((e i u).left ≫ (((ε : ℤ) • 𝟙 A) ≫ tr).left)
          rw [(e i u).w]; dsimp only [Over.mk_hom]
          rw [hr_val i _ _ hiW, hr_val i _ _ hiW, h_tr_pt, (he_coords i u).transition_eq_mul_inverse hl_u, (he_coords i u).transition_eq_mul_inverse hl_u,
            (he_coords i _).transition_eq_mul_inverse hm_u, h_add_pt k, h_add_pt m, h_neg, h_neg]
          simp only [Ring.inverse_eq_inv']; dsimp only [AddSubgroup.coe_subtype] at hm_prod_ne ⊢; exact carayol_law_alg hm_prod_ne
        · simpa [tr, ← h_comm, New.LandsIn.comp, hW] using! ⟨hl, hm⟩
      simpa [↓New.Variety.H0_smul, ← hr _ _ _ _ hW, C, tr, ← h_comm] using! h_law
  · refine New.Variety.H0_ext fun _ _ B' u hu ↦ he_sep.pointFn_ext (hN.isLinearSystem.isRegularOn_transition _ _) (hN.isLinearSystem.isRegularOn_transition _ _) ?_ B' _ hu
    rintro ⟨i, z⟩ hz
    have h_mem_lag : ((eT i).symm s).out.1 ∈ lagrangianLattice (B_f i) (Lg.comap (eT i).toAddMonoidHom) :=
      Submodule.mem_map.mpr ⟨((eT i).symm s).out, show QuotientAddGroup.mk ((eT i).symm s).out ∈ Lg.comap (eT i).toAddMonoidHom by rw [QuotientAddGroup.out_eq']; simpa using hs, rfl⟩
    have h_mem_0 : ((eT i).symm 0).out.1 ∈ lagrangianLattice (B_f i) (Lg.comap (eT i).toAddMonoidHom) :=
      Submodule.mem_map.mpr ⟨((eT i).symm 0).out, show QuotientAddGroup.mk ((eT i).symm 0).out ∈ Lg.comap (eT i).toAddMonoidHom by rw [QuotientAddGroup.out_eq', map_zero]; exact AddSubgroup.zero_mem _, rfl⟩
    have h_eq_lag : carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i) ((eT i).symm s) = carayolThetaCoord (carayolRescaledAction (hact i) (hodd i)) (θ₀ i) ((eT i).symm 0) := by
      simp only [carayolThetaCoord, New.ThetaTori.IsHermitianAction.normShift]
      rw [(New.ThetaTori.mem_thetaSpace_iff_normalizedShift.mp (hθ₀ i)).2 _ h_mem_lag, (New.ThetaTori.mem_thetaSpace_iff_normalizedShift.mp (hθ₀ i)).2 _ h_mem_0]
    change N.transition _ s (.of ℂ) (e i z).left = N.transition _ 0 (.of ℂ) (e i z).left; have ha_u := (he_coords i z).landsIn_iff_isUnit _ |>.mp hz
    rw [(he_coords i z).transition_eq_mul_inverse ha_u, (he_coords i z).transition_eq_mul_inverse ha_u, h_eq_lag]
  · simpa using! h_ext (r₁ := ∑ l : Lg, r s l.1 ^ 2) (r₂ := 0) (by simp +contextual [New.PointFn.IsRegularOn, hr _ _ _]) (by simp [New.PointFn.IsRegularOn])
      fun i hi ↦ by simpa [hr_val i _ _ hi] using! carayol_sum_bicharacter_sq_eq_zero (hact i) (hodd i) (eT i) (hΛ i) hs

theorem exists_carayol_concrete_thetaFamily {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (Q : Finset ℕ) (h2Q : 2 ∈ Q) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1)
    (S_bad : Finset (New.FinPlace F))
    (hw_ex : ∀ r N_T : ℕ, 3 ≤ r → Odd r → (∀ q ∈ Q, ¬ q ∣ r) → (∀ q ∈ Q, ¬ q ∣ N_T) →
      ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    ∃ (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (b : ℕ → ℤ) (N₀ r i_cut : ℕ)
      (hw : ∃ w, CarayolGoodPlace D d S_bad r
        (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w),
      let J := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
      let I := carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
      let R := carayolGoodLocRing D d S_bad r (Nat.card J) hw
      let fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀ :=
        fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
      let LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F) :=
        fun p ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2
      ∃ (FC : CarayolFlatClosureDatum F (cmCompositum F d) R)
        (hκ : FC.PtIdx = (carayolSimilAdelic D d × UpperHalfPlane))
        (hfin : Finite J) (Lg : AddSubgroup J) (hMod : Module (𝓞 (cmCompositum F d)) I),
        letI := hfin; letI := hMod
        ∃ (X : CarayolThetaFamily (F := F) 𝒪 d J Lg I
            (carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
            FC.base.left (FC.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) R)))
          (ι : Type) (_ : Finite ι) (j : ι → carayolSimilAdelic D d × UpperHalfPlane)
          (I_M : Type) (_ : Fintype I_M) (P_M : New.LineBundle FC.base.left I_M)
          (e : ∀ n : FC.PtIdx, carayolTangentSpace F →+ (Over.mk (FC.complexPts n) ⟶ X.total))
          (B_f : ∀ n : FC.PtIdx, New.ThetaTori.LatticeForm (LOf (hκ.mp n)))
          (Fcm : FC.PtIdx → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
          (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf (hκ.mp n)) (B_f n) (Fcm n) (carayolHalfInt F d))
          (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B_f n))))
          (eT : ∀ n, CarayolDualTorsion (B_f n) ≃+ J) (θ₀ : FC.PtIdx → carayolTangentSpace F → ℂ),
          3 ≤ r ∧ Odd r ∧ (∀ q ∈ Q, ¬ q ∣ r) ∧ (∀ q ∈ Q, ¬ q ∣ Nat.card J) ∧
          X.total = FC.univAb ∧ P_M.IsProjEmbedding FC.base.hom ∧
          (∀ n, FC.complexPts n ≫ FC.base.hom = Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R.val))) ∧
          New.IsDenseFamily (fun i : ι ↦ FC.complexPts (hκ.symm.mp (j i))) ∧
          (∀ (i : ι) (z' : UpperHalfPlane),
            FC.complexPts (hκ.symm.mp (j i)) (IsLocalRing.closedPoint ℂ) ⤳
              FC.complexPts (hκ.symm.mp ((j i).1, z')) (IsLocalRing.closedPoint ℂ)) ∧
          (∀ n u, e n u = 0 ↔ u ∈ LOf (hκ.mp n)) ∧
          (∀ n, New.IsSeparatingFamily fun u : carayolTangentSpace F ↦ (lift (e n u) (𝟙 (Over.mk (FC.complexPts n)))).left) ∧
          (∀ n c u, c • e n u = e n (carayolCMActionFun τ₀ (fun _ ↦ -1) d (hκ.mp n).2 c u)) ∧
          (∀ n q u, e n u ≫ X.quatAct q = e n (carayolQuatActionFun d e₀ (hκ.mp n).2 (quatMap (algebraMap F (cmCompositum F d)) q.val) u)) ∧
          (∀ n (x : (B_f n).dualLattice), QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔
            ∀ y : (B_f n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom → (B_f n).riemannPhase x y = 1) ∧
          (∀ n, θ₀ n ∈ (B_f n).thetaSpace (L := lagrangianLattice (B_f n) (Lg.comap (eT n).toAddMonoidHom))
            (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0) ∧
          (∀ n u, X.lineBundle.IsHomogeneousCoords (e n u).left fun t : J ↦
            carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u) ∧
          (∀ (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane),
            New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then FC.complexPts (hκ.symm.mp (g, ⟨w, hw⟩))
              else FC.complexPts (hκ.symm.mp (g, z₀))) (z₀ : ℂ) ∧
            ∃ c : ℂ × carayolTangentSpace F → ℂ,
              (∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∀ u : carayolTangentSpace F, IsUnit (c (w, u))) ∧
              ∀ (u₀ : carayolTangentSpace F) (t : J), AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦
                if hw : 0 < p.1.im then c p * carayolThetaCoord (carayolRescaledAction
                  (hact (hκ.symm.mp (g, ⟨p.1, hw⟩))) (hodd (hκ.symm.mp (g, ⟨p.1, hw⟩))))
                  (θ₀ (hκ.symm.mp (g, ⟨p.1, hw⟩))) ((eT (hκ.symm.mp (g, ⟨p.1, hw⟩))).symm t) p.2 else 0) ((z₀ : ℂ), u₀)) := by
  classical
  obtain ⟨e₀⟩ := hindef.1; obtain ⟨P_pel, _, hP_0, hP_ram, hP_unit⟩ := exists_carayolPELDatum_unit_at_primes hindef 𝒪 d e₀ Q hQ
  obtain ⟨r, m_D, hr3, hr_odd, hQ_r, hm_pos, h_pad_one, h_pad_beta, h_pad_D⟩ := exists_carayol_padding_rank_and_tuples hindef 𝒪 d P_pel Q (fun q hq ↦ (hQ q hq).1)
  have hb_ex : ∀ q, ∃ bz : ℤ, q ∈ Q → ((q : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (bz : 𝓞 _)) *
        (star (carayolHalfInt F d) - (bz : 𝓞 _))) ∧ IsCoprime (carayolHalfInt F d - (bz : 𝓞 _)) (star (carayolHalfInt F d) - (bz : 𝓞 _)) :=
    fun q ↦ if hq : q ∈ Q then (exists_carayol_split_root_at_prime (F := F) (hQ q hq).1 (hQ q hq).2).imp fun _ h ↦ fun _ ↦ h else ⟨0, fun h ↦ absurd h hq⟩
  choose b hb using hb_ex
  obtain ⟨N₀, i_cut, hw, C, hJ, hI, hκ, M, hM_proper, hM_red, _, η, P, ι, hfin_ι, j, A, N, e, hfinJ, Lg, hMod, B_f, Fcm,
      hact, hodd, eT, θ₀, pt, _, hQ_J, hodd_J, hemb, hη_sep, hη_over, hP_lin, hP_emb, hcoords, hη_dense, hη_spec, hfc,
      hB_f, hFcm, heT_Fcm, heT_quat, hΛ, hL₀, hθ₀, hpt_incl, hpt_zero, hpt_add, hpt_E, hfib, hlev, hhol, _⟩ :=
    exists_carayol_finite_dense_and_flatClosure hF2 hindef 𝒪 d e₀ P_pel hP_0 hP_ram Q h2Q hQ b (fun q hq ↦ hb q hq) hP_unit S_bad hr3 hr_odd hQ_r (fun N_T hN_T ↦ hw_ex r N_T hr3 hr_odd hQ_r hN_T)
  rcases C with ⟨J', I', κ', emb, lc, lc_ne, fc, fc_ne⟩; dsimp at hJ hI hκ
  have hL_full (n : κ') : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (hκ.mp n).1) (hκ.mp n).2) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P_pel.α Q b _ _
  subst hJ hI hκ
  let C : CarayolComplexPointData F d (carayolGoodLocRing D d S_bad r (Nat.card _) hw) := ⟨_, _, _, emb, lc, lc_ne, fc, fc_ne⟩
  let _ := hfinJ; let _ := hMod; let incl := carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
  obtain ⟨hR_noeth, _, hR_ded, _⟩ := carayolGoodLocRing_properties hw
  have _ : IsNoetherianRing (carayolGoodLocRing D d S_bad r (Nat.card _) hw) := hR_noeth; have _ : IsDedekindDomain (carayolGoodLocRing D d S_bad r (Nat.card _) hw) := hR_ded; have _ : IsLocallyNoetherian M.left := LocallyOfFiniteType.isLocallyNoetherian M.hom
  dsimp only at hfib hlev
  have hfc_eq : fc = fun n u t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u := by ext n u t; exact hfib n u t
  have hlc_eq : lc = fun n a t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a) := by ext n a t; rw [hlev, hfib]; rfl
  have h_index : ∀ (s : M.left) (a : _), ∃ o, CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧ CarayolIsNonvanishingIndex incl P s (a - o) := fun s a ↦ by
    obtain ⟨i, v, α, hα, hs_spec, hmax⟩ := exists_carayol_good_arc j hη_dense s; obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp (fc_ne (j i) 0)
    rw [hfc_eq] at ht₀; have h_nonvan0 : ∃ t, carayolThetaNull (carayolRescaledAction (hact (j i)) (hodd (j i))) (θ₀ (j i)) t ≠ 0 := ⟨(eT (j i)).symm t₀, ht₀⟩
    have _ := hL_full (j i)
    obtain ⟨o, ho⟩ := carayol_arc_peak_charts hr3 incl hP_lin hemb (hη_over (j i)) hα hmax (hFcm (j i)) (hact (j i)) (hodd (j i)) (Nat.card_congr (eT (j i)).toEquiv)
      (eT (j i)) (hΛ (j i)) (hL₀ (j i)) (hθ₀ (j i)).1 (hθ₀ (j i)).2 h_nonvan0 (hpt_incl (j i)) (fun b' ↦ by simpa only [hlc_eq] using hcoords (j i) b') a
    have h_open {l k : _} (h_in : New.LandsIn (New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α) ((P (incl l)).opens k)) : s ∈ (P (incl l)).opens k := by
      have h_cp : New.specMap (IsLocalRing.residue v.valuationSubring) (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint v.valuationSubring := by
        apply PrimeSpectrum.ext; apply Ideal.ext; intro x
        change IsLocalRing.residue v.valuationSubring x ∈ IsLocalRing.maximalIdeal _ ↔ x ∈ IsLocalRing.maximalIdeal _
        simp [IsLocalRing.mem_maximalIdeal]
      have h_pt := h_in (x := IsLocalRing.closedPoint _) trivial; change α (New.specMap (IsLocalRing.residue v.valuationSubring) (IsLocalRing.closedPoint _)) ∈ (P (incl l)).opens k at h_pt
      exact hs_spec.mem_open ((P (incl l)).opens k).isOpen (h_cp ▸ h_pt)
    exact ⟨o, fun l k hlk ↦ h_open (ho l k (.inl hlk)), fun l k hlk ↦ h_open (ho l k (.inr (.inl hlk))), fun l k hlk ↦ h_open (ho l k (.inr (.inr hlk)))⟩
  have h_unit_J : IsUnit (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)) : carayolGoodLocRing D d S_bad r (Nat.card _) hw) := by
    let J₀ := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
    have hmem : (Nat.card J₀ : 𝓞 (cmCompositum F d)) ∈ carayolGoodSubmonoid D d S_bad r (Nat.card J₀) := by
      simp only [carayolGoodSubmonoid, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]; rintro w ⟨p, hp_pr, hp_w, _, _, hp_ndvd, _⟩ hc_w
      obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp_pr).coprime_iff_not_dvd.mpr (Int.natCast_dvd_natCast.not.mpr hp_ndvd)
      have huvE : (u : 𝓞 (cmCompositum F d)) * p + (v : 𝓞 (cmCompositum F d)) * Nat.card J₀ = 1 := by exact_mod_cast huv
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (huvE ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hp_w) (w.asIdeal.mul_mem_left _ hc_w)))
    have _ : IsLocalization (carayolGoodSubmonoid D d S_bad r (Nat.card J₀)) (carayolGoodLocRing D d S_bad r (Nat.card J₀) hw) := Localization.subalgebra.isLocalization_subalgebra _ _ (carayolGoodSubmonoid_le_nzd hw)
    simpa using IsLocalization.map_units (carayolGoodLocRing D d S_bad r (Nat.card J₀) hw) ⟨_, hmem⟩
  obtain ⟨hAb, hModA, ε, σ, fD_scaled, he_eq, hClass, hSmooth, hN_pull, hσ, hε_ker, he_smul, hfD_scaled⟩ :=
    exists_carayol_abelianScheme_and_scaled_quatAct hindef 𝒪 d P_pel hP_unit hr3 hm_pos (i_cut := i_cut) (C := C) incl j hη_sep hη_over hη_dense h_unit_J hP_lin hcoords hfc h_index (fun n ↦ n.2)
      (fun n ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) hB_f hFcm hact hodd eT heT_Fcm heT_quat hΛ hL₀ hθ₀ hpt_incl hpt_zero hpt_add hpt_E hfib hlev h_pad_one h_pad_beta h_pad_D
  have _ := hM_proper; have _ := hM_red; let _ := hAb; let _ := hModA
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ Subtype.ext <| (cmEmbAt F d τ₀).injective (by simpa [← hemb] using hxy)
  have _ : Flat M.hom := flat_carayol_base_over_dedekind hemb_inj hη_sep hη_over
  obtain ⟨hN_emb, _, he_coords, he_fib, _, he_sep⟩ := hfc; subst he_eq
  have hL_quat (q : 𝒪.carrier) (n : carayolSimilAdelic D d × UpperHalfPlane) (u : carayolTangentSpace F)
      (hu : u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2) :
      carayolQuatActionFun d e₀ n.2 (quatMap (algebraMap F (cmCompositum F d)) q.val) u ∈
        carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2 := by
    obtain ⟨FD, hFD, _, _, hFD_lat, _⟩ := carayolQuatActionFun_props hindef 𝒪 d P_pel hP_unit (r ^ 2 * N₀)
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2 (quatMap (algebraMap F (cmCompositum F d)) q.val)
    rw [← hFD]; exact hFD_lat (Subring.subset_closure (Or.inr ⟨q.val, q.2, rfl⟩)) u hu
  have _ (n : C.κ) : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2) := hL_full n
  obtain ⟨quatAct, hquat_act, hquat_lin, hquat_add, hquat_mul, hquat_one, hquat_int⟩ :=
    exists_carayol_quatAct_descent hindef 𝒪 j hemb_inj hη_sep hη_over hη_dense hSmooth hN_emb hClass ε he_sep (fun n ↦ he_fib n)
      (fun n ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2) hε_ker (fun n ↦ n.2) hL_quat he_smul hm_pos fD_scaled hfD_scaled
  let X : CarayolThetaFamily (F := F) 𝒪 d _ Lg _ incl M.left (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _)) :=
    { total := A, quatAct := quatAct, quatAct_linear := hquat_lin, quatAct_add := hquat_add, quatAct_mul := hquat_mul, quatAct_one := hquat_one, quatAct_int := hquat_int,
      lineBundle := N, embeds := hN_emb, levelPoints := σ, odd_card_H := hodd_J,
      theta_law := fun {B} _ _ t {T} _ _ q hq ↦ carayol_exists_isThetaStructure Lg incl hP_lin hη_sep hN_emb ε he_sep hact hodd eT hΛ (fun i ↦ (hθ₀ i).1) hpt_incl hpt_zero hσ
        (fun i u ↦ by simpa only [hfc_eq] using he_coords i u) (fun i a ↦ by simpa only [hlc_eq] using hcoords i a) h_index (by simpa using h_unit_J.map (Spec.preimage (t ≫ M.hom)).hom) t hq,
      class_laws := hClass, relative_dim := hSmooth,
      eq_of_level_coords_eq := fun {B} t t' h_base h_coord ↦ by
        have h_base' : t ≫ M.hom = t' ≫ M.hom := by
          let J₀ := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
          let R₀ := carayolGoodLocRing D d S_bad r (Nat.card J₀) hw
          have _ : IsLocalization (carayolGoodSubmonoid D d S_bad r (Nat.card J₀)) R₀ := Localization.subalgebra.isLocalization_subalgebra _ _ (carayolGoodSubmonoid_le_nzd hw)
          have h_pre : CommRingCat.ofHom (algebraMap (𝓞 (cmCompositum F d)) R₀) ≫ Spec.preimage (t ≫ M.hom) =
              CommRingCat.ofHom (algebraMap (𝓞 (cmCompositum F d)) R₀) ≫ Spec.preimage (t' ≫ M.hom) := by
            apply Spec.map_injective; simpa [Scheme.Spec_map, Category.assoc] using h_base
          have h_hom : Spec.preimage (t ≫ M.hom) = Spec.preimage (t' ≫ M.hom) := CommRingCat.hom_ext <|
            IsLocalization.ringHom_ext (carayolGoodSubmonoid D d S_bad r (Nat.card J₀)) (congrArg CommRingCat.Hom.hom h_pre)
          simpa using congrArg Spec.map h_hom
        exact hP_emb.ext (by simpa [← hN_pull, New.LineBundle.pull_pi] using congrArg New.LineBundle.pi (funext h_coord)) h_base' }
  let FC := mkCarayolFlatClosureDatum M (carayolSimilAdelic D d × UpperHalfPlane) η hη_sep A hSmooth
  refine ⟨e₀, P_pel, b, N₀, r, i_cut, hw, FC, rfl, hfinJ, Lg, hMod, X, ι, hfin_ι, j, _, inferInstance, New.LineBundle.pi P, ε, B_f, Fcm, hact, hodd, eT, θ₀,
    hr3, hr_odd, hQ_r, hQ_J, rfl, hP_emb, fun n ↦ by dsimp only [FC, mkCarayolFlatClosureDatum]; rw [hη_over n]; exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hemb)),
    hη_dense, hη_spec, hε_ker, fun n ↦ he_fib n, fun n c u ↦ he_smul c n u, fun n q u ↦ hquat_act q n u, hΛ, hθ₀,
    fun n u ↦ by dsimp only [X]; convert he_coords n u using 1; exact (congrFun (congrFun hfc_eq n) u).symm,
    fun g z₀ ↦ ⟨by simpa only [FC, mkCarayolFlatClosureDatum] using (hhol g z₀).1, by
      obtain ⟨c, hc₁, hc₂⟩ := (hhol g z₀).2
      exact ⟨c, hc₁, fun u₀ t ↦ (hc₂ u₀ t).congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; split_ifs; { rw [hfib]; rfl }; rfl)⟩⟩⟩

end Lib.HilbertGalois.Carayol
