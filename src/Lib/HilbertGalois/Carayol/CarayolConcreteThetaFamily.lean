module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolPeakCharts
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.HilbertGalois.Carayol.CarayolUniversalAbelian

/-! Local `IsThetaStructure` law for a family of abelian schemes whose complex fibres are
uniformised by theta coordinates (`carayol_exists_isThetaStructure`). It supplies the `theta_law`
field of `CarayolThetaFamily`. -/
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

end Lib.HilbertGalois.Carayol
