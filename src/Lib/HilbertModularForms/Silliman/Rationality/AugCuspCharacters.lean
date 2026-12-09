module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Binary Character Duality on `J_K / 2 J_K` at General Cusps

For any `ac : F`, equips the finite `𝔽₂`-space `K := cuspBaseIntIdeal / cuspPeriodIntIdeal` with
cardinality `2^[F:ℚ]`, constructs the quadratic character `cuspQuadChar : K →+ ZMod 2` and the
linear character homomorphism `cuspLinChar : RMTwoTorsionIndex P →+ (K →+ ZMod 2)`, and proves
`card_cuspLinChar_fiber_eq`: every fiber `{δ₂ | cuspLinChar δ₂ = ψ}` has cardinality `2^[F:ℚ]`.
-/

@[expose] public section

noncomputable section

open Complex Finset Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section BinaryTraceAndCardinality

omit [NumberField.IsTotallyReal F] in
/-- Integer trace of an element of the inverse different `𝔡⁻¹ = FractionalIdeal.dual ℤ ℚ 1`. -/
def dualIntTrace {t : F} (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℤ :=
  Classical.choose ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht 1
    (FractionalIdeal.one_mem_one _))

omit [NumberField.IsTotallyReal F] in
lemma dualIntTrace_eq {t : F} (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((dualIntTrace ht : ℤ) : ℚ) = Algebra.trace ℚ F t := by
  have h := Classical.choose_spec ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht 1
    (FractionalIdeal.one_mem_one _))
  dsimp only [dualIntTrace]
  simpa [Algebra.traceForm_apply, mul_one] using h

lemma sum_realEmb_eq_dualIntTrace {t : F}
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∑ w : InfinitePlace F, (realEmb w t : ℂ) = (dualIntTrace ht : ℂ) := by
  rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, ← dualIntTrace_eq ht]
  simp

lemma exp_pi_I_dual_eq_neg_one_pow {t : F}
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w t : ℂ)) =
      (-1 : ℂ) ^ (dualIntTrace ht : ZMod 2).val := by
  rw [sum_realEmb_eq_dualIntTrace ht]
  have hmod : ∃ k : ℤ, dualIntTrace ht = ((dualIntTrace ht : ZMod 2).val : ℤ) + 2 * k := by
    have h0 : ((dualIntTrace ht - ((dualIntTrace ht : ZMod 2).val : ℤ) : ℤ) : ZMod 2) = 0 := by simp
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    have h2k : dualIntTrace ht - ((dualIntTrace ht : ZMod 2).val : ℤ) = 2 * k := by
      simpa using hk
    exact ⟨k, by linarith⟩
  obtain ⟨k, hk⟩ := hmod
  nth_rw 1 [hk]; push_cast
  rw [show Real.pi * Complex.I * (((dualIntTrace ht : ZMod 2).val : ℂ) + 2 * (k : ℂ)) =
      ((dualIntTrace ht : ZMod 2).val : ℂ) * (Real.pi * Complex.I) + (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

omit [NumberField.IsTotallyReal F] in
/-- For any nonzero ideal `J` of `𝓞_F`, `|J / (2 · J)| = 2^[F:ℚ]`. -/
lemma card_ideal_quot_two_mul (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) :
    Nat.card (J ⧸ (Ideal.span {(2 : 𝓞 F)} * J).submoduleOf J) = 2 ^ Module.finrank ℚ F := by
  let I : Ideal (𝓞 F) := Ideal.span {(2 : 𝓞 F)} * J
  have hIJ : I ≤ J := Ideal.mul_le_right
  have hI_ne : I ≠ ⊥ := mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp (by norm_num)) hJ
  have : Finite (𝓞 F ⧸ I) := finite_idealQuot hI_ne
  have : Finite (𝓞 F ⧸ J) := finite_idealQuot hJ
  have hcard_mul : Nat.card (𝓞 F ⧸ I) = Nat.card (𝓞 F ⧸ J) * Nat.card (J ⧸ I.submoduleOf J) := by
    let f : (𝓞 F ⧸ I) →+ (𝓞 F ⧸ J) := (Submodule.factor hIJ).toAddMonoidHom
    have hsurj : Function.Surjective f := Submodule.factor_surjective hIJ
    let Jimg : Submodule (𝓞 F) (𝓞 F ⧸ I) := Submodule.map I.mkQ (J : Submodule (𝓞 F) (𝓞 F))
    have hker : f.ker = Jimg.toAddSubgroup := by
      ext x; induction x using Submodule.Quotient.induction_on with | _ a =>
      change Submodule.Quotient.mk (p := J) a = 0 ↔ Submodule.Quotient.mk (p := I) a ∈ Jimg
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · intro ha; exact ⟨a, ha, rfl⟩
      · rintro ⟨b, hb, hab⟩
        have hba : b - a ∈ I := (Submodule.Quotient.eq I).mp hab
        have := J.sub_mem hb (hIJ hba); simpa using this
    have hcard_ker : Nat.card f.ker = Nat.card (J ⧸ I.submoduleOf J) := by
      rw [hker]
      let g : J →ₗ[𝓞 F] (𝓞 F ⧸ I) := I.mkQ.comp J.subtype
      have hrg : LinearMap.range g = Jimg := by
        ext x; simp [g, Jimg]
      have hkg : LinearMap.ker g = I.submoduleOf J := by
        ext ⟨x, hx⟩
        change Submodule.Quotient.mk (p := I) x = 0 ↔ x ∈ I
        exact Submodule.Quotient.mk_eq_zero I
      exact Nat.card_congr ((LinearEquiv.ofEq _ _ hrg).symm.trans
        (LinearMap.quotKerEquivRange g).symm |>.trans (Submodule.quotEquivOfEq _ _ hkg)).toEquiv
    rw [← hcard_ker]
    have hbij := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
    rw [← hbij, mul_comm]
    exact (AddSubgroup.card_mul_index f.ker).symm
  have habsI : Nat.card (𝓞 F ⧸ I) = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]; rfl
  have habsJ : Nat.card (𝓞 F ⧸ J) = Ideal.absNorm J := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]; rfl
  have h2 : Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}) = 2 ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton,
      show (2 : 𝓞 F) = algebraMap ℤ (𝓞 F) 2 from (map_ofNat (algebraMap ℤ (𝓞 F)) 2).symm,
      Algebra.norm_algebraMap,
      show Module.finrank ℤ (𝓞 F) = Module.finrank ℚ F from NumberField.RingOfIntegers.rank F,
      Int.natAbs_pow]; norm_num
  have hprod : Ideal.absNorm J * Nat.card (J ⧸ I.submoduleOf J) =
      Ideal.absNorm J * 2 ^ Module.finrank ℚ F := by
    rw [← habsJ, ← hcard_mul, habsI, map_mul, h2, mul_comm, habsJ]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ)) hprod

omit [NumberField.IsTotallyReal F] in
/-- For any finite elementary abelian 2-group `K`, `|K →+ ZMod 2| = |K|`. -/
lemma card_addMonoidHom_zmod2_eq {K : Type*} [AddCommGroup K] [Finite K]
    (h2 : ∀ x : K, x + x = 0) : Nat.card (K →+ ZMod 2) = Nat.card K := by
  let _ : SMul (ZMod 2) K := ⟨fun c x ↦ c.val • x⟩
  have hval : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  let _ : Module (ZMod 2) K :=
    { one_smul := fun x ↦ one_nsmul x
      mul_smul := fun a b x ↦ by
        change (a * b).val • x = a.val • (b.val • x)
        rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl <;> simp [hv1]
      smul_zero := fun a ↦ nsmul_zero _
      smul_add := fun a x y ↦ nsmul_add x y _
      add_smul := fun a b x ↦ by
        change (a + b).val • x = a.val • x + b.val • x
        rcases hval a with rfl | rfl <;> rcases hval b with rfl | rfl <;>
          simp [hv1, show (1 + 1 : ZMod 2) = 0 from rfl, h2 x]
      zero_smul := fun x ↦ zero_nsmul x }
  have : Module.Finite (ZMod 2) K := Module.Finite.of_finite
  let b := Module.Free.chooseBasis (ZMod 2) K
  let eqv1 : (K →+ ZMod 2) ≃ (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f ↦
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun c x ↦ by
            fin_cases c
            · change f ((0 : ZMod 2).val • x) = 0 • f x; simp
            · change f ((1 : ZMod 2).val • x) = 1 • f x; simp }
      invFun := fun f ↦ f.toAddMonoidHom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : Nat.card (K →+ ZMod 2) = Nat.card (Module.Free.ChooseBasisIndex (ZMod 2) K → ZMod 2) :=
    Nat.card_congr (eqv1.trans (b.constr (ZMod 2)).symm.toEquiv)
  have h2' : Nat.card K = Nat.card (Module.Free.ChooseBasisIndex (ZMod 2) K → ZMod 2) :=
    Nat.card_congr (b.equivFun.toEquiv)
  exact h1.trans h2'.symm

omit [NumberField.IsTotallyReal F] in
/-- For any nonzero fractional ideal `M`, `|(2⁻¹ · M) / M| = 2^[F:ℚ]`. -/
lemma card_half_fracIdeal_quot (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    let halfM : Submodule (𝓞 F) F :=
      (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
        (M : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    Nat.card (halfM ⧸ (M : Submodule (𝓞 F) F).submoduleOf halfM) = 2 ^ Module.finrank ℚ F := by
  intro halfM
  obtain ⟨d, hd_mem, hd_int⟩ := (M : FractionalIdeal (𝓞 F)⁰ F).isFractional
  have hd_ne : (d : F) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := F)).not.mpr (nonZeroDivisors.ne_zero hd_mem)
  let dM : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * M
  have hdM_le : dM ≤ 1 := by
    intro x hx
    rw [FractionalIdeal.mem_singleton_mul] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr (by
      have hi := hd_int y hy; rwa [Algebra.smul_def] at hi)
  let J : Ideal (𝓞 F) := (dM : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
  have hJ_ne : J ≠ ⊥ := fun h0 ↦
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hd_ne) M.ne_zero <| by
      change dM = 0
      rw [← coeIdeal_comap_eq_of_le_one hdM_le]; change (J : FractionalIdeal (𝓞 F)⁰ F) = 0; rw [h0]; simp
  have h2d_mem (x : halfM) : (2 : F) * (d : F) * x.1 ∈ dM := by
    have hx : x.1 ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
        (M : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.mem_coeToSubmodule.mp x.2
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx
    obtain ⟨y, hy, hy_eq⟩ := hx
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨y, hy, by rw [hy_eq]; field_simp⟩
  have h2d_int (x : halfM) : ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (2 : F) * (d : F) * x.1 :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hdM_le (h2d_mem x))
  let φ : halfM →ₗ[𝓞 F] J :=
    { toFun := fun x ↦ ⟨Classical.choose (h2d_int x), by
        change algebraMap (𝓞 F) F _ ∈ dM; rw [Classical.choose_spec (h2d_int x)]; exact h2d_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (by
        change algebraMap (𝓞 F) F _ = algebraMap (𝓞 F) F _ + algebraMap (𝓞 F) F _
        rw [Classical.choose_spec (h2d_int (x + y)), Classical.choose_spec (h2d_int x),
          Classical.choose_spec (h2d_int y)]; simp [mul_add]))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (by
        change algebraMap (𝓞 F) F _ = algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F _
        rw [Classical.choose_spec (h2d_int (c • x)), Classical.choose_spec (h2d_int x)]
        simp [Algebra.smul_def]; ring)) }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y h
      have hF := congrArg (fun a : J ↦ algebraMap (𝓞 F) F a.1) h
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hF
      rw [Classical.choose_spec (h2d_int x), Classical.choose_spec (h2d_int y)] at hF
      exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero hd_ne) hF)
    · intro ⟨a, ha⟩
      have ha' : (a : F) ∈ dM := ha
      rw [FractionalIdeal.mem_singleton_mul] at ha'
      obtain ⟨y, hy, hy_eq⟩ := ha'
      have hx : (2 : F)⁻¹ * y ∈ halfM := FractionalIdeal.mem_coeToSubmodule.mpr <| by
        rw [FractionalIdeal.spanSingleton_inv]; exact FractionalIdeal.mem_singleton_mul.mpr ⟨y, hy, rfl⟩
      refine ⟨⟨(2 : F)⁻¹ * y, hx⟩, Subtype.ext (Subtype.ext ?_)⟩
      change algebraMap (𝓞 F) F (φ ⟨(2 : F)⁻¹ * y, hx⟩).1 = (a : F)
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Classical.choose_spec (h2d_int ⟨(2 : F)⁻¹ * y, hx⟩), hy_eq]; dsimp only; field_simp
  have h2J : (Ideal.span {(2 : 𝓞 F)} * J : Ideal (𝓞 F)) =
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * dM : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F) := by
    have h2dM_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * dM ≤ 1 := by
      calc FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * dM
          ≤ 1 * 1 := mul_le_mul' (FractionalIdeal.spanSingleton_le_iff_mem.mpr
            ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2, map_ofNat _ 2⟩)) hdM_le
        _ = 1 := one_mul 1
    apply FractionalIdeal.coeIdeal_injective (K := F)
    dsimp only
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      coeIdeal_comap_eq_of_le_one hdM_le, coeIdeal_comap_eq_of_le_one h2dM_le, map_ofNat]
  have hsub : ((M : Submodule (𝓞 F) F).submoduleOf halfM).map φ =
      (Ideal.span {(2 : 𝓞 F)} * J).submoduleOf J := by
    ext ⟨a, ha⟩
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, h2J]
    constructor
    · rintro ⟨x, hx, hφx⟩
      have hF := congrArg (fun b : J ↦ algebraMap (𝓞 F) F b.1) hφx
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hF
      rw [Classical.choose_spec (h2d_int x)] at hF
      change algebraMap (𝓞 F) F a ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * dM
      rw [← hF, mul_assoc]
      exact FractionalIdeal.mem_singleton_mul.mpr
        ⟨(d : F) * x.1, FractionalIdeal.mem_singleton_mul.mpr ⟨x.1, hx, rfl⟩, rfl⟩
    · intro h2a
      obtain ⟨x, hx⟩ := hφ_bij.2 ⟨a, ha⟩
      refine ⟨x, ?_, hx⟩
      have hF := congrArg (fun b : J ↦ algebraMap (𝓞 F) F b.1) hx
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hF
      rw [Classical.choose_spec (h2d_int x)] at hF
      change algebraMap (𝓞 F) F a ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * dM at h2a
      rw [← hF, FractionalIdeal.mem_singleton_mul] at h2a
      obtain ⟨w, hw, hw_eq⟩ := h2a
      rw [FractionalIdeal.mem_singleton_mul] at hw
      obtain ⟨y, hy, hy_eq⟩ := hw
      have hxy : x.1 = y := mul_left_cancel₀ (mul_ne_zero two_ne_zero hd_ne) (by
        rw [hw_eq, hy_eq, mul_assoc])
      exact hxy ▸ hy
  let eqv := Submodule.Quotient.equiv ((M : Submodule (𝓞 F) F).submoduleOf halfM)
    ((Ideal.span {(2 : 𝓞 F)} * J).submoduleOf J) (LinearEquiv.ofBijective φ hφ_bij) hsub
  rw [Nat.card_congr eqv.toEquiv]
  exact card_ideal_quot_two_mul J hJ_ne

end BinaryTraceAndCardinality

section CuspCharacters

/-- The finite `𝔽₂`-quotient `K = J_K / 2 J_K`. -/
abbrev CuspBaseQuot {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) : Type :=
  cuspBaseIntIdeal he hn ac ⧸ (cuspPeriodIntIdeal he hn ac).submoduleOf (cuspBaseIntIdeal he hn ac)

omit [NumberField.IsTotallyReal F] in
lemma cuspPeriodIntIdeal_eq_two_mul {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    cuspPeriodIntIdeal he hn ac = Ideal.span {(2 : 𝓞 F)} * cuspBaseIntIdeal he hn ac := by
  apply FractionalIdeal.coeIdeal_injective (K := F)
  dsimp only [cuspPeriodIntIdeal, cuspBaseIntIdeal]
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
    coeIdeal_comap_eq_of_le_one (cuspPeriodUnit_le_one he hn ac),
    coeIdeal_comap_eq_of_le_one (cuspBaseUnit_le_one he hn ac), map_ofNat]; rfl

omit [NumberField.IsTotallyReal F] in
lemma card_cuspBaseQuot_eq {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    Nat.card (CuspBaseQuot he hn ac) = 2 ^ Module.finrank ℚ F := by
  rw [CuspBaseQuot, cuspPeriodIntIdeal_eq_two_mul]
  exact card_ideal_quot_two_mul _ (cuspBaseIntIdeal_ne_bot he hn ac)

omit [NumberField.IsTotallyReal F] in
lemma cuspBaseQuot_add_self {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F)
    (x : CuspBaseQuot he hn ac) : x + x = 0 := by
  induction x using Submodule.Quotient.induction_on with | _ h =>
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  change ((h.1 + h.1 : 𝓞 F) : F) ∈ (cuspPeriodUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)
  exact FractionalIdeal.mem_singleton_mul.mpr ⟨(h.1 : F), h.2, by push_cast; ring⟩

omit [NumberField.IsTotallyReal F] in
lemma cusp_quad_mem_dual {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F)
    (h : cuspBaseIntIdeal he hn ac) :
    (n : F) * e * (h.1 : F) ^ 2 * ac ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hh1 : (h.1 : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨h.1, rfl⟩
  have hhac : (n : F) * e * ac * (h.1 : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    cuspBaseUnit_mul_ac_le_dual he hn ac (FractionalIdeal.mem_singleton_mul.mpr ⟨(h.1 : F), h.2, rfl⟩)
  convert (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hh1 hhac) using 1; ring

omit [NumberField.IsTotallyReal F] in
/-- Quadratic character `ψ_quad : K →+ ZMod 2` given by `h ↦ Tr(n e h² ac) mod 2`. -/
def cuspQuadChar {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    CuspBaseQuot he hn ac →+ ZMod 2 :=
  QuotientAddGroup.lift ((cuspPeriodIntIdeal he hn ac).submoduleOf (cuspBaseIntIdeal he hn ac)).toAddSubgroup
    { toFun := fun h ↦ (dualIntTrace (cusp_quad_mem_dual he hn ac h) : ZMod 2)
      map_zero' := by
        have h0 : dualIntTrace (cusp_quad_mem_dual he hn ac 0) = 0 :=
          Int.cast_eq_zero.mp (by rw [dualIntTrace_eq]; simp)
        rw [h0, Int.cast_zero]
      map_add' := fun h₁ h₂ ↦ by
        have hcross : (n : F) * e * (h₁.1 : F) * (h₂.1 : F) * ac ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hh1 : (h₁.1 : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
            (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨h₁.1, rfl⟩
          have hh2ac := cuspBaseUnit_mul_ac_le_dual he hn ac
            (FractionalIdeal.mem_singleton_mul.mpr ⟨(h₂.1 : F), h₂.2, rfl⟩)
          convert (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hh1 hh2ac) using 1; ring
        have hq : ((dualIntTrace (cusp_quad_mem_dual he hn ac (h₁ + h₂)) : ℤ) : ℚ) =
            ((dualIntTrace (cusp_quad_mem_dual he hn ac h₁) +
              dualIntTrace (cusp_quad_mem_dual he hn ac h₂) + 2 * dualIntTrace hcross : ℤ) : ℚ) := by
          push_cast; rw [dualIntTrace_eq, dualIntTrace_eq, dualIntTrace_eq, dualIntTrace_eq]
          rw [show (n : F) * e * ((h₁.1 : F) + (h₂.1 : F)) ^ 2 * ac =
              (n : F) * e * (h₁.1 : F) ^ 2 * ac + (n : F) * e * (h₂.1 : F) ^ 2 * ac +
                (2 : ℚ) • ((n : F) * e * (h₁.1 : F) * (h₂.1 : F) * ac) by
            rw [Algebra.smul_def]; simp only [map_ofNat]; ring, map_add, map_add, map_smul, smul_eq_mul]
        have hz : dualIntTrace (cusp_quad_mem_dual he hn ac (h₁ + h₂)) =
            dualIntTrace (cusp_quad_mem_dual he hn ac h₁) +
              dualIntTrace (cusp_quad_mem_dual he hn ac h₂) + 2 * dualIntTrace hcross := by exact_mod_cast hq
        rw [hz]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl] }
    fun h hh ↦ by
      have hz' : (h.1 : F) ∈ (cuspPeriodUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := hh
      rw [cuspPeriodUnit, Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hz'
      obtain ⟨y, hy, hy_eq⟩ := hz'
      have hy2 : (2 : F) * y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨h.1, hy_eq⟩
      have hhalf : (2 : F) * y * ((n : F) * e * ac * y) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [one_mul] using FractionalIdeal.mul_mem_mul hy2
          (cuspBaseUnit_mul_ac_le_dual he hn ac (FractionalIdeal.mem_singleton_mul.mpr ⟨y, hy, rfl⟩))
      have hq : ((dualIntTrace (cusp_quad_mem_dual he hn ac h) : ℤ) : ℚ) = ((2 * dualIntTrace hhalf : ℤ) : ℚ) := by
        push_cast; rw [dualIntTrace_eq, dualIntTrace_eq]
        rw [show (n : F) * e * (h.1 : F) ^ 2 * ac = (2 : ℚ) • ((2 : F) * y * ((n : F) * e * ac * y)) by
          rw [hy_eq, Algebra.smul_def]; simp; ring, map_smul, smul_eq_mul]
      have hz : dualIntTrace (cusp_quad_mem_dual he hn ac h) = 2 * dualIntTrace hhalf := by exact_mod_cast hq
      change (dualIntTrace (cusp_quad_mem_dual he hn ac h) : ZMod 2) = 0
      rw [hz]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]

lemma cusp_lin_mem_dual {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (ac : F)
    (δ₂ : RMTwoTorsionIndex P) (h : cuspBaseIntIdeal (ne_zero_of_isTotallyPositive he.2.1) hn ac) :
    (2 : F) * ((n : F) * e * (h.1 : F) *
      ((r : F) * rmTwoTorsionLift0 P δ₂ * ac + (r : F) * rmTwoTorsionLift1 P δ₂)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have h2α : (2 : F) * ((r : F) * rmTwoTorsionLift0 P δ₂) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hα : rmTwoTorsionLift0 P δ₂ ∈ rmHalfIdeal0 F := by
      dsimp only [rmTwoTorsionLift0]; split_ifs
      · exact zero_mem _
      · exact (Quotient.out δ₂.1 : rmHalfIdeal0 F).2
    rw [rmHalfIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hα
    obtain ⟨u, hu, hu_eq⟩ := hα
    have hru := ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (r : 𝓞 F) hu
    convert FractionalIdeal.mem_coeToSubmodule.mp hru using 1
    rw [hu_eq, Algebra.smul_def, map_natCast]; field_simp
  have h2βe : e * ((2 : F) * ((r : F) * rmTwoTorsionLift1 P δ₂)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hβ : rmTwoTorsionLift1 P δ₂ ∈ rmHalfIdeal1 P := by
      dsimp only [rmTwoTorsionLift1]; split_ifs
      · exact zero_mem _
      · exact (Quotient.out δ₂.2 : rmHalfIdeal1 P).2
    rw [rmHalfIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hβ
    obtain ⟨v, hv, hv_eq⟩ := hβ
    rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
      inv_one, mul_one] at hv
    have hve : e * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := FractionalIdeal.mul_mem_mul he.1 hv
      rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
    have hrve := (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
      (r : 𝓞 F) hve
    convert FractionalIdeal.mem_coeToSubmodule.mp hrve using 1
    rw [hv_eq, Algebra.smul_def, map_natCast]; field_simp
  have hhac := cuspBaseUnit_mul_ac_le_dual he0 hn ac
    (FractionalIdeal.mem_singleton_mul.mpr ⟨(h.1 : F), h.2, rfl⟩)
  have hnh : (n : F) * (h.1 : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨(n : 𝓞 F) * h.1, by simp [map_mul, map_natCast]⟩
  have hsum := (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
    (FractionalIdeal.mem_coeToSubmodule.mpr (by simpa [one_mul] using FractionalIdeal.mul_mem_mul h2α hhac))
    (FractionalIdeal.mem_coeToSubmodule.mpr (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hnh h2βe))
  convert FractionalIdeal.mem_coeToSubmodule.mp hsum using 1; ring

end CuspCharacters

end Lib.HilbertModularForms.Silliman.Rationality
