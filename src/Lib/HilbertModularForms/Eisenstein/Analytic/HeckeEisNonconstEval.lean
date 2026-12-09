module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisNonconstInner
import Lib.Speed
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Evaluation of `heckeEisRawSNonconst` at `s = 0` (`Shimura 1978 Prop 3.4`)

Evaluates `heckeEisRawSNonconst P k χ₁ χ₂ cl z 0` as `(normFactor P k cl)⁻¹` times the explicit
`eisNonconst` `q`-series via `heckeEisNonconst_inner_c_eval`, `summable_heckeEisNonconst_inner_rhs`,
and the `(c, u mod U, t) ↦ (b = u * t, 𝔞 = (u) * 𝔯⁻¹)` fiber collapse (canceling `U.index`).
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma charOnFracIdeal_mk0 {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔞 : (Ideal (𝓞 F))⁰) :
    charOnFracIdeal χ (FractionalIdeal.mk0 F 𝔞) = charOnIdeal χ 𝔞.1 := by
  classical
  have hbot : 𝔞.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2
  by_cases h : 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)
  · have hpt : FractionalIdeal.mk0 F 𝔞 ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
      rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff] at h
      simpa only [FractionalIdeal.coe_mk0] using fun v hv ↦
        (FractionalIdeal.count_coeIdeal_eq_zero_iff hbot).mpr (h.2 v hv)
    have hcls : idealClass (narrowRayModulus 𝔫) ⟨𝔞.1, h⟩ =
        rayClassMk (narrowRayModulus 𝔫) ⟨FractionalIdeal.mk0 F 𝔞, hpt⟩ := by
      rw [idealClass_apply]; congr 1
      exact Subtype.ext (Units.ext <|
        (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom (R := 𝓞 F) (K := F)
          (narrowRayModulus 𝔫).support ⟨𝔞.1, h⟩).trans (FractionalIdeal.coe_mk0 F 𝔞).symm)
    rw [charOnIdeal, dite_eq_left h, charOnFracIdeal, dite_eq_left hpt, hcls]
  · have hpt : FractionalIdeal.mk0 F 𝔞 ∉ idealsPrimeTo (narrowRayModulus 𝔫) := fun hmem ↦ h <| by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
      refine ⟨hbot, fun v hv ↦ ?_⟩
      have hc := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v hv
      rwa [FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal_eq_zero_iff hbot] at hc
    rw [charOnIdeal, dite_eq_right h, charOnFracIdeal, dite_eq_right hpt]

omit [NumberField.IsTotallyReal F] in
private lemma exists_mk0_eq_mul_inv {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}
    (hx0 : x ≠ 0) (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ 𝔞 : (Ideal (𝓞 F))⁰,
      toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ = FractionalIdeal.mk0 F 𝔞 := by
  have hle : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ :
      (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val]
    exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx)
      (FractionalIdeal.zero_le _)).trans_eq (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  obtain ⟨M, hM⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  let 𝔞 : (Ideal (𝓞 F))⁰ := ⟨M, mem_nonZeroDivisors_of_ne_zero fun hb ↦
    Units.ne_zero (toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹) (hM.symm.trans (by rw [hb]; simp))⟩
  exact ⟨𝔞, Units.ext (hM.symm.trans (FractionalIdeal.coe_mk0 F 𝔞).symm)⟩

private lemma heckeEisNonconst_tsum_collapse (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    (∑ᶠ c : ClassGroup (𝓞 F), ∑' p, heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z p) =
      ((eisUnits (𝔫₁ * 𝔫₂) k).index : ℂ) *
        ∑' b : {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x},
          eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl b.1) * eF b.1 z := by
  classical
  let U := eisUnits (𝔫₁ * 𝔫₂) k; let _ : MulAction U F := diagUnitActionF U
  let Q := Quotient (MulAction.orbitRel U F)
  let P_c : ClassGroup (𝓞 F) → Type _ := fun c ↦
    {q : Q // Quotient.out q ≠ 0 ∧ Quotient.out q ∈ (wideClassRep c : FractionalIdeal (𝓞 F)⁰ F)} ×
    {t : F // t ≠ 0 ∧
      t ∈ ((P.t cl * (wideClassRep c)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)}
  let Dom := Σ c : ClassGroup (𝓞 F), P_c c
  let Fterm : Dom → ℂ := fun p ↦ heckeEisNonconstInnerTerm P k χ₁ χ₂ cl p.1 z p.2
  have hsum_c : ∀ c : ClassGroup (𝓞 F), Summable (heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z) :=
    fun c ↦ summable_heckeEisNonconst_inner_rhs P hk χ₁ χ₂ cl c z
  let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  have hF_sum : Summable Fterm := by
    rw [show Fterm = fun x : Dom ↦ ∑ c : ClassGroup (𝓞 F), ({y : Dom | y.1 = c}).indicator Fterm x from
      funext fun x ↦ by
        rw [Finset.sum_eq_single x.1 (fun c _ hc ↦ Set.indicator_of_notMem (Ne.symm hc) _)
          (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem rfl]]
    refine summable_sum fun c _ ↦ (summable_subtype_iff_indicator (s := {y : Dom | y.1 = c})).mp ?_
    exact (Equiv.mk (fun p : P_c c ↦ (⟨⟨c, p⟩, rfl⟩ : {y : Dom | y.1 = c}))
      (fun y ↦ y.2 ▸ y.1.2) (fun _ ↦ rfl) (fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl)).summable_iff.mp (hsum_c c)
  have hLHS_eq : (∑ᶠ c : ClassGroup (𝓞 F), ∑' p, heckeEisNonconstInnerTerm P k χ₁ χ₂ cl c z p) =
      ∑' x : Dom, Fterm x := by
    rw [finsum_eq_sum_of_fintype, ← tsum_fintype (L := SummationFilter.unconditional (ClassGroup (𝓞 F)))]
    exact (hF_sum.tsum_sigma' hsum_c).symm
  let PosSet : Set Dom := {x : Dom | NumberField.IsTotallyPositive (Quotient.out x.2.1.1 * x.2.2.1)}
  let PosDom := ↥PosSet
  have hPos_sum : Summable (fun x : PosDom ↦ Fterm x.1) := hF_sum.comp_injective Subtype.coe_injective
  have hPos_eq : (∑' x : Dom, Fterm x) = ∑' x : PosDom, Fterm x.1 := by
    refine (tsum_congr fun x ↦ ?_).trans (tsum_subtype PosSet Fterm).symm
    by_cases hx : x ∈ PosSet
    · exact (Set.indicator_of_mem hx Fterm).symm
    · rw [Set.indicator_of_notMem hx]; dsimp only [Fterm, heckeEisNonconstInnerTerm]
      exact ite_eq_right (show ¬ NumberField.IsTotallyPositive (Quotient.out x.2.1.1 * x.2.2.1) from hx)
  have hwide_mk : ∀ c : ClassGroup (𝓞 F), ClassGroup.mk F (wideClassRep c) = c := fun c ↦ by
    rw [wideClassRep, ClassGroup.mk_mk0]; exact Classical.epsilon_spec (ClassGroup.mk0_surjective c)
  let c₀ : (Ideal (𝓞 F))⁰ → ClassGroup (𝓞 F) := fun 𝔞 ↦ (ClassGroup.mk0 𝔞)⁻¹
  have hprinc : ∀ 𝔞 : (Ideal (𝓞 F))⁰, ∃ u : F,
      (FractionalIdeal.mk0 F 𝔞 * wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ u := fun 𝔞 ↦
    (FractionalIdeal.isPrincipal_iff _).mp
      ((ClassGroup.mk_eq_one_iff (R := 𝓞 F) (K := F) (I := FractionalIdeal.mk0 F 𝔞 * wideClassRep (c₀ 𝔞))).mp <| by
        rw [map_mul, ClassGroup.mk_mk0, hwide_mk]; simp [c₀])
  let u₀ : (Ideal (𝓞 F))⁰ → F := fun 𝔞 ↦ (hprinc 𝔞).choose
  have hu₀ : ∀ 𝔞 : (Ideal (𝓞 F))⁰,
      (FractionalIdeal.mk0 F 𝔞 * wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (u₀ 𝔞) := fun 𝔞 ↦ (hprinc 𝔞).choose_spec
  have hu₀_ne : ∀ 𝔞 : (Ideal (𝓞 F))⁰, u₀ 𝔞 ≠ 0 := fun 𝔞 h0 ↦
    Units.ne_zero (FractionalIdeal.mk0 F 𝔞 * wideClassRep (c₀ 𝔞)) (by have h := hu₀ 𝔞; rwa [h0, map_zero] at h)
  let PosB := {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x}
  let Tgt := Σ b : PosB, ↥(idealDivisors (idealOfPosElem P cl b.1))
  have hb_mem : ∀ p : PosDom, Quotient.out p.1.2.1.1 * p.1.2.2.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := fun p ↦ by
    have hm := FractionalIdeal.mul_mem_mul p.1.2.1.2.2 p.1.2.2.2.2
    rwa [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one] at hm
  let toIdeal : PosDom → (Ideal (𝓞 F))⁰ := fun p ↦
    (exists_mk0_eq_mul_inv p.1.2.1.2.1 p.1.2.1.2.2).choose
  have htoIdeal_spec : ∀ p : PosDom,
      toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out p.1.2.1.1) p.1.2.1.2.1) * (wideClassRep p.1.1)⁻¹ =
        FractionalIdeal.mk0 F (toIdeal p) := fun p ↦
    (exists_mk0_eq_mul_inv p.1.2.1.2.1 p.1.2.1.2.2).choose_spec
  let toIdealB : PosDom → (Ideal (𝓞 F))⁰ := fun p ↦
    (exists_mk0_eq_mul_inv p.1.2.2.2.1 p.1.2.2.2.2).choose
  have htoIdealB_spec : ∀ p : PosDom,
      toPrincipalIdeal (𝓞 F) F (Units.mk0 p.1.2.2.1 p.1.2.2.2.1) * (P.t cl * (wideClassRep p.1.1)⁻¹)⁻¹ =
        FractionalIdeal.mk0 F (toIdealB p) := fun p ↦
    (exists_mk0_eq_mul_inv p.1.2.2.2.1 p.1.2.2.2.2).choose_spec
  have hprod_ideal : ∀ p : PosDom,
      toIdeal p * toIdealB p = idealOfPosElem P cl (Quotient.out p.1.2.1.1 * p.1.2.2.1) := fun p ↦ by
    have h0 : Quotient.out p.1.2.1.1 * p.1.2.2.1 ≠ 0 := mul_ne_zero p.1.2.1.2.1 p.1.2.2.2.1
    have h1 : (FractionalIdeal.mk0 F (toIdeal p * toIdealB p) : FractionalIdeal (𝓞 F)⁰ F) =
        ((idealOfPosElem P cl (Quotient.out p.1.2.1.1 * p.1.2.2.1)).1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [map_mul, Units.val_mul, ← htoIdeal_spec p, ← htoIdealB_spec p,
        idealOfPosElem_spec P cl (hb_mem p) h0]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, Units.val_mk0,
        mul_inv, inv_inv, map_mul]
      calc (FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out p.1.2.1.1) *
              (wideClassRep p.1.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ p.1.2.2.1 *
              ((P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (wideClassRep p.1.1 : FractionalIdeal (𝓞 F)⁰ F)))
          = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out p.1.2.1.1) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ p.1.2.2.1 * (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            ((wideClassRep p.1.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
              (wideClassRep p.1.1 : FractionalIdeal (𝓞 F)⁰ F)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (Units.ne_zero _), mul_one]
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_inj] at h1; exact Subtype.ext h1
  have htoIdeal_mem : ∀ p : PosDom,
      toIdeal p ∈ idealDivisors (idealOfPosElem P cl (Quotient.out p.1.2.1.1 * p.1.2.2.1)) := fun p ↦
    mem_idealDivisors_iff.mpr ⟨(toIdealB p).1, by rw [← Submonoid.coe_mul, hprod_ideal p]⟩
  have htoIdealB_eq : ∀ p : PosDom,
      toIdealB p = idealDiv (idealOfPosElem P cl (Quotient.out p.1.2.1.1 * p.1.2.2.1)) (toIdeal p) := fun p ↦ by
    rw [← hprod_ideal p, idealDiv_mul_left]
  have hc_eq_c₀ : ∀ p : PosDom, p.1.1 = c₀ (toIdeal p) := fun p ↦ by
    have hmk := congrArg (ClassGroup.mk F) (htoIdeal_spec p)
    rw [ClassGroup.mk_mk0, map_mul, map_inv, hwide_mk,
      ClassGroup.mk_eq_one_iff.mpr ⟨Quotient.out p.1.2.1.1, by simp [coe_toPrincipalIdeal]⟩, one_mul] at hmk
    change p.1.1 = (ClassGroup.mk0 (toIdeal p))⁻¹; rw [← hmk, inv_inv]
  have hsp_eq : ∀ p : PosDom, ∃ ε : (𝓞 F)ˣ, ((ε : 𝓞 F) : F) * u₀ (toIdeal p) = Quotient.out p.1.2.1.1 := fun p ↦ by
    have h2 := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ (I * wideClassRep p.1.1 : FractionalIdeal (𝓞 F)⁰ F))
      (htoIdeal_spec p)
    rw [Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
      coe_toPrincipalIdeal, Units.val_mk0] at h2
    have hx := hu₀ (toIdeal p); rw [← hc_eq_c₀ p] at hx
    obtain ⟨ε, hε⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp (hx.symm.trans h2.symm)
    exact ⟨ε, by simpa [Units.smul_def, Algebra.smul_def] using hε⟩
  have : Finite ((𝓞 F)ˣ ⧸ U) := @Subgroup.finite_quotient_of_finiteIndex _ _ U (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k)
  let _ : Fintype ((𝓞 F)ˣ ⧸ U) := Fintype.ofFinite _
  let toPair : PosDom → Tgt × ((𝓞 F)ˣ ⧸ U) := fun p ↦
    (⟨⟨Quotient.out p.1.2.1.1 * p.1.2.2.1, hb_mem p, p.2⟩, ⟨toIdeal p, htoIdeal_mem p⟩⟩,
      QuotientGroup.mk (Classical.choose (hsp_eq p)))
  have hbij : Function.Bijective toPair := by
    refine ⟨fun ⟨⟨c₁, q₁, t₁⟩, hp₁⟩ ⟨⟨c₂, q₂, t₂⟩, hp₂⟩ heq ↦ ?_, fun ⟨⟨b, ⟨𝔞, h𝔞_mem⟩⟩, uq⟩ ↦ ?_⟩
    · let p₁ : PosDom := ⟨⟨c₁, q₁, t₁⟩, hp₁⟩; let p₂ : PosDom := ⟨⟨c₂, q₂, t₂⟩, hp₂⟩
      have hb_eq : Quotient.out q₁.1 * t₁.1 = Quotient.out q₂.1 * t₂.1 :=
        congrArg (fun x : Tgt × ((𝓞 F)ˣ ⧸ U) ↦ x.1.1.1) heq
      have ha_eq : toIdeal p₁ = toIdeal p₂ :=
        congrArg (fun x : Tgt × ((𝓞 F)ˣ ⧸ U) ↦ x.1.2.1) heq
      have hc : c₁ = c₂ := (hc_eq_c₀ p₁).trans (ha_eq ▸ (hc_eq_c₀ p₂).symm)
      have hδ := U.inv_mem (QuotientGroup.eq.mp (congrArg Prod.snd heq))
      have hε₁ := Classical.choose_spec (hsp_eq p₁); have hε₂ := Classical.choose_spec (hsp_eq p₂)
      have hq : q₁.1 = q₂.1 := by
        rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1]; refine Quotient.sound ⟨⟨_, hδ⟩, ?_⟩
        change ((((Classical.choose (hsp_eq p₁))⁻¹ * Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F) *
            Quotient.out q₂.1 = Quotient.out q₁.1
        rw [mul_inv_rev, inv_inv, Units.val_mul, map_mul, mul_assoc]
        have h1 := congrArg (((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) *
          (((Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F) * ·) hε₂.symm
        have h2 : ((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) *
            (((Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F) *
            (((Classical.choose (hsp_eq p₂) : (𝓞 F)ˣ) : F) * u₀ (toIdeal p₂)) =
            ((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) * u₀ (toIdeal p₁) := by
          rw [mul_assoc ((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F),
            ← mul_assoc (((Classical.choose (hsp_eq p₂))⁻¹ : (𝓞 F)ˣ) : F), ← map_mul, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, map_one, one_mul]
          exact congrArg (((Classical.choose (hsp_eq p₁) : (𝓞 F)ˣ) : F) * ·) (congrArg u₀ ha_eq.symm)
        exact (mul_left_comm _ _ _).trans ((mul_assoc _ _ _).symm.trans (h1.trans (h2.trans hε₁)))
      subst hc; obtain rfl := Subtype.ext hq; obtain rfl := Subtype.ext (mul_left_cancel₀ q₁.2.1 hb_eq); rfl
    · obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective uq
      let y : F := ((u : 𝓞 F) : F) * u₀ 𝔞
      have hy0 : y ≠ 0 := mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) (hu₀_ne 𝔞)
      have hyR : y ∈ (wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
        have hx_mem : u₀ 𝔞 ∈ (wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← hu₀ 𝔞]
          simpa using mul_le_mul_of_nonneg_right FractionalIdeal.coeIdeal_le_one (FractionalIdeal.zero_le _)
        simpa [y, Algebra.smul_def] using
          ((wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (u : 𝓞 F) hx_mem
      let q : Q := (⟦y⟧ : Q); let δ := (Quotient.exact (Quotient.out_eq q)).choose
      have hδ : ((δ.1 : 𝓞 F) : F) * y = Quotient.out q := (Quotient.exact (Quotient.out_eq q)).choose_spec
      have hq0 : Quotient.out q ≠ 0 := hδ ▸ mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr δ.1.ne_zero) hy0
      have hqR : Quotient.out q ∈ (wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa [← hδ, Algebra.smul_def] using
          ((wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (δ.1 : 𝓞 F) hyR
      have hb0 : b.1 ≠ 0 := fun hb_zero ↦ by
        have := NumberField.isTotallyPositive_iff.mp b.2.2 (Classical.arbitrary _) (IsTotallyReal.isReal _)
        simp [hb_zero] at this
      let t : F := (Quotient.out q)⁻¹ * b.1
      have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero hq0) hb0
      have hq_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out q) =
          (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) * (wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← FractionalIdeal.coe_mk0 F 𝔞, hu₀ 𝔞, ← hδ, FractionalIdeal.spanSingleton_eq_spanSingleton]
        refine ⟨(δ.1 * u)⁻¹, ?_⟩
        simp only [Units.smul_def, Algebra.smul_def, y, ← mul_assoc, ← map_mul, ← Units.val_mul]
        rw [mul_assoc (δ.1 * u)⁻¹ δ.1 u, inv_mul_cancel, Units.val_one, map_one, one_mul]
      have htR : t ∈ ((P.t cl * (wideClassRep (c₀ 𝔞))⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        let 𝔟 := idealDiv (idealOfPosElem P cl b.1) 𝔞
        have h𝔟 : idealOfPosElem P cl b.1 = 𝔞 * 𝔟 := idealDiv_spec (mem_idealDivisors_iff.mp h𝔞_mem)
        have hb_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ b.1 =
            (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) * (𝔟.1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have h2 := congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ I * (P.t cl : FractionalIdeal (𝓞 F)⁰ F))
            (idealOfPosElem_spec P cl b.2.1 hb0)
          rw [mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at h2
          rw [← h2, h𝔟, Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]; ring
        have ha0 : (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2)
        have ht_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ t =
            ((P.t cl * (wideClassRep (c₀ 𝔞))⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
              (𝔟.1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [show t = (Quotient.out q)⁻¹ * b.1 from rfl, map_mul, map_inv₀, hb_sp, hq_sp,
            mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
          calc ((𝔞.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
                ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) * (𝔟.1 : FractionalIdeal (𝓞 F)⁰ F))
              = ((𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) * (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
                  ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (wideClassRep (c₀ 𝔞) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
                    (𝔟.1 : FractionalIdeal (𝓞 F)⁰ F)) := by ring
            _ = _ := by rw [mul_inv_cancel₀ ha0, one_mul]
        rw [← FractionalIdeal.spanSingleton_le_iff_mem, ht_sp]
        exact (mul_le_mul_of_nonneg_left FractionalIdeal.coeIdeal_le_one (FractionalIdeal.zero_le _)).trans_eq (mul_one _)
      have hqt_eq : Quotient.out q * t = b.1 := mul_inv_cancel_left₀ hq0 b.1
      have hpos : NumberField.IsTotallyPositive (Quotient.out q * t) := hqt_eq ▸ b.2.2
      let p : PosDom := ⟨⟨c₀ 𝔞, ⟨q, hq0, hqR⟩, ⟨t, ht0, htR⟩⟩, hpos⟩
      have ha_eq : toIdeal p = 𝔞 := by
        have hval := congrArg (fun I : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ (I : FractionalIdeal (𝓞 F)⁰ F))
          ((htoIdeal_spec p).symm.trans (Units.ext (by
            rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val, hq_sp,
              mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
              FractionalIdeal.coe_mk0]) :
            toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out q) hq0) * (wideClassRep (c₀ 𝔞))⁻¹ =
              FractionalIdeal.mk0 F 𝔞))
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_inj] at hval
        exact Subtype.ext hval
      refine ⟨p, Prod.ext ?_ ?_⟩
      · have hs : ∀ {b₁ b₂ : PosB} (_ : b₁ = b₂) {a₁ : ↥(idealDivisors (idealOfPosElem P cl b₁.1))}
            {a₂ : ↥(idealDivisors (idealOfPosElem P cl b₂.1))}, a₁.1 = a₂.1 → (⟨b₁, a₁⟩ : Tgt) = ⟨b₂, a₂⟩ := by
          rintro b₁ _ rfl ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ rfl; rfl
        exact hs (Subtype.ext hqt_eq) ha_eq
      · have hε : ((Classical.choose (hsp_eq p) : (𝓞 F)ˣ) : F) * u₀ 𝔞 = Quotient.out q := by
          rw [← ha_eq]; exact Classical.choose_spec (hsp_eq p)
        have heq_u : Classical.choose (hsp_eq p) = u * δ.1 := by
          ext1; apply IsFractionRing.injective (𝓞 F) F
          simpa [Units.val_mul, map_mul, mul_comm u] using
            mul_right_cancel₀ (hu₀_ne 𝔞) (hε.trans hδ.symm |>.trans (mul_assoc _ _ _).symm)
        change QuotientGroup.mk (Classical.choose (hsp_eq p)) = QuotientGroup.mk u
        rw [heq_u, QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]; exact U.inv_mem δ.2
  let e : PosDom ≃ Tgt × ((𝓞 F)ˣ ⧸ U) := Equiv.ofBijective toPair hbij
  let g : Tgt → ℂ := fun y ↦
    charOnIdeal χ₁ y.2.1.1 * charOnIdeal χ₂ (idealDiv (idealOfPosElem P cl y.1.1) y.2.1).1 *
      (Ideal.absNorm (idealDiv (idealOfPosElem P cl y.1.1) y.2.1).1 : ℂ) ^ (k - 1).toNat * eF y.1.1 z
  have hF_congr : ∀ q : Tgt × ((𝓞 F)ˣ ⧸ U), Fterm (e.symm q).1 = g q.1 := fun ⟨y, uq⟩ ↦ by
    set p := e.symm (y, uq)
    have hp_eq : toPair p = (y, uq) := e.apply_symm_apply (y, uq)
    have hb_eq : Quotient.out p.1.2.1.1 * p.1.2.2.1 = y.1.1 := congrArg (fun x ↦ x.1.1.1) hp_eq
    have ha_eq : toIdeal p = y.2.1 := congrArg (fun x ↦ x.1.2.1) hp_eq
    have h𝔟_eq : toIdealB p = idealDiv (idealOfPosElem P cl y.1.1) y.2.1 := by
      rw [htoIdealB_eq p, hb_eq, ha_eq]
    have hp_pos : NumberField.IsTotallyPositive (Quotient.out p.1.2.1.1 * p.1.2.2.1) := p.2
    dsimp only [Fterm, heckeEisNonconstInnerTerm]
    rw [ite_eq_left hp_pos, htoIdeal_spec p, htoIdealB_spec p, ha_eq, h𝔟_eq, hb_eq,
      charOnFracIdeal_mk0 χ₁, charOnFracIdeal_mk0 χ₂, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
    simp [g]
  have hg_sum : Summable (fun q : Tgt × ((𝓞 F)ˣ ⧸ U) ↦ g q.1) :=
    (e.symm.summable_iff.mpr hPos_sum).congr hF_congr
  have hg1 : Summable g := by
    simpa [Function.comp_def] using hg_sum.comp_injective (Prod.mk_left_injective (QuotientGroup.mk 1))
  have hsum_pair : (∑' p : PosDom, Fterm p.1) = (U.index : ℂ) * ∑' y : Tgt, g y := by
    rw [← e.symm.tsum_eq (fun p : PosDom ↦ Fterm p.1), tsum_congr hF_congr,
      ← (Equiv.sigmaEquivProd Tgt ((𝓞 F)ˣ ⧸ U)).tsum_eq (fun q ↦ g q.1)]
    change (∑' c : (_ : Tgt) × ((𝓞 F)ˣ ⧸ U),
      ((fun q ↦ g q.1) ∘ ⇑(Equiv.sigmaEquivProd Tgt ((𝓞 F)ˣ ⧸ U))) c) = _
    rw [(hg_sum.comp_injective (Equiv.sigmaEquivProd _ _).injective).tsum_sigma'
      (fun y ↦ hg_sum.comp_injective (Prod.mk_right_injective y))]
    simp_rw [Function.comp_apply, Equiv.sigmaEquivProd_apply, tsum_fintype, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, ← Subgroup.index_eq_card]
    exact hg1.tsum_mul_left (U.index : ℂ)
  rw [hLHS_eq, hPos_eq, hsum_pair]; congr 1
  rw [hg1.tsum_sigma' (fun b ↦ hg1.comp_injective fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)]
  refine tsum_congr fun b ↦ ?_
  rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (idealDivisors (idealOfPosElem P cl b.1))
    (fun 𝔞 ↦ charOnIdeal χ₁ 𝔞.1 * charOnIdeal χ₂ (idealDiv (idealOfPosElem P cl b.1) 𝔞).1 *
      (Ideal.absNorm (idealDiv (idealOfPosElem P cl b.1) 𝔞).1 : ℂ) ^ (k - 1).toNat * eF b.1 z),
    ← Finset.sum_mul]
  congr 1; dsimp only [eisNonconst, eisSum]
  refine Finset.sum_bij (fun 𝔞 _ ↦ idealDiv (idealOfPosElem P cl b.1) 𝔞)
    (fun 𝔞 h𝔞 ↦ mem_idealDivisors_iff.mpr
      ⟨𝔞.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec (mem_idealDivisors_iff.mp h𝔞))⟩)
    (fun a ha b' hb' h ↦ by
      rw [← idealDiv_invol (mem_idealDivisors_iff.mp ha),
        ← idealDiv_invol (mem_idealDivisors_iff.mp hb'), h])
    (fun 𝔯 h𝔯 ↦ ⟨idealDiv (idealOfPosElem P cl b.1) 𝔯, mem_idealDivisors_iff.mpr
        ⟨𝔯.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec (mem_idealDivisors_iff.mp h𝔯))⟩,
      idealDiv_invol (mem_idealDivisors_iff.mp h𝔯)⟩)
    (fun 𝔞 h𝔞 ↦ by rw [idealDiv_invol (mem_idealDivisors_iff.mp h𝔞)])

/-- Evaluation of `heckeEisRawSNonconst` at `s = 0` as the explicit `eisNonconst` `q`-series. -/
theorem heckeEisRawSNonconst_at_zero (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) :
    heckeEisRawSNonconst P k χ₁ χ₂ cl z 0 =
      (normFactor P k cl)⁻¹ *
        ∑' b : {x : F // x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ∧ NumberField.IsTotallyPositive x},
          eisNonconst k 𝔫₁ 𝔫₂ χ₁ χ₂ (idealOfPosElem P cl b.1) * eF b.1 z := by
  classical
  let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  dsimp only [heckeEisRawSNonconst]
  rw [neg_zero, Complex.cpow_zero, mul_one, mul_zero, add_zero]
  rw [mul_assoc (heckeEisConst P k 𝔫₁ 𝔫₂ cl), finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun c _ ↦ (mul_assoc _ _ _).symm.trans
    (heckeEisNonconst_inner_c_eval P hk χ₁ χ₂ hsgn hprim cl c z)]
  rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype, heckeEisNonconst_tsum_collapse P hk χ₁ χ₂ cl z]
  have ht_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))))
  have hnf_mul : normFactor P k cl *
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (k : ℂ)) =
      (normFactor P k cl)⁻¹ := by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_cpow ht_pos.le]
    simp only [normFactor, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1
    rw [← Real.rpow_add ht_pos, show -(k : ℝ) / 2 + (k : ℝ) = -(-(k : ℝ) / 2) by ring,
      Real.rpow_neg ht_pos.le]
  have hDpos : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hsqrt : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hDpos).ne'
  have hd_ne : (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))))
  have hN2 : (Ideal.absNorm 𝔫₂.1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔫₂.2)
  have hPi : (-2 * (Real.pi : ℂ) * Complex.I) ^ (k * (Module.finrank ℚ F : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hG : (Complex.Gamma (k : ℂ)) ^ Module.finrank ℚ F ≠ 0 :=
    pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos (by rw [intCast_re]; exact_mod_cast hk))
  have hUi : ((eisUnits (𝔫₁ * 𝔫₂) k).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Subgroup.FiniteIndex.index_ne_zero _ _ _ (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k))
  dsimp only [heckeEisConst]
  rw [← hnf_mul]
  field_simp [hsqrt, hd_ne, hN2, hPi, hG, hUi]

end Lib.HilbertModularForms
