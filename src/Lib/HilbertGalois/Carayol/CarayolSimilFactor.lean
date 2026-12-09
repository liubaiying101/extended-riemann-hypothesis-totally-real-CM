module

public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma localConjStar_mem_localCarayolOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d))
    {x : carayolLocalAlg D (cmCompositum F d) w} (hx : x ∈ localCarayolOrder 𝒪 d w) :
    localConjStar w x ∈ localCarayolOrder 𝒪 d (star w) := by
  have hF := cmCompositum_star_algebraMap F d
  let f : carayolLocalAlg D (cmCompositum F d) w →+ carayolLocalAlg D (cmCompositum F d) (star w) :=
    localConjStar w
  have hf_one : f 1 = 1 := QuaternionAlgebra.ext (map_one _)
    (by change -(New.conjLoc (rfl : star w = star w) 0) = 0; simp)
    (by change -(New.conjLoc (rfl : star w = star w) 0) = 0; simp)
    (by change -(New.conjLoc (rfl : star w = star w) 0) = 0; simp)
  have hlocE (c : cmCompositum F d) :
      New.conjLoc (rfl : star w = star w)
        (New.evalAt w (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) c)) =
        New.evalAt (star w) (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (star c)) :=
    New.locMap_algebraMap (starRingEnd (cmCompositum F d)) (star_eq_iff_star_eq.mp rfl) c
  have hf_mul (u v : carayolLocalAlg D (cmCompositum F d) w) : f (u * v) = f v * f u := by
    have hloc (c : F) : New.conjLoc (rfl : star w = star w)
        (New.evalAt w (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))
          (algebraMap F (cmCompositum F d) c))) =
        New.evalAt (star w) (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))
          (algebraMap F (cmCompositum F d) c)) := by
      rw [hlocE, hF c]
    rcases u with ⟨_, _, _, _⟩; rcases v with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      · dsimp only [f, localConjStar, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
          QuaternionAlgebra.imK_mul, map_add, map_sub, map_mul, zero_mul, add_zero, RingHom.comp_apply]
        try simp only [hloc D.a]
        try simp only [hloc D.b]
        ring
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨r, rfl⟩ | ⟨b, hb, rfl⟩
    · refine Subring.subset_closure (Or.inl ⟨⟨New.conjLoc (rfl : star w = star w) r.1,
        New.mem_LocInt.mpr (by simpa using New.mem_LocInt.mp r.2)⟩, ?_⟩)
      refine QuaternionAlgebra.ext rfl ?_ ?_ ?_ <;>
        (change 0 = -(New.conjLoc (rfl : star w = star w) 0); simp)
    · refine Subring.subset_closure (Or.inr ⟨carayolStar b, carayolOrder_star_mem 𝒪 d hb, ?_⟩)
      let evs : cmCompositum F d →+* New.LocField (star w) :=
        (New.evalAt (star w)).comp (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)))
      change carayolEvalAtE D (cmCompositum F d) (star w) (carayolDiagEmbE D _ (carayolStar b)) =
        localConjStar w (carayolEvalAtE D (cmCompositum F d) w (carayolDiagEmbE D _ b))
      refine QuaternionAlgebra.ext (hlocE b.re).symm ?_ ?_ ?_ <;>
        exact (map_neg evs _).trans (congrArg Neg.neg (hlocE _)).symm
  | zero => rw [map_zero]; exact (localCarayolOrder 𝒪 d (star w)).zero_mem
  | one => rw [hf_one]; exact (localCarayolOrder 𝒪 d (star w)).one_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (localCarayolOrder 𝒪 d (star w)).add_mem ha hb
  | neg _ _ ha => rw [map_neg]; exact (localCarayolOrder 𝒪 d (star w)).neg_mem ha
  | mul _ _ _ _ ha hb => rw [hf_mul]; exact (localCarayolOrder 𝒪 d (star w)).mul_mem hb ha

lemma star_mem_adelicCarayolOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {y : carayolAdelicAlg D (cmCompositum F d)}
    (hy : y ∈ adelicCarayolOrder 𝒪 d) : carayolStarAdelic y ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
  have hstar_at (z : New.𝔸f (cmCompositum F d)) :
      (star z) (star (star w)) = New.conjLoc (rfl : star (star w) = star (star w)) (z (star w)) := by
    rw [New.star_eq_adeleMap]
    exact New.adeleMap_apply (starRingEnd (cmCompositum F d)) (star_star (star w)) z
  have heq : carayolEvalAtE D (cmCompositum F d) (star (star w)) (carayolStarAdelic y) =
      localConjStar (star w) (carayolEvalAtE D (cmCompositum F d) (star w) y) :=
    QuaternionAlgebra.ext (hstar_at y.re) (congrArg Neg.neg (hstar_at y.imI))
      (congrArg Neg.neg (hstar_at y.imJ)) (congrArg Neg.neg (hstar_at y.imK))
  rw [← star_star w, heq]
  exact localConjStar_mem_localCarayolOrder 𝒪 d (star w) (hy (star w))

lemma exists_hilbert90_finAdele {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (u : (New.𝔸f (cmCompositum F d))ˣ) (hu : star u.val * u.val = 1) :
    ∃ e : (New.𝔸f (cmCompositum F d))ˣ, star e.val = u⁻¹.val * e.val := by
  classical
  let E := cmCompositum F d
  let ζ := algebraMap E (New.𝔸f E) (sqrtNegDGen F d)
  have hζ_ne : sqrtNegDGen F d ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr (by have := Fact.out (p := d % 4 = 3); omega) : (d : E) ≠ 0)
      (neg_eq_zero.mp (by simpa [h] using (sqrtNegDGen_sq F d).symm))
  have hζ_unit : IsUnit ζ := (Ne.isUnit hζ_ne).map (algebraMap E (New.𝔸f E))
  have hζ_star (w : New.FinPlace E) : New.conjLoc (star_star w) (ζ (star w)) = -ζ w := by
    rw [← New.finAdele_star_apply, New.star_algebraMap_finAdele, cmCompositum_star_sqrtNegDGen,
      map_neg, New.finAdele_neg_apply]
  let b1 (w : New.FinPlace E) : New.LocField w := 1 + u.val w
  let b2 (w : New.FinPlace E) : New.LocField w := (1 - u.val w) * ζ w
  let P1 (w : New.FinPlace E) : Prop :=
    Valued.v (b1 w) = 1 ∨ (Valued.v (b2 w) ≠ 1 ∧ b1 w ≠ 0)
  let f (w : New.FinPlace E) : New.LocField w :=
    if star w = w then if P1 w then b1 w else b2 w
    else if WellOrderingRel w (star w) then 1 else ((star u.val) w)⁻¹
  have hf_ne (w : New.FinPlace E) : f w ≠ 0 := by
    dsimp only [f]
    by_cases hsw : star w = w
    · simp only [hsw, ↓reduceIte]
      by_cases hP1 : P1 w
      · simp only [hP1, ↓reduceIte]
        rcases hP1 with h1 | ⟨_, hb1⟩
        · intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
        · exact hb1
      · simp only [hP1, ↓reduceIte]
        by_cases hb1 : b1 w = 0
        · have huw : u.val w = -1 := eq_neg_of_add_eq_zero_right hb1
          refine mul_ne_zero ?_ (hζ_unit.map (New.evalAt w)).ne_zero
          rw [huw, sub_neg_eq_add]; norm_num
        · have h2 : Valued.v (b2 w) = 1 := by
            by_contra hne; exact hP1 (Or.inr ⟨hne, hb1⟩)
          intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
    · simp only [hsw, ↓reduceIte]; split_ifs
      · exact one_ne_zero
      · exact inv_ne_zero (((u.isUnit.map starRingAut.toMonoidHom).map (New.evalAt w)).ne_zero)
  have h_v_unit (x : (New.𝔸f E)ˣ) : ∀ᶠ w : New.FinPlace E in .cofinite, Valued.v (x.val w) = 1 := by
    filter_upwards [x.val.property, (x⁻¹ : (New.𝔸f E)ˣ).val.property] with w h1 h2
    have hinv : x⁻¹.val w = (x.val w)⁻¹ := (New.idele_inv_apply_and_ne_zero w x).1
    have hpos : 0 < Valued.v (x.val w) := Valued.v.pos_iff.mpr (New.idele_inv_apply_and_ne_zero w x).2
    exact le_antisymm h1 (by rw [← inv_le_one₀ hpos, ← map_inv₀, ← hinv]; exact h2)
  have hf_v : ∀ᶠ w : New.FinPlace E in .cofinite, Valued.v (f w) = 1 := by
    let uStar : (New.𝔸f E)ˣ := Units.map starRingAut.toMonoidHom u
    have h2_cofin : ∀ᶠ w : New.FinPlace E in .cofinite, (2 : 𝓞 E) ∉ w.asIdeal :=
      (New.finite_natCast_mem (K := E) 2).compl_mem_cofinite
    filter_upwards [h_v_unit u, h_v_unit uStar, h_v_unit hζ_unit.unit, h2_cofin] with w huw huSw hζw h2w
    have hζw' : Valued.v (ζ w) = 1 := hζw
    have hle1 : Valued.v (b1 w) ≤ 1 :=
      (Valuation.map_add_le_max' _ _ _).trans (max_le (by simp) huw.le)
    have hle2 : Valued.v (1 - u.val w) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (Valuation.map_add_le_max' _ _ _).trans (max_le (by simp) (by simpa using huw.le))
    have h2v : Valued.v (2 : New.LocField w) = 1 := by
      simpa only [map_ofNat] using New.v_algebraMap_eq_one (w := w) h2w
    have hmax : (1 : WithZero (Multiplicative ℤ)) ≤ max (Valued.v (b1 w)) (Valued.v (1 - u.val w)) := by
      rw [← h2v, show (2 : New.LocField w) = b1 w + (1 - u.val w) by dsimp [b1]; ring]
      exact Valuation.map_add_le_max' _ _ _
    have h_or : Valued.v (b1 w) = 1 ∨ Valued.v (b2 w) = 1 := by
      rcases le_max_iff.mp hmax with h1 | h2
      · exact Or.inl (le_antisymm hle1 h1)
      · exact Or.inr (by simp [b2, le_antisymm hle2 h2, hζw'])
    dsimp only [f]
    by_cases hsw : star w = w
    · simp only [hsw, ↓reduceIte]
      by_cases hP1 : P1 w
      · simp only [hP1, ↓reduceIte]
        rcases hP1 with h1 | ⟨h2, _⟩
        · exact h1
        · exact h_or.resolve_right h2
      · simp only [hP1, ↓reduceIte]
        exact h_or.resolve_left fun h1 ↦ hP1 (Or.inl h1)
    · simp only [hsw, ↓reduceIte]; split_ifs
      · simp
      · simp only [map_inv₀]; exact inv_eq_one.mpr huSw
  let e_val : New.𝔸f E := ⟨f, hf_v.mono fun w hw ↦ New.mem_LocInt.mpr hw.le⟩
  let e_inv : New.𝔸f E := ⟨fun w ↦ (f w)⁻¹, hf_v.mono fun w hw ↦ New.mem_LocInt.mpr (by simp [hw])⟩
  let e : (New.𝔸f E)ˣ := ⟨e_val, e_inv,
    DFunLike.ext _ _ fun w ↦ mul_inv_cancel₀ (hf_ne w),
    DFunLike.ext _ _ fun w ↦ inv_mul_cancel₀ (hf_ne w)⟩
  refine ⟨e, DFunLike.ext _ _ fun w ↦ ?_⟩
  change (star e.val) w = u⁻¹.val w * e.val w
  rw [(New.idele_inv_apply_and_ne_zero w u).1]
  have hu_conj : New.conjLoc (star_star w) (u.val (star w)) = (u.val w)⁻¹ := by
    rw [← New.finAdele_star_apply]
    have h1 := congrArg (fun x : New.𝔸f E ↦ x w) hu
    change (star u.val) w * u.val w = 1 at h1
    exact eq_inv_of_mul_eq_one_left h1
  by_cases hsw : star w = w
  · have hf_sw : f (star w) = if P1 w then b1 (star w) else b2 (star w) := by
      dsimp only [f]; simp only [hsw, ↓reduceIte]
    have hf_w : f w = if P1 w then b1 w else b2 w := by dsimp only [f]; simp only [hsw, ↓reduceIte]
    change New.conjLoc (star_star w) (f (star w)) = (u.val w)⁻¹ * f w
    rw [hf_sw, hf_w]
    by_cases hP : P1 w
    · simp only [hP, ↓reduceIte, b1, map_add, map_one, hu_conj]
      rw [mul_add, mul_one, inv_mul_cancel₀ (New.idele_inv_apply_and_ne_zero w u).2, add_comm]
    · simp only [hP, ↓reduceIte, b2, map_mul, map_sub, map_one, hu_conj, hζ_star]
      have hne : u.val w ≠ 0 := (New.idele_inv_apply_and_ne_zero w u).2
      field_simp [hne]; ring
  · have hssw : star (star w) ≠ star w := by rw [star_star]; exact Ne.symm hsw
    have hsw' : w ≠ star w := Ne.symm hsw
    by_cases hwo : WellOrderingRel w (star w)
    · have hf_sw : f (star w) = ((star u.val) (star w))⁻¹ := by
        dsimp only [f]; simp only [hsw', ↓reduceIte, star_star, asymm hwo]
      have hf_w : f w = 1 := by dsimp only [f]; simp only [hsw, hwo, ↓reduceIte]
      change New.conjLoc (star_star w) (f (star w)) = (u.val w)⁻¹ * f w
      rw [hf_sw, hf_w, mul_one, map_inv₀, ← New.finAdele_star_apply, star_star]
    · have hwo' : WellOrderingRel (star w) w :=
        ((trichotomous_of WellOrderingRel w (star w)).resolve_left hwo).resolve_left (Ne.symm hsw)
      have hf_sw : f (star w) = 1 := by dsimp only [f]; simp only [hsw', ↓reduceIte, star_star, hwo']
      have hf_w : f w = ((star u.val) w)⁻¹ := by
        dsimp only [f]; simp only [hsw, hwo, ↓reduceIte]
      change New.conjLoc (star_star w) (f (star w)) = (u.val w)⁻¹ * f w
      rw [hf_sw, hf_w, map_one]
      have h1 := congrArg (fun x : New.𝔸f E ↦ x w) hu
      change (star u.val) w * u.val w = 1 at h1
      rw [← mul_inv, mul_comm (u.val w), h1, inv_one]

/-- Local Hilbert 90 factorization of `G'(𝔸_f)`: every `g ∈ G'(𝔸_f)` factors as
`carayolCMInclAdelic e * carayolQuatInclAdelic d_f` (`e ∈ (𝔸_{E_d}^f)ˣ`, `d_f ∈ Dˣ(𝔸_F^f)`). -/
theorem carayolSimilAdelic_factor_quat_cm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d) :
    ∃ (e : (New.𝔸f (cmCompositum F d))ˣ) (d_f : D.QuatAdelic),
      g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e *
        carayolQuatInclAdelic D (cmCompositum F d) d_f := by
  let E := cmCompositum F d
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  obtain ⟨c, ε, hc_pos, hg_eq⟩ := g.property
  have hc_unit : IsUnit (c : New.𝔸f ℚ) := (Ne.isUnit (Rat.cast_ne_zero.mpr hc_pos.ne')).map _
  have hε_unit : IsUnit (ε.val : New.𝔸f ℚ) := ε.isUnit.map (New.Ô ℚ).subtype.toMonoidHom
  let lamU : (New.𝔸f E)ˣ := (hc_unit.mul hε_unit).unit.map (New.finAdeleIncl ℚ E).toMonoidHom
  let nrd_g : (New.𝔸f E)ˣ := Units.map (quatNrd : carayolAdelicAlg D E →*₀ New.𝔸f E).toMonoidHom g.val
  let u : (New.𝔸f E)ˣ := lamU * nrd_g⁻¹
  let σB : carayolAdelicAlg D E →+* carayolAdelicAlg D E :=
    { toFun x := ⟨star x.re, star x.imI, star x.imJ, star x.imK⟩
      map_one' := by ext <;> simp
      map_mul' x y := by
        have hst (a : F) : star (algebraMap E (New.𝔸f E) (algebraMap F E a)) =
            algebraMap E (New.𝔸f E) (algebraMap F E a) := by
          rw [New.star_algebraMap_finAdele, cmCompositum_star_algebraMap F d]
        rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp [hst D.a, hst D.b]
      map_zero' := by ext <;> simp
      map_add' x y := by rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; ext <;> simp }
  let qConj (x : carayolAdelicAlg D E) : carayolAdelicAlg D E := ⟨x.re, -x.imI, -x.imJ, -x.imK⟩
  have hqConj_star (x : carayolAdelicAlg D E) : qConj (carayolStarAdelic x) = σB x := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [qConj, carayolStarAdelic, σB]
  have hqConj_smul (a : New.𝔸f E) (x : carayolAdelicAlg D E) : qConj (a • x) = a • qConj x := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [qConj, smul_eq_mul]
  have hσ_smul (a : New.𝔸f E) (x : carayolAdelicAlg D E) : σB (a • x) = star a • σB x := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [σB, smul_eq_mul]
  have hσ_invol (x : carayolAdelicAlg D E) : σB (σB x) = x := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [σB]
  have h_step : nrd_g.val • carayolStarAdelic g.val.val = lamU.val • qConj g.val.val := by
    have hsmul (a : New.𝔸f E) (x : carayolAdelicAlg D E) : a • x = ⟨a, 0, 0, 0⟩ * x := by
      rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul]
    have hcentral (a : New.𝔸f E) (x : carayolAdelicAlg D E) : x * ⟨a, 0, 0, 0⟩ = ⟨a, 0, 0, 0⟩ * x := by
      rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring
    have hsn : qConj g.val.val * g.val.val = ⟨quatNrd g.val.val, 0, 0, 0⟩ := by
      rcases g.val.val with ⟨_, _, _, _⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qConj, quatNrd] <;> ring
    calc nrd_g.val • carayolStarAdelic g.val.val
        = ⟨quatNrd g.val.val, 0, 0, 0⟩ * carayolStarAdelic g.val.val := hsmul _ _
      _ = (qConj g.val.val * g.val.val) * carayolStarAdelic g.val.val := by rw [hsn]
      _ = qConj g.val.val * (g.val.val * carayolStarAdelic g.val.val) := by rw [mul_assoc]
      _ = qConj g.val.val * ⟨lamU.val, 0, 0, 0⟩ := by rw [hg_eq]; rfl
      _ = lamU.val • qConj g.val.val := by rw [hcentral, ← hsmul]
  have h_conj : nrd_g.val • σB g.val.val = lamU.val • g.val.val := by
    have h := congrArg qConj h_step
    simpa [hqConj_smul, hqConj_star, show qConj (qConj g.val.val) = g.val.val by
      rcases g.val.val with ⟨_, _, _, _⟩; ext <;> simp [qConj]] using h
  have hσ_g : σB g.val.val = u.val • g.val.val := by
    calc σB g.val.val = (nrd_g⁻¹.val * nrd_g.val) • σB g.val.val := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = nrd_g⁻¹.val • (nrd_g.val • σB g.val.val) := (smul_smul _ _ _).symm
      _ = nrd_g⁻¹.val • (lamU.val • g.val.val) := by rw [h_conj]
      _ = u.val • g.val.val := by rw [smul_smul]; congr 1; simp [u, mul_comm]
  have hu_norm : star u.val * u.val = 1 := by
    have h1 : (star u.val * u.val) • g.val.val = g.val.val := by
      calc (star u.val * u.val) • g.val.val = star u.val • (u.val • g.val.val) := (smul_smul _ _ _).symm
        _ = σB (σB g.val.val) := by rw [← hσ_g, ← hσ_smul, ← hσ_g]
        _ = g.val.val := hσ_invol g.val.val
    have h2 := congrArg (· * (g.val⁻¹ : carayolAdelicUnits D E).val) h1
    rw [smul_mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one] at h2
    simpa using congrArg QuaternionAlgebra.re h2
  obtain ⟨e0, he0⟩ := exists_hilbert90_finAdele u hu_norm
  let x : carayolAdelicUnits D E :=
    Units.map (carayolCMInclAdelic D E).toMonoidHom e0 * g.val
  have hσ_x : σB x.val = x.val := by
    have hx_val : x.val = e0.val • g.val.val := by
      change (⟨e0.val, 0, 0, 0⟩ : carayolAdelicAlg D E) * g.val.val = e0.val • g.val.val
      rcases g.val.val with ⟨_, _, _, _⟩; ext <;> simp [smul_eq_mul]
    rw [hx_val, hσ_smul, hσ_g, smul_smul, he0, mul_right_comm u⁻¹.val e0.val u.val,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hσ_xinv : σB (x⁻¹ : carayolAdelicUnits D E).val = (x⁻¹ : carayolAdelicUnits D E).val := by
    have hmul : x.val * (x⁻¹ : carayolAdelicUnits D E).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 := congrArg σB hmul
    rw [map_mul, map_one, hσ_x] at h1
    have h2 := congrArg ((x⁻¹ : carayolAdelicUnits D E).val * ·) (h1.trans hmul.symm)
    simpa [← mul_assoc, ← Units.val_mul] using h2
  have hζ_ne : sqrtNegDGen F d ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr hd : (d : E) ≠ 0)
      (neg_eq_zero.mp (by simpa [h] using (sqrtNegDGen_sq F d).symm))
  have hlin : LinearIndependent F ![1, sqrtNegDGen F d] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have h0 : algebraMap F E (c 0) + algebraMap F E (c 1) * sqrtNegDGen F d = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
    have h0s := congrArg star h0
    rw [star_add, star_mul', star_zero, cmCompositum_star_algebraMap, cmCompositum_star_algebraMap,
      cmCompositum_star_sqrtNegDGen] at h0s
    have h2c1 : (2 : E) * (algebraMap F E (c 1) * sqrtNegDGen F d) = 0 := by linear_combination h0 - h0s
    have hc1E : algebraMap F E (c 1) = 0 := by
      rcases mul_eq_zero.mp h2c1 with h2 | hmul
      · norm_num at h2
      · exact (mul_eq_zero.mp hmul).resolve_right hζ_ne
    have hc1 : c 1 = 0 := (algebraMap F E).injective (by simpa using hc1E)
    have hc0 : c 0 = 0 := (algebraMap F E).injective (by simpa [hc1] using h0)
    intro i; fin_cases i <;> assumption
  let bF : Module.Basis (Fin 2) F E := Module.Basis.mk hlin
    (hlin.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, cmCompositum_finrank_eq_two F hd])).ge
  have lift_coord {z : New.𝔸f E} (hz : star z = z) : z ∈ (New.finAdeleIncl F E).range := by
    obtain ⟨a, ha⟩ := (New.isHomeomorph_adeleCombination bF).surjective z
    have hcomb (y : Fin 2 → New.𝔸f F) : New.adeleCombination bF y =
        New.finAdeleIncl F E (y 0) + New.finAdeleIncl F E (y 1) * (sqrtNegDGen F d : New.𝔸f E) := by
      simp [New.adeleCombination, Fintype.linearCombination_apply, Fin.sum_univ_two, Algebra.smul_def, bF]
      rfl
    have ha' := hcomb a ▸ ha
    have has := congrArg star ha'
    have hstar_incl (r : New.𝔸f F) : star (New.finAdeleIncl F E r) = New.finAdeleIncl F E r := by
      rw [New.star_eq_adeleMap, New.adeleMap_adeleMap]
      exact congrArg (fun φ : F →+* E ↦ New.adeleMap φ r)
        (RingHom.ext (cmCompositum_star_algebraMap F d))
    rw [star_add, star_mul', hstar_incl, hstar_incl, New.star_algebraMap_finAdele,
      cmCompositum_star_sqrtNegDGen, map_neg, hz] at has
    have hsub : 2 * (New.finAdeleIncl F E (a 1) * (sqrtNegDGen F d : New.𝔸f E)) = 0 := by
      linear_combination ha' - has
    have hu2 : IsUnit (2 : New.𝔸f E) := New.isUnit_natCast_finAdele two_ne_zero
    have huζ : IsUnit (sqrtNegDGen F d : New.𝔸f E) := (Ne.isUnit hζ_ne).map (algebraMap E (New.𝔸f E))
    have h1 : New.finAdeleIncl F E (a 1) = 0 :=
      huζ.mul_left_eq_zero.mp (hu2.mul_right_eq_zero.mp hsub)
    exact ⟨a 0, by rw [← ha', h1, zero_mul, add_zero]⟩
  have lift_quat {y : carayolAdelicAlg D E} (hy : σB y = y) :
      ∃ q : D.AdelicRing, carayolQuatInclRing D E q = y := by
    obtain ⟨q0, hq0⟩ := lift_coord (congrArg QuaternionAlgebra.re hy)
    obtain ⟨q1, hq1⟩ := lift_coord (congrArg QuaternionAlgebra.imI hy)
    obtain ⟨q2, hq2⟩ := lift_coord (congrArg QuaternionAlgebra.imJ hy)
    obtain ⟨q3, hq3⟩ := lift_coord (congrArg QuaternionAlgebra.imK hy)
    exact ⟨⟨q0, q1, q2, q3⟩, QuaternionAlgebra.ext hq0 hq1 hq2 hq3⟩
  obtain ⟨d0, hd0⟩ := lift_quat hσ_x
  obtain ⟨d1, hd1⟩ := lift_quat hσ_xinv
  have hinj : Function.Injective (carayolQuatInclRing D E) := fun a b hab ↦
    QuaternionAlgebra.ext
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.re hab))
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.imI hab))
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.imJ hab))
      (New.adeleMap_injective (algebraMap F E) (congrArg QuaternionAlgebra.imK hab))
  let d_f : D.QuatAdelic := ⟨d0, d1,
    hinj (by rw [map_mul, map_one, hd0, hd1, ← Units.val_mul, mul_inv_cancel, Units.val_one]),
    hinj (by rw [map_mul, map_one, hd0, hd1, ← Units.val_mul, inv_mul_cancel, Units.val_one])⟩
  refine ⟨e0⁻¹, d_f, Units.ext ?_⟩
  have hd_eq : carayolQuatInclAdelic D E d_f = x := Units.ext hd0
  rw [hd_eq]
  change g.val.val = (Units.map (carayolCMInclAdelic D E).toMonoidHom e0⁻¹ *
    (Units.map (carayolCMInclAdelic D E).toMonoidHom e0 * g.val)).val
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

end Lib.HilbertGalois.Carayol
