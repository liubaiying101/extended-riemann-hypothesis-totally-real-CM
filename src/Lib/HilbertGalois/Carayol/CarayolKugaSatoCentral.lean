module

public import Lib.HilbertGalois.Carayol.CarayolCMOrder
public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Lib.HilbertGalois.Carayol.CarayolUnitAlpha
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Lemma

/-!
# Split Roots and Central Similitude Scalars `carayolCentralScalar`

Constructs:
1. `exists_carayol_split_root_at_place`: picks `b : ℤ` at any split place `w ∣ p`
   (`New.chiK d p = 1`) with `p ∣ (β - b)(star β - b)`, `IsCoprime (β - b) (star β - b)`,
   and `β - b ∈ w.asIdeal`.
2. `carayolCentralScalar`: the central element `c_w ∈ Z(G'(𝔸_f))` placing `p ^ f` on
   `carayolStarHalfPlaces p b = {w' ∣ p | star β - b ∈ w'}` and `1` elsewhere; proved
   central, exact scale `p ^ f`, and explicitly evaluated at every finite place `w'`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CentralScalar

/-- Given `w ∣ p` with `New.chiK d p = 1`, yields `b : ℤ` with `p ∣ (β - b)(star β - b)`,
`IsCoprime (β - b) (star β - b)`, and `β - b ∈ w.asIdeal`. -/
theorem exists_carayol_split_root_at_place {d p : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) (hchi : New.chiK d p = 1)
    {w : New.FinPlace (cmCompositum F d)} (hw : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal) :
    ∃ b : ℤ,
      ((p : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))) ∧
      IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) ∧
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) ∈ w.asIdeal := by
  let E := cmCompositum F d; let β := carayolHalfInt F d
  obtain ⟨b₀, hdvd₀, hcop₀⟩ := exists_carayol_split_root_at_prime (F := F) (d := d) hp hchi
  by_cases hmem : β - (b₀ : 𝓞 E) ∈ w.asIdeal
  · exact ⟨b₀, hdvd₀, hcop₀, hmem⟩
  · have hmul : (β - (b₀ : 𝓞 E)) * (star β - (b₀ : 𝓞 E)) ∈ w.asIdeal := by
      obtain ⟨k, hk⟩ := hdvd₀; rw [hk]; exact w.asIdeal.mul_mem_right k hw
    have hstar_mem : star β - (b₀ : 𝓞 E) ∈ w.asIdeal :=
      (w.isPrime.mem_or_mem hmul).resolve_left hmem
    have h1 : β - ((1 - b₀ : ℤ) : 𝓞 E) = -(star β - (b₀ : 𝓞 E)) := by
      rw [carayolHalfInt_star d]; push_cast; ring
    have h2 : star β - ((1 - b₀ : ℤ) : 𝓞 E) = -(β - (b₀ : 𝓞 E)) := by
      rw [carayolHalfInt_star d]; push_cast; ring
    refine ⟨1 - b₀, ?_, ?_, ?_⟩
    · rw [h1, h2, neg_mul_neg, mul_comm]; exact hdvd₀
    · rw [h1, h2]; exact (hcop₀.symm.neg_left).neg_right
    · rw [h1]; exact w.asIdeal.neg_mem hstar_mem

/-- The finite set of places `w' ∣ p` lying on the `star`-side of `w` (`star β - b ∈ w'`). -/
def carayolStarHalfPlaces {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (p : ℕ) (b : ℤ) : Set (New.FinPlace (cmCompositum F d)) :=
  {w' | (p : 𝓞 (cmCompositum F d)) ∈ w'.asIdeal ∧
    (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) ∈ w'.asIdeal}

omit [NumberField.IsTotallyReal F] in
lemma carayolStarHalfPlaces_finite {d p : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (hp : p.Prime) (b : ℤ) : (carayolStarHalfPlaces (F := F) (d := d) p b).Finite := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (New.finite_natCast_mem (K := cmCompositum F d) p).subset fun _ h ↦ h.1

/-- Raw finite idele of `E_d` equal to `q_nat` on `carayolStarHalfPlaces p b` and `1` elsewhere. -/
def carayolCentralIdele {d p : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (hp : p.Prime) (b : ℤ) (q_nat : ℕ) (hq : 0 < q_nat) :
    (New.𝔸f (cmCompositum F d))ˣ :=
  let E := cmCompositum F d
  let S := carayolStarHalfPlaces (F := F) (d := d) p b
  have hfin : S.Finite := carayolStarHalfPlaces_finite hp b
  have hq0 : ∀ w' : New.FinPlace E, (q_nat : New.LocField w') ≠ 0 :=
    fun _ ↦ Nat.cast_ne_zero.mpr hq.ne'
  let f : ∀ w' : New.FinPlace E, New.LocField w' :=
    fun w' ↦ if w' ∈ S then (q_nat : New.LocField w') else 1
  let finv : ∀ w' : New.FinPlace E, New.LocField w' :=
    fun w' ↦ if w' ∈ S then (q_nat : New.LocField w')⁻¹ else 1
  have hf : ∀ᶠ w' in Filter.cofinite, f w' ∈ New.LocInt w' :=
    Filter.eventually_cofinite.mpr (hfin.subset fun w' hw' ↦ by
      by_contra hnot; exact hw' (by simp [f, hnot]))
  have hfinv : ∀ᶠ w' in Filter.cofinite, finv w' ∈ New.LocInt w' :=
    Filter.eventually_cofinite.mpr (hfin.subset fun w' hw' ↦ by
      by_contra hnot; exact hw' (by simp [finv, hnot]))
  { val := ⟨f, hf⟩
    inv := ⟨finv, hfinv⟩
    val_inv := by
      ext1 w'; change f w' * finv w' = 1
      by_cases h : w' ∈ S <;> simp [f, finv, h, mul_inv_cancel₀ (hq0 w')]
    inv_val := by
      ext1 w'; change finv w' * f w' = 1
      by_cases h : w' ∈ S <;> simp [f, finv, h, inv_mul_cancel₀ (hq0 w')] }

omit [NumberField.IsTotallyReal F] in
lemma carayolCentralIdele_apply {d p : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (hp : p.Prime) (b : ℤ) (q_nat : ℕ) (hq : 0 < q_nat) (w' : New.FinPlace (cmCompositum F d)) :
    (carayolCentralIdele (F := F) (d := d) hp b q_nat hq).val w' =
      if w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b then (q_nat : New.LocField w') else 1 :=
  rfl

lemma carayolCentralIdele_mul_star {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))) :
    let q_nat := p ^ f
    have hq : 0 < q_nat := pow_pos hp.pos f
    let a := carayolCentralIdele (F := F) (d := d) hp b q_nat hq
    ∃ ε : (New.Ô ℚ)ˣ,
      a.val * star a.val =
        New.finAdeleIncl ℚ (cmCompositum F d) ((q_nat : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ)) := by
  intro q_nat hq a
  let E := cmCompositum F d
  let S := carayolStarHalfPlaces (F := F) (d := d) p b
  have hq0Q : ∀ v : New.FinPlace ℚ, (q_nat : New.LocField v) ≠ 0 :=
    fun _ ↦ Nat.cast_ne_zero.mpr hq.ne'
  have hv_q_one {v : New.FinPlace ℚ} (hnot : (p : 𝓞 ℚ) ∉ v.asIdeal) :
      Valued.v (q_nat : New.LocField v) = 1 := by
    have hp1 : Valued.v (p : New.LocField v) = 1 := by
      simpa using New.v_algebraMap_eq_one (w := v) hnot
    simp [q_nat, map_pow, hp1]
  let εf : ∀ v : New.FinPlace ℚ, New.LocField v :=
    fun v ↦ if (p : 𝓞 ℚ) ∈ v.asIdeal then 1 else (q_nat : New.LocField v)⁻¹
  let εfinv : ∀ v : New.FinPlace ℚ, New.LocField v :=
    fun v ↦ if (p : 𝓞 ℚ) ∈ v.asIdeal then 1 else (q_nat : New.LocField v)
  have hε_int : ∀ v : New.FinPlace ℚ, Valued.v (εf v) ≤ 1 := fun v ↦ by
    by_cases hv : (p : 𝓞 ℚ) ∈ v.asIdeal
    · simp [εf, hv]
    · simp [εf, hv, hv_q_one hv]
  have hεinv_int : ∀ v : New.FinPlace ℚ, Valued.v (εfinv v) ≤ 1 := fun v ↦ by
    by_cases hv : (p : 𝓞 ℚ) ∈ v.asIdeal
    · simp [εfinv, hv]
    · simp [εfinv, hv, hv_q_one hv]
  let ε_val : New.Ô ℚ := ⟨⟨εf, Filter.Eventually.of_forall fun v ↦ New.mem_LocInt.mpr (hε_int v)⟩,
    New.mem_Ô.mpr hε_int⟩
  let ε_inv : New.Ô ℚ := ⟨⟨εfinv, Filter.Eventually.of_forall fun v ↦ New.mem_LocInt.mpr (hεinv_int v)⟩,
    New.mem_Ô.mpr hεinv_int⟩
  let ε : (New.Ô ℚ)ˣ :=
    ⟨ε_val, ε_inv,
      Subtype.ext (by ext1 v; change εf v * εfinv v = 1; by_cases h : (p : 𝓞 ℚ) ∈ v.asIdeal <;>
        simp [εf, εfinv, h, inv_mul_cancel₀ (hq0Q v)]),
      Subtype.ext (by ext1 v; change εfinv v * εf v = 1; by_cases h : (p : 𝓞 ℚ) ∈ v.asIdeal <;>
        simp [εf, εfinv, h, mul_inv_cancel₀ (hq0Q v)])⟩
  refine ⟨ε, ?_⟩
  ext1 w'
  change a.val w' * (star a.val) w' =
    New.evalAt w' (New.finAdeleIncl ℚ E ((q_nat : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ)))
  rw [map_mul, map_natCast]
  change a.val w' * (star a.val) w' =
    (q_nat : New.LocField w') * New.evalAt w' (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))
  rw [New.evalAt_apply, New.adeleMap_apply (algebraMap ℚ E) rfl]
  have hstar_apply : (star a.val) w' = New.conjLoc (star_star w') (a.val (star w')) := rfl
  rw [hstar_apply, carayolCentralIdele_apply, carayolCentralIdele_apply]
  let wE : New.FinPlace E := w'
  have hp_iff : (p : 𝓞 ℚ) ∈ (wE.below ℚ).asIdeal ↔ (p : 𝓞 E) ∈ wE.asIdeal := by
    simp [New.FinPlace.mem_comap]
  have hε_w' : (ε.val : New.𝔸f ℚ) (wE.below ℚ) =
      if (p : 𝓞 E) ∈ wE.asIdeal then 1 else (q_nat : New.LocField (wE.below ℚ))⁻¹ := by
    change εf (wE.below ℚ) = _; simp [εf, hp_iff]
  change (if wE ∈ S then (q_nat : New.LocField wE) else 1) *
      New.conjLoc (star_star wE) (if star wE ∈ S then (q_nat : New.LocField (star wE)) else 1) =
    (q_nat : New.LocField wE) * New.locMap (algebraMap ℚ E) rfl ((ε.val : New.𝔸f ℚ) (wE.below ℚ))
  rw [hε_w']
  by_cases hpw' : (p : 𝓞 E) ∈ wE.asIdeal
  · rw [ite_eq_left hpw', map_one, mul_one]
    have hsw' : (p : 𝓞 E) ∈ (star wE).asIdeal := by
      rw [New.mem_star_place]; simpa using hpw'
    have hxor := (split_place_star_ne_and_xor hdvd hcop hpw').2
    by_cases hS : wE ∈ S
    · have hS_not : star wE ∉ S := fun h2 ↦ by
        have h1 : carayolHalfInt F d - (b : 𝓞 E) ∈ (star wE).asIdeal := by
          rw [New.mem_star_place]; simpa [star_sub] using hS.2
        have h2' : carayolHalfInt F d - (b : 𝓞 E) ∈ wE.asIdeal := by
          rw [← star_star wE, New.mem_star_place]; simpa [star_sub] using h2.2
        exact (hxor.mp h2') h1
      simp [hS, hS_not]
    · have hS_star : star wE ∈ S := by
        refine ⟨hsw', ?_⟩
        rw [New.mem_star_place]; simp only [star_sub, star_star, star_intCast]
        have hmul : (carayolHalfInt F d - (b : 𝓞 E)) * (star (carayolHalfInt F d) - (b : 𝓞 E)) ∈ wE.asIdeal := by
          obtain ⟨k, hk⟩ := hdvd; rw [hk]; exact wE.asIdeal.mul_mem_right k hpw'
        exact (wE.isPrime.mem_or_mem hmul).resolve_right (fun h2 ↦ hS ⟨hpw', h2⟩)
      simp [hS, hS_star]
  · have hS1 : wE ∉ S := fun h ↦ hpw' h.1
    have hS2 : star wE ∉ S := fun h ↦ hpw' (by simpa [New.mem_star_place] using h.1)
    simp only [hS1, hS2, hpw', ↓reduceIte, map_one, mul_one, map_inv₀, map_natCast]
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')).symm

/-- Central similitude scalar `c_w ∈ Z(G'(𝔸_f))` with scale `p ^ f = w.q`, `= w.q` on `star`-side
places over `p`, and `= 1` elsewhere (including `w`). -/
def carayolCentralScalar (D : QuatAlg F) {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))) :
    carayolSimilAdelic D d :=
  let E := cmCompositum F d
  let a := carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)
  let u : carayolAdelicUnits D E := Units.map (carayolCMInclAdelic D E).toMonoidHom a
  ⟨u, by
    obtain ⟨ε, hε⟩ := carayolCentralIdele_mul_star (F := F) (d := d) (f := f) hp hdvd hcop
    refine ⟨((p ^ f : ℕ) : ℚ), ε, Nat.cast_pos.mpr (pow_pos hp.pos f), ?_⟩
    have hst : carayolStarAdelic u.val = carayolCMInclAdelic D E (star a.val) := by
      ext <;> simp [u, carayolCMInclAdelic, carayolStarAdelic]
    change carayolCMInclAdelic D E a.val * carayolStarAdelic u.val = _
    rw [hst, ← map_mul, hε]
    congr 2; rw [map_natCast]⟩

lemma carayolCentralScalar_scale (D : QuatAlg F) {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))) :
    carayolSimilScaleVal (carayolCentralScalar D (f := f) hp hdvd hcop) = ((p ^ f : ℕ) : ℚ) := by
  let E := cmCompositum F d
  let c := carayolCentralScalar D (f := f) hp hdvd hcop
  have h₁ := c.property.choose_spec.choose_spec.2
  obtain ⟨ε, hε⟩ := carayolCentralIdele_mul_star (F := F) (d := d) (f := f) hp hdvd hcop
  have h₂ : c.val.val * carayolStarAdelic c.val.val =
      carayolCMInclAdelic D E
        (New.finAdeleIncl ℚ E ((((p ^ f : ℕ) : ℚ) : New.𝔸f ℚ) * (ε.val : New.𝔸f ℚ))) := by
    have hst : carayolStarAdelic c.val.val =
        carayolCMInclAdelic D E (star (carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)).val) := by
      ext <;> simp [c, carayolCentralScalar, carayolCMInclAdelic, carayolStarAdelic]
    change carayolCMInclAdelic D E _ * carayolStarAdelic c.val.val = _
    rw [hst, ← map_mul, hε]; congr 2; rw [map_natCast]
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos c) (Nat.cast_pos.mpr (pow_pos hp.pos f))
    (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))

lemma carayolCentralScalar_comm (D : QuatAlg F) {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (g : carayolSimilAdelic D d) :
    g * carayolCentralScalar D (f := f) hp hdvd hcop =
      carayolCentralScalar D (f := f) hp hdvd hcop * g := by
  refine Subtype.ext (Units.ext ?_)
  rcases g.val.val with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [carayolCentralScalar, carayolCMInclAdelic] <;> ring

lemma carayolCentralScalar_evalAtE (D : QuatAlg F) {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w' : New.FinPlace (cmCompositum F d)) :
    carayolEvalAtE D (cmCompositum F d) w' (carayolCentralScalar D (f := f) hp hdvd hcop).val.val =
      if w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b then
        algebraMap (New.LocField w') _ ((p ^ f : ℕ) : New.LocField w')
      else 1 := by
  by_cases h : w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b
  · simp only [h, ↓reduceIte]
    refine QuaternionAlgebra.ext ?_ (map_zero _) (map_zero _) (map_zero _)
    change (carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)).val w' = _
    rw [carayolCentralIdele_apply]; simp [h, Algebra.algebraMap_eq_smul_one]
  · simp only [h, ↓reduceIte]
    refine QuaternionAlgebra.ext ?_ (map_zero _) (map_zero _) (map_zero _)
    change (carayolCentralIdele (F := F) (d := d) hp b (p ^ f) (pow_pos hp.pos f)).val w' = 1
    rw [carayolCentralIdele_apply]; simp [h]

end CentralScalar

end Lib.HilbertGalois.Carayol
