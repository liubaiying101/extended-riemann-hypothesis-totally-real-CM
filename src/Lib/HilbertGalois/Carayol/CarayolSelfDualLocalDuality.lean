module

public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Lib.Adelic.Adeles.LocalFactors
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local Pontryagin duality, openness & commensurability of `carayolSelfDualAdelicLat`

Proves openness/compactness and exact Pontryagin biduality of `carayolLocalDual 𝒪 d α w` inside
`B_w`, and deduces `isOpen_and_commensurable_carayolSelfDual`.
-/

@[expose] public section
noncomputable section
open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LocalPontryagin

private lemma card_le_of_inj_addChar {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (φ : ι → AddChar G ℂ) (hφ : Function.Injective φ) : Fintype.card ι ≤ Fintype.card G := by
  classical
  have hlin : LinearIndependent ℂ (fun i : ι ↦ (φ i : G → ℂ)) := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have hsum : ∑ g : G, (∑ i : ι, c i * φ i g) * (φ j (-g)) = 0 := Finset.sum_eq_zero fun g _ ↦
      (by have hg := congrFun hc g; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hg; rw [hg, zero_mul])
    have hcalc : ∑ g : G, (∑ i : ι, c i * φ i g) * (φ j (-g)) = c j * (Fintype.card G : ℂ) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      have hterm (i : ι) : ∑ g : G, c i * φ i g * φ j (-g) = c i * (if i = j then (Fintype.card G : ℂ) else 0) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        rw [show (fun g : G ↦ φ i g * φ j (-g)) = ⇑(φ i - φ j) from funext fun g ↦
          (by rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply', AddChar.map_neg_eq_inv]), AddChar.sum_eq_ite]
        simp [sub_eq_zero, hφ.eq_iff]
      simp_rw [hterm]; simp
    exact (mul_eq_zero.mp (hcalc.symm.trans hsum)).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [Module.finrank_pi] using hlin.fintype_card_le_finrank

private lemma exists_addChar_ne_one {G : Type*} [AddCommGroup G] [Finite G] {a : G} (ha : a ≠ 0) : ∃ χ : AddChar G ℂ, χ a ≠ 1 := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have ha0 : e a ≠ 0 := fun h0 ↦ ha (e.injective (h0.trans (map_zero e).symm))
  obtain ⟨i, hi⟩ : ∃ i : ι, (e a) i ≠ 0 := (by by_contra! hall; exact ha0 (DFunLike.ext _ _ hall))
  have : NeZero (n i) := ⟨(by have := hn i; omega)⟩
  let toC : AddChar UnitAddCircle ℂ := ⟨fun x ↦ (AddCircle.toCircle x : ℂ), (by simp [AddCircle.toCircle_zero]), fun x y ↦ (by rw [AddCircle.toCircle_add, Circle.coe_mul])⟩
  let proj : DirectSum ι (fun j ↦ ZMod (n j)) →+ ZMod (n i) := ⟨⟨fun v ↦ v i, rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨toC.compAddMonoidHom ((ZMod.toAddCircle (N := n i)).comp (proj.comp e.toAddMonoidHom)), fun h1 ↦ hi ?_⟩
  have hval : AddCircle.toCircle (ZMod.toAddCircle ((e a) i)) = 1 := Subtype.ext h1
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((e a) i); rw [← hk, ZMod.toAddCircle_intCast, AddCircle.toCircle_apply_mk, Circle.exp_eq_one] at hval
  obtain ⟨m, hm⟩ := hval
  have hkm : (k : ℝ) = (m : ℝ) * (n i : ℝ) := (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne (n i)) : (n i : ℝ) ≠ 0)).mp
    (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by simpa [div_one, mul_comm (m : ℝ)] using hm))
  have hkz : k = m * (n i : ℤ) := (by exact_mod_cast hkm)
  rw [← hk, hkz, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]

private lemma finite_addSubgroup_bidual_mem {A B : Type*} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B]
    (p : A → B → Circle) (hp_l : ∀ a₁ a₂ b, p (a₁ + a₂) b = p a₁ b * p a₂ b) (hp_r : ∀ a b₁ b₂, p a (b₁ + b₂) = p a b₁ * p a b₂)
    (hnd_l : ∀ a, (∀ b, p a b = 1) → a = 0) (hnd_r : ∀ b, (∀ a, p a b = 1) → b = 0)
    (H : AddSubgroup A) {a : A} (ha : ∀ b : B, (∀ h ∈ H, p h b = 1) → p a b = 1) : a ∈ H := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  let mkL (a₀ : A) : AddChar B ℂ := ⟨fun b ↦ (p a₀ b : ℂ), (by rw [show p a₀ 0 = 1 by simpa using (hp_r a₀ 0 0).symm, Circle.coe_one]), fun b₁ b₂ ↦ (by simp [hp_r])⟩
  let mkR (b₀ : B) : AddChar A ℂ := ⟨fun a₀ ↦ (p a₀ b₀ : ℂ), (by rw [show p 0 b₀ = 1 by simpa using (hp_l 0 0 b₀).symm, Circle.coe_one]), fun a₁ a₂ ↦ (by simp [hp_l])⟩
  have hL_inj : Function.Injective mkL := fun a₁ a₂ h ↦ (by rw [← sub_eq_zero]; refine hnd_l _ fun b ↦ ?_; have h2 : p a₁ b = p a₂ b := Subtype.ext (DFunLike.congr_fun h b); rw [eq_mul_inv_of_mul_eq (by rw [← hp_l, sub_add_cancel] : p (a₁ - a₂) b * p a₂ b = p a₁ b), h2, mul_inv_cancel])
  have hR_inj : Function.Injective mkR := fun b₁ b₂ h ↦ (by rw [← sub_eq_zero]; refine hnd_r _ fun a₀ ↦ ?_; have h2 : p a₀ b₁ = p a₀ b₂ := Subtype.ext (DFunLike.congr_fun h a₀); rw [eq_mul_inv_of_mul_eq (by rw [← hp_r, sub_add_cancel] : p a₀ (b₁ - b₂) * p a₀ b₂ = p a₀ b₁), h2, mul_inv_cancel])
  have hcard_eq : Fintype.card B = Fintype.card A := le_antisymm (card_le_of_inj_addChar mkR hR_inj) (card_le_of_inj_addChar mkL hL_inj)
  have hR_surj : Function.Surjective mkR := fun χ ↦ by
    by_contra hnot; let ψ : Option B → AddChar A ℂ := Option.elim' χ mkR
    have hψ : Function.Injective ψ := (by rintro (_ | b₁) (_ | b₂) h; exact rfl; exact absurd ⟨b₂, h.symm⟩ hnot; exact absurd ⟨b₁, h⟩ hnot; exact congrArg some (hR_inj h))
    have hle := card_le_of_inj_addChar ψ hψ; rw [Fintype.card_option, hcard_eq] at hle; omega
  by_contra haH; obtain ⟨χ, hχ⟩ := exists_addChar_ne_one (mt (QuotientAddGroup.eq_zero_iff a).mp haH)
  obtain ⟨b, hb⟩ := hR_surj (χ.compAddMonoidHom (QuotientAddGroup.mk' H))
  have hbH : ∀ h ∈ H, p h b = 1 := fun h hh ↦ Subtype.ext <| (DFunLike.congr_fun hb h).trans (by simp [(QuotientAddGroup.eq_zero_iff h).mpr hh])
  exact hχ ((DFunLike.congr_fun hb a).symm.trans (by change (p a b : ℂ) = 1; rw [ha b hbH, Circle.coe_one]))

private def locPair {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (a b : Fin 4 → New.LocField u) : Circle :=
  ∏ i : Fin 4, New.ψf E (New.singleAdele u (a i * b i))

private lemma locPair_add_left {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (a₁ a₂ b : Fin 4 → New.LocField u) :
    locPair u (a₁ + a₂) b = locPair u a₁ b * locPair u a₂ b := by simp only [locPair, Pi.add_apply, add_mul, map_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private lemma locPair_add_right {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (a b₁ b₂ : Fin 4 → New.LocField u) :
    locPair u a (b₁ + b₂) = locPair u a b₁ * locPair u a b₂ := by simp only [locPair, Pi.add_apply, mul_add, map_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

private def locDual {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (L : AddSubgroup (Fin 4 → New.LocField u)) : AddSubgroup (Fin 4 → New.LocField u) :=
  { carrier := {b | ∀ a ∈ L, locPair u a b = 1}, zero_mem' := fun a _ ↦ (by simp [locPair]), add_mem' := fun hb₁ hb₂ a ha ↦ (by rw [locPair_add_right, hb₁ a ha, hb₂ a ha, mul_one]),
    neg_mem' := fun {b} hb a ha ↦ (by have hz := locPair_add_right u a (-b) b; rw [neg_add_cancel, show locPair u a 0 = 1 by simp [locPair], hb a ha, mul_one] at hz; exact hz.symm) }

private def locBox {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (c : (New.LocField u)ˣ) : AddSubgroup (Fin 4 → New.LocField u) :=
  { carrier := {x | ∀ i : Fin 4, Valued.v (x i) ≤ Valued.v c.val}, zero_mem' := fun i ↦ (by simp),
    add_mem' := fun ha hb i ↦ (Valued.v.map_add _ _).trans (max_le (ha i) (hb i)), neg_mem' := fun ha i ↦ (by simpa using ha i) }

private lemma v_inv_mul_le_one_iff {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E)
    (c : (New.LocField u)ˣ) (x : New.LocField u) : Valued.v (c⁻¹.val * x) ≤ 1 ↔ Valued.v x ≤ Valued.v c.val := by
  have hc0 : Valued.v c.val ≠ 0 := mt (Valuation.zero_iff Valued.v).mp c.ne_zero; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · exact (by rw [← map_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] : Valued.v x = Valued.v c.val * Valued.v (c⁻¹.val * x)).trans_le ((mul_le_mul_of_nonneg_left hx zero_le).trans_eq (mul_one _))
  · exact (by simp : Valued.v (c⁻¹.val * x) = (Valued.v c.val)⁻¹ * Valued.v x).trans_le ((mul_le_mul_of_nonneg_left hx zero_le).trans_eq (inv_mul_cancel₀ hc0))

private lemma locBox_isOpen_isCompact {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (c : (New.LocField u)ˣ) :
    IsOpen (locBox u c : Set (Fin 4 → New.LocField u)) ∧ IsCompact (locBox u c : Set (Fin 4 → New.LocField u)) := by
  let h : (Fin 4 → New.LocField u) ≃ₜ (Fin 4 → New.LocField u) :=
    ⟨⟨fun x i ↦ c⁻¹.val * x i, fun x i ↦ c.val * x i, fun _ ↦ funext fun _ ↦ (by simp), fun _ ↦ funext fun _ ↦ (by simp)⟩,
      continuous_pi fun i ↦ continuous_const.mul (continuous_apply i), continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)⟩
  have hpre : (locBox u c : Set (Fin 4 → New.LocField u)) = h ⁻¹' Set.pi Set.univ (fun _ : Fin 4 ↦ (New.LocInt u : Set (New.LocField u))) := (by
    ext x; simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, New.mem_LocInt]; exact forall_congr' fun i ↦ (v_inv_mul_le_one_iff u c (x i)).symm)
  exact hpre ▸ ⟨(isOpen_set_pi Set.finite_univ fun _ _ ↦ Valued.isOpen_integer (New.LocField u)).preimage h.continuous, h.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ New.isCompact_LocInt u)⟩

private lemma exists_traceDual_locUnit {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) :
    ∃ tu : (New.LocField u)ˣ, ∀ c : New.LocField u, (∀ r ∈ New.LocInt u, New.ψf E (New.singleAdele u (r * c)) = 1) ↔ Valued.v (c * tu.val) ≤ 1 := by
  obtain ⟨t, _, ht⟩ := New.exists_idele_generator_traceDual E
  refine ⟨Units.mk0 (t.val u) (New.idele_inv_apply_and_ne_zero u t).2, fun c ↦ ?_⟩
  change _ ↔ Valued.v (c * t.val u) ≤ 1; rw [← New.mul_singleAdele_mem_Ô u t.val c, ← ht (New.singleAdele u c)]
  refine ⟨fun h a ha ↦ ?_, fun h r hr ↦ ?_⟩
  · have ha_eq : a * New.singleAdele u c = New.singleAdele u (a u * c) := by ext v; cases eq_or_ne v u with | inl hv => subst hv; simp | inr hv => simp [hv]
    exact ha_eq ▸ h (a u) (New.mem_Ô.mp ha u)
  · have hr_mem : New.singleAdele u r ∈ New.Ô E := New.mem_Ô.mpr fun v ↦ by cases eq_or_ne v u with | inl hv => subst hv; simpa using New.mem_LocInt.mp hr | inr hv => simp [hv]
    simpa [map_mul] using h (New.singleAdele u r) hr_mem

private lemma locDual_locBox {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (tu : (New.LocField u)ˣ)
    (htu : ∀ c : New.LocField u, (∀ r ∈ New.LocInt u, New.ψf E (New.singleAdele u (r * c)) = 1) ↔ Valued.v (c * tu.val) ≤ 1)
    (c : (New.LocField u)ˣ) : locDual u (locBox u c) = locBox u (c * tu)⁻¹ := by
  ext b
  have hmem : b ∈ locDual u (locBox u c) ↔ ∀ i : Fin 4, ∀ r ∈ New.LocInt u, New.ψf E (New.singleAdele u (r * (c.val * b i))) = 1 := by
    refine ⟨fun hb i r hr ↦ ?_, fun hb a ha ↦ Finset.prod_eq_one fun i _ ↦ ?_⟩
    · let a : Fin 4 → New.LocField u := Pi.single i (c.val * r)
      have ha : a ∈ locBox u c := fun j ↦ (by obtain rfl | hj := eq_or_ne j i <;> simp [a, *, map_mul, mul_le_of_le_one_right' (New.mem_LocInt.mp hr)])
      have hprod : locPair u a b = New.ψf E (New.singleAdele u (r * (c.val * b i))) := (by simp only [locPair, a]; rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [mul_assoc, mul_left_comm c.val r])
      exact hprod ▸ hb a ha
    · rw [show a i * b i = (c⁻¹.val * a i) * (c.val * b i) by rw [mul_assoc, mul_left_comm (a i), ← mul_assoc c⁻¹.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]]
      exact hb i _ (New.mem_LocInt.mpr ((v_inv_mul_le_one_iff u c (a i)).mpr (ha i)))
  rw [hmem]; refine forall_congr' fun i ↦ ?_; rw [htu (c.val * b i)]
  change Valued.v (c.val * b i * tu.val) ≤ 1 ↔ Valued.v (b i) ≤ Valued.v ((c * tu)⁻¹ : _).val
  rw [mul_right_comm, mul_comm c.val tu.val, ← Units.val_mul, mul_comm tu c, show (c * tu).val * b i = ((c * tu)⁻¹)⁻¹.val * b i by simp, v_inv_mul_le_one_iff]

private lemma locPlace_q_unit_v_lt_one {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) :
    ∃ qu : (New.LocField u)ˣ, (qu.val : New.LocField u) = (u.q : New.LocField u) ∧ Valued.v qu.val ≤ WithZero.exp (-1 : ℤ) := by
  have hq0 : (u.q : New.LocField u) ≠ 0 := Nat.cast_ne_zero.mpr u.q_ne_zero; let qu := Units.mk0 (u.q : New.LocField u) hq0
  have hv : Valued.v qu.val < 1 := (by rw [show (qu.val : New.LocField u) = algebraMap E (New.LocField u) ((u.q : 𝓞 E) : E) by simp [qu], New.v_algebraMap_eq_intValuation]; exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem u (u.q : 𝓞 E)).mpr (Ideal.absNorm_mem u.asIdeal))
  have hv_ne : Valued.v qu.val ≠ 0 := mt (Valuation.zero_iff Valued.v).mp hq0
  have hlog : (Valued.v qu.val).log < 0 := (by rw [← WithZero.exp_lt_exp, WithZero.exp_log hv_ne]; simpa using hv)
  exact ⟨qu, rfl, (by rw [← WithZero.exp_log hv_ne, WithZero.exp_le_exp]; exact Int.le_sub_one_of_lt hlog)⟩

private lemma withZero_exp_pow (m : ℤ) (k : ℕ) : (WithZero.exp m) ^ k = WithZero.exp ((k : ℤ) * m) := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, ih, ← WithZero.exp_add]; congr 1; push_cast; ring

private lemma locSubgroup_sandwich {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E)
    (L : AddSubgroup (Fin 4 → New.LocField u)) (hopen : IsOpen (L : Set (Fin 4 → New.LocField u)))
    (hcompact : IsCompact (L : Set (Fin 4 → New.LocField u))) : ∃ c₁ c₂ : (New.LocField u)ˣ, locBox u c₁ ≤ L ∧ L ≤ locBox u c₂ := by
  obtain ⟨qu, _, hqu_v⟩ := locPlace_q_unit_v_lt_one u
  have hpow_le {a b : ℕ} (hab : a ≤ b) : Valued.v (qu ^ b).val ≤ Valued.v (qu ^ a).val := (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow]; exact pow_le_pow_right_of_le_one' (hqu_v.trans (by simp)) hab)
  have hnhds : (L : Set (Fin 4 → New.LocField u)) ∈ nhds 0 := hopen.mem_nhds L.zero_mem; rw [nhds_pi, Filter.mem_pi'] at hnhds; obtain ⟨I, U, hU_nhds, hU_sub⟩ := hnhds
  let S (c : (New.LocField u)ˣ) : Set (New.LocField u) := {y | Valued.v y ≤ Valued.v c.val}
  have hS_oc (c : (New.LocField u)ˣ) : IsOpen (S c) ∧ IsCompact (S c) := by
    let h : New.LocField u ≃ₜ New.LocField u := ⟨⟨fun y ↦ c⁻¹.val * y, fun y ↦ c.val * y, fun _ ↦ (by simp), fun _ ↦ (by simp)⟩, continuous_const.mul continuous_id, continuous_const.mul continuous_id⟩
    have hpre : S c = h ⁻¹' (New.LocInt u : Set (New.LocField u)) := (by ext y; exact (v_inv_mul_le_one_iff u c y).symm)
    exact hpre ▸ ⟨(Valued.isOpen_integer (New.LocField u)).preimage h.continuous, h.isCompact_preimage.mpr (New.isCompact_LocInt u)⟩
  have hγ : ∀ i : Fin 4, ∃ k : ℕ, S (qu ^ k) ⊆ U i := fun i ↦ by
    have hint : (0 : New.LocField u) ∈ interior (U i) := mem_interior_iff_mem_nhds.mpr (hU_nhds i)
    have hcov : S 1 \ interior (U i) ⊆ ⋃ k : ℕ, (S (qu ^ k))ᶜ := fun y ⟨_, hyU⟩ ↦ by
      have hy_ne : Valued.v y ≠ 0 := mt (Valuation.zero_iff Valued.v).mp fun h0 ↦ hyU (h0 ▸ hint)
      refine Set.mem_iUnion.mpr ⟨(Valued.v y).log.natAbs + 1, ?_⟩; change ¬ Valued.v y ≤ Valued.v (qu ^ ((Valued.v y).log.natAbs + 1)).val; rw [not_le, Units.val_pow_eq_pow_val, map_pow]
      have h1 : WithZero.exp (-(((Valued.v y).log.natAbs + 1 : ℕ) : ℤ)) < WithZero.exp (Valued.v y).log := WithZero.exp_lt_exp.mpr (by omega)
      rw [WithZero.exp_log hy_ne] at h1; exact ((pow_le_pow_left' hqu_v _).trans_eq (by rw [withZero_exp_pow, mul_neg_one])).trans_lt h1
    obtain ⟨T, hT⟩ := ((hS_oc 1).2.of_isClosed_subset ((hS_oc 1).2.isClosed.sdiff isOpen_interior) Set.sdiff_subset).elim_finite_subcover (fun k ↦ (S (qu ^ k))ᶜ) (fun k ↦ (hS_oc (qu ^ k)).2.isClosed.isOpen_compl) hcov
    refine ⟨T.sup id, fun y hy ↦ interior_subset <| by_contra fun hyU ↦ ?_⟩
    have hy1 : Valued.v y ≤ Valued.v (1 : (New.LocField u)ˣ).val := le_trans hy (by rw [Units.val_one, map_one, Units.val_pow_eq_pow_val, map_pow]; exact pow_le_one' (hqu_v.trans (by simp)) _)
    obtain ⟨k, hkT, hyk⟩ := Set.mem_iUnion₂.mp (hT ⟨hy1, hyU⟩); exact hyk (le_trans hy (hpow_le (Finset.le_sup (f := id) hkT)))
  choose k₁ hk₁ using hγ
  have hbox₁ : locBox u (qu ^ Finset.univ.sup k₁) ≤ L := fun x hx ↦ hU_sub fun i _ ↦ hk₁ i (le_trans (hx i) (hpow_le (Finset.le_sup (f := k₁) (Finset.mem_univ i))))
  have hbdd : ∀ i : Fin 4, ∃ N : ℕ, ∀ x ∈ L, Valued.v (x i) ≤ WithZero.exp (N : ℤ) := fun i ↦ by
    let B : ℕ → Set (New.LocField u) := fun n ↦ {y | Valued.v y < WithZero.exp (n : ℤ)}
    have hcov : ((fun x : Fin 4 → New.LocField u ↦ x i) '' (L : Set _)) ⊆ ⋃ n : ℕ, B n := fun y _ ↦ by
      by_cases hy : y = 0; exact Set.mem_iUnion.mpr ⟨0, (by simp [B, hy])⟩
      have hy_ne : Valued.v y ≠ 0 := mt (Valuation.zero_iff Valued.v).mp hy
      have h1 : WithZero.exp (Valued.v y).log < WithZero.exp (((Valued.v y).log.natAbs + 1 : ℕ) : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
      rw [WithZero.exp_log hy_ne] at h1; exact Set.mem_iUnion.mpr ⟨(Valued.v y).log.natAbs + 1, h1⟩
    obtain ⟨T, hT⟩ := (hcompact.image (continuous_apply i)).elim_finite_subcover B (fun n ↦ New.isOpen_v_lt u _) hcov
    refine ⟨T.sup id, fun x hx ↦ ?_⟩; obtain ⟨n, hn, hxn⟩ := Set.mem_iUnion₂.mp (hT ⟨x, hx, rfl⟩); exact (le_of_lt hxn).trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Finset.le_sup hn)))
  choose k₂ hk₂ using hbdd; let K₂ : ℕ := Finset.univ.sup k₂
  have hbox₂ : L ≤ locBox u (qu⁻¹ ^ K₂) := fun x hx i ↦ by
    have hxi := (hk₂ i x hx).trans (WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ i))))
    have hinv : WithZero.exp (1 : ℤ) ≤ (Valued.v qu.val)⁻¹ := (by rw [show (1 : ℤ) = -(-1 : ℤ) by ring, WithZero.exp_neg]; exact (inv_le_inv₀ WithZero.exp_pos (pos_iff_ne_zero.mpr (mt (Valuation.zero_iff Valued.v).mp qu.ne_zero))).mpr hqu_v)
    refine hxi.trans ?_; rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_pow, map_inv₀]
    exact (by rw [withZero_exp_pow, mul_one] : WithZero.exp (K₂ : ℤ) = (WithZero.exp (1 : ℤ)) ^ K₂).trans_le (pow_le_pow_left' hinv K₂)
  exact ⟨qu ^ Finset.univ.sup k₁, qu⁻¹ ^ K₂, hbox₁, hbox₂⟩

private lemma locBox_nat_smul_subset {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E) (a b : (New.LocField u)ˣ) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ locBox u a, (M : ℤ) • x ∈ locBox u b := by
  obtain ⟨qu, hqu_val, hqu_v⟩ := locPlace_q_unit_v_lt_one u
  have hne : Valued.v (a.val / b.val) ≠ 0 := mt (Valuation.zero_iff Valued.v).mp (div_ne_zero a.ne_zero b.ne_zero)
  let m : ℤ := (Valued.v (a.val / b.val)).log; let k : ℕ := m.natAbs + 1
  refine ⟨u.q ^ k, pow_pos u.q_pos k, fun x hx i ↦ ?_⟩; change Valued.v (((u.q ^ k : ℕ) : ℤ) • x i) ≤ Valued.v b.val
  rw [zsmul_eq_mul, Int.cast_natCast, show ((u.q ^ k : ℕ) : New.LocField u) = qu.val ^ k by push_cast; rw [hqu_val], map_mul, map_pow]
  have hvk : (Valued.v qu.val) ^ k ≤ WithZero.exp (-(k : ℤ)) := (pow_le_pow_left' hqu_v k).trans_eq (by rw [withZero_exp_pow, mul_neg_one])
  have hdiv : Valued.v a.val ≤ WithZero.exp m * Valued.v b.val := (by rw [WithZero.exp_log hne, map_div₀, div_mul_cancel₀ _ (mt (Valuation.zero_iff Valued.v).mp b.ne_zero)])
  have hm : WithZero.exp (-(k : ℤ)) * WithZero.exp m ≤ 1 := (by rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; dsimp [k]; omega)
  exact (mul_le_mul' hvk (hx i)).trans ((mul_le_mul_of_nonneg_left hdiv zero_le).trans ((mul_assoc _ _ _).symm.trans_le ((mul_le_mul_of_nonneg_right hm zero_le).trans_eq (one_mul _))))

private lemma locDual_props {E : Type*} [Field E] [NumberField E] (u : New.FinPlace E)
    (L : AddSubgroup (Fin 4 → New.LocField u)) (hopen : IsOpen (L : Set (Fin 4 → New.LocField u))) (hcompact : IsCompact (L : Set (Fin 4 → New.LocField u))) :
    IsOpen (locDual u L : Set (Fin 4 → New.LocField u)) ∧ IsCompact (locDual u L : Set (Fin 4 → New.LocField u)) ∧ locDual u (locDual u L) = L := by
  obtain ⟨c₁, c₂, hc₁, hc₂⟩ := locSubgroup_sandwich u L hopen hcompact; obtain ⟨tu, htu⟩ := exists_traceDual_locUnit u
  have hanti {A B : AddSubgroup (Fin 4 → New.LocField u)} (hAB : A ≤ B) : locDual u B ≤ locDual u A := fun y hy a ha ↦ hy a (hAB ha)
  have hdual1 : locBox u (c₂ * tu)⁻¹ ≤ locDual u L := locDual_locBox u tu htu c₂ ▸ hanti hc₂
  have hdual2 : locDual u L ≤ locBox u (c₁ * tu)⁻¹ := locDual_locBox u tu htu c₁ ▸ hanti hc₁
  have hopen_dual : IsOpen (locDual u L : Set (Fin 4 → New.LocField u)) := (locDual u L).isOpen_of_zero_mem_interior <| mem_interior.mpr ⟨locBox u (c₂ * tu)⁻¹, hdual1, (locBox_isOpen_isCompact u _).1, (locBox u _).zero_mem⟩
  refine ⟨hopen_dual, (locBox_isOpen_isCompact u _).2.of_isClosed_subset ((locDual u L).isClosed_of_isOpen hopen_dual) hdual2, le_antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ (by simpa [locPair, mul_comm] using hy x hx))⟩
  have hbox_bid (c : (New.LocField u)ˣ) : locDual u (locDual u (locBox u c)) = locBox u c := (by rw [locDual_locBox u tu htu c, locDual_locBox u tu htu (c * tu)⁻¹]; congr 1; rw [mul_inv_rev, inv_inv, mul_comm c tu, ← mul_assoc, inv_mul_cancel, one_mul])
  have hx_c₂ : x ∈ locBox u c₂ := (hbox_bid c₂) ▸ fun y hy ↦ hx y (hdual1 ((locDual_locBox u tu htu c₂).symm ▸ hy))
  let Λ₁ : AddSubgroup (locBox u c₂) := (locBox u c₁).comap (locBox u c₂).subtype; let Λ₂p : AddSubgroup (locBox u (c₁ * tu)⁻¹) := (locBox u (c₂ * tu)⁻¹).comap (locBox u (c₁ * tu)⁻¹).subtype
  have : CompactSpace (locBox u c₂) := isCompact_iff_compactSpace.mp (locBox_isOpen_isCompact u c₂).2
  have : CompactSpace (locBox u (c₁ * tu)⁻¹) := isCompact_iff_compactSpace.mp (locBox_isOpen_isCompact u _).2
  have : DiscreteTopology (locBox u c₂ ⧸ Λ₁) := QuotientAddGroup.discreteTopology_iff.mpr ((locBox_isOpen_isCompact u c₁).1.preimage continuous_subtypeVal)
  have : DiscreteTopology (locBox u (c₁ * tu)⁻¹ ⧸ Λ₂p) := QuotientAddGroup.discreteTopology_iff.mpr ((locBox_isOpen_isCompact u (c₂ * tu)⁻¹).1.preimage continuous_subtypeVal)
  have : Finite (locBox u c₂ ⧸ Λ₁) := finite_of_compact_of_discrete; have : Finite (locBox u (c₁ * tu)⁻¹ ⧸ Λ₂p) := finite_of_compact_of_discrete
  let pQ : (locBox u c₂ ⧸ Λ₁) → (locBox u (c₁ * tu)⁻¹ ⧸ Λ₂p) → Circle := Quotient.lift₂ (fun a b ↦ locPair u a.1 b.1) (fun a₁ b₁ a₂ b₂ ha hb ↦ by
    change QuotientAddGroup.leftRel Λ₁ a₁ a₂ at ha; change QuotientAddGroup.leftRel Λ₂p b₁ b₂ at hb; rw [QuotientAddGroup.leftRel_apply] at ha hb
    have hb₁ : b₁.1 ∈ locDual u (locBox u c₁) := (by rw [locDual_locBox u tu htu c₁]; exact b₁.2); have hhb : (-b₁.1 + b₂.1) ∈ locDual u (locBox u c₂) := (by rw [locDual_locBox u tu htu c₂]; exact hb)
    have d1 := locPair_add_left u a₁.1 (-a₁.1 + a₂.1) b₁.1; have d2 := locPair_add_right u a₂.1 b₁.1 (-b₁.1 + b₂.1)
    rw [add_neg_cancel_left, hb₁ (-a₁.1 + a₂.1) ha, mul_one] at d1; rw [add_neg_cancel_left, hhb a₂.1 a₂.2, mul_one] at d2; exact d1.symm.trans d2.symm)
  have hp_nd_l (q : locBox u c₂ ⧸ Λ₁) (hq : ∀ r, pQ q r = 1) : q = 0 := by induction q using QuotientAddGroup.induction_on with | H a => rw [QuotientAddGroup.eq_zero_iff]; change a.1 ∈ locBox u c₁; rw [← hbox_bid c₁, locDual_locBox u tu htu c₁]; exact fun b hb ↦ (by simpa [pQ, locPair, mul_comm] using hq (⟨b, hb⟩ : locBox u (c₁ * tu)⁻¹))
  have hp_nd_r (r : locBox u (c₁ * tu)⁻¹ ⧸ Λ₂p) (hr : ∀ q, pQ q r = 1) : r = 0 := by induction r using QuotientAddGroup.induction_on with | H b => rw [QuotientAddGroup.eq_zero_iff]; change b.1 ∈ locBox u (c₂ * tu)⁻¹; rw [← locDual_locBox u tu htu c₂]; exact fun a ha ↦ (by simpa [pQ] using hr (⟨a, ha⟩ : locBox u c₂))
  let H : AddSubgroup (locBox u c₂ ⧸ Λ₁) := (L.comap (locBox u c₂).subtype).map (QuotientAddGroup.mk' Λ₁)
  suffices hmem : ((⟨x, hx_c₂⟩ : locBox u c₂) : locBox u c₂ ⧸ Λ₁) ∈ H by
    obtain ⟨y, hyL, hyq⟩ := hmem; have hdiff : (⟨x, hx_c₂⟩ : locBox u c₂) - y ∈ Λ₁ := (by rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk'_apply] at *; rw [hyq, sub_self]); simpa using L.add_mem (hc₁ hdiff) hyL
  refine finite_addSubgroup_bidual_mem pQ
    (fun q₁ q₂ r ↦ (by induction q₁ using QuotientAddGroup.induction_on; induction q₂ using QuotientAddGroup.induction_on; induction r using QuotientAddGroup.induction_on; exact locPair_add_left u _ _ _))
    (fun q r₁ r₂ ↦ (by induction q using QuotientAddGroup.induction_on; induction r₁ using QuotientAddGroup.induction_on; induction r₂ using QuotientAddGroup.induction_on; exact locPair_add_right u _ _ _))
    hp_nd_l hp_nd_r H fun r hb ↦ ?_
  induction r using QuotientAddGroup.induction_on with | H b =>
  have hb_dual : b.1 ∈ locDual u L := fun a ha ↦ (by simpa [pQ, locPair, mul_comm] using hb ((⟨a, hc₂ ha⟩ : locBox u c₂) : locBox u c₂ ⧸ Λ₁) ⟨⟨a, hc₂ ha⟩, ha, rfl⟩)
  simpa [pQ, locPair, mul_comm] using hx b.1 hb_dual

end LocalPontryagin

section LocalDualityGlue

private lemma conjLoc_conjLoc {E : Type*} [Field E] [NumberField E] [IsCMField E] {u v : New.FinPlace E}
    (huv : star u = v) (hvu : star v = u) (x : New.LocField u) : New.conjLoc hvu (New.conjLoc huv x) = x := by
  have h : New.singleAdele u (New.conjLoc hvu (New.conjLoc huv x)) = New.singleAdele u x := (by rw [← New.star_singleAdele hvu, ← New.star_singleAdele huv, star_star])
  simpa using congrArg (fun a : New.𝔸f E ↦ a u) h

private def carayolLocalCoordEquiv {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [Algebra F E] (u : New.FinPlace E) :
    carayolLocalAlg D E u ≃+ (Fin 4 → New.LocField u) where
  toFun x := ![x.re, x.imI, x.imJ, x.imK]; invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl; right_inv v := funext fun i ↦ (by fin_cases i <;> rfl); map_add' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ funext fun i ↦ (by fin_cases i <;> rfl)

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolLocalCoordEquiv_cont {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [Algebra F E] (u : New.FinPlace E) :
    Continuous (carayolLocalCoordEquiv (D := D) u) ∧ Continuous (carayolLocalCoordEquiv (D := D) u).symm := by
  have h : Continuous (QuaternionAlgebra.equivTuple _ 0 _ : carayolLocalAlg D E u → Fin 4 → New.LocField u) := continuous_induced_dom
  exact ⟨continuous_pi fun i ↦ (by fin_cases i <;> exact (continuous_apply _).comp h), continuous_induced_rng.mpr (continuous_pi fun i ↦ (by fin_cases i <;> exact continuous_apply _))⟩

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_conjQuat {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] {v₁ v₂ : New.FinPlace E} (h : star v₁ = v₂) :
    Continuous (fun z : carayolLocalAlg D E v₁ ↦ (⟨New.conjLoc h z.re, -New.conjLoc h z.imI, -New.conjLoc h z.imJ, -New.conjLoc h z.imK⟩ : carayolLocalAlg D E v₂)) := by
  have hd : Continuous (QuaternionAlgebra.equivTuple _ 0 _ : carayolLocalAlg D E v₁ → Fin 4 → New.LocField v₁) := continuous_induced_dom
  have hc : Continuous (New.conjLoc h) := New.continuous_locMap _ _; refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [exact hc.comp ((continuous_apply 0).comp hd); exact (hc.comp ((continuous_apply 1).comp hd)).neg; exact (hc.comp ((continuous_apply 2).comp hd)).neg; exact (hc.comp ((continuous_apply 3).comp hd)).neg]

omit [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_carayolLocal_mul_lr {D : QuatAlg F} {E : Type} [Field E] [NumberField E] [Algebra F E]
    (u : New.FinPlace E) (a b : carayolLocalAlg D E u) : Continuous (fun z : carayolLocalAlg D E u ↦ a * z * b) := by
  have h : Continuous (QuaternionAlgebra.equivTuple _ 0 _ : carayolLocalAlg D E u → Fin 4 → New.LocField u) := continuous_induced_dom
  have h0 : Continuous fun z : carayolLocalAlg D E u ↦ z.re := (continuous_apply 0).comp h; have h1 : Continuous fun z : carayolLocalAlg D E u ↦ z.imI := (continuous_apply 1).comp h
  have h2 : Continuous fun z : carayolLocalAlg D E u ↦ z.imJ := (continuous_apply 2).comp h; have h3 : Continuous fun z : carayolLocalAlg D E u ↦ z.imK := (continuous_apply 3).comp h
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_); fin_cases i <;>
    [exact (by change Continuous fun z : carayolLocalAlg D E u ↦ (a * z * b).re; simp; fun_prop); exact (by change Continuous fun z : carayolLocalAlg D E u ↦ (a * z * b).imI; simp; fun_prop);
     exact (by change Continuous fun z : carayolLocalAlg D E u ↦ (a * z * b).imJ; simp; fun_prop); exact (by change Continuous fun z : carayolLocalAlg D E u ↦ (a * z * b).imK; simp; fun_prop)]

private lemma carayolAdelicPairing_singleAdd_eq {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (w : New.FinPlace (cmCompositum F d)) :
    ∃ Φ : carayolLocalAlg D (cmCompositum F d) w ≃+ (Fin 4 → New.LocField (star w)), Continuous Φ ∧ Continuous Φ.symm ∧
      ∀ (x : carayolLocalAlg D (cmCompositum F d) (star w)) (y : carayolLocalAlg D (cmCompositum F d) w),
        carayolAdelicPairing α (carayolSingleAdd D d (star w) x) (carayolSingleAdd D d w y) = locPair (star w) (carayolLocalCoordEquiv (D := D) (star w) x) (Φ y) := by
  let E := cmCompositum F d; let u := star w; let emb := (carayolEvalAtE D E u).comp (carayolDiagEmbE D E)
  let uS : (carayolLocalAlg D E u)ˣ := ((carayolSkewElem_isUnit_and_skew D d).1.map emb).unit; let uα : (carayolLocalAlg D E u)ˣ := (α.isUnit.map emb).unit
  have hneg {v₁ v₂ : New.FinPlace E} (h1 : star v₁ = v₂) (h2 : star v₂ = v₁) (z : New.LocField v₁) : -(New.conjLoc h2 (-New.conjLoc h1 z)) = z := (by rw [map_neg, neg_neg, conjLoc_conjLoc])
  let conjEquiv : carayolLocalAlg D E w ≃+ carayolLocalAlg D E u :=
    ⟨⟨localConjStar w, fun z ↦ ⟨New.conjLoc (star_star w) z.re, -New.conjLoc (star_star w) z.imI, -New.conjLoc (star_star w) z.imJ, -New.conjLoc (star_star w) z.imK⟩,
      fun x ↦ QuaternionAlgebra.ext (conjLoc_conjLoc rfl (star_star w) x.re) (hneg _ _ _) (hneg _ _ _) (hneg _ _ _),
      fun y ↦ QuaternionAlgebra.ext (conjLoc_conjLoc (star_star w) rfl y.re) (hneg _ _ _) (hneg _ _ _) (hneg _ _ _)⟩, (localConjStar w).map_add'⟩
  let mulEquiv : carayolLocalAlg D E u ≃+ carayolLocalAlg D E u := ⟨⟨fun z ↦ uS.val * z * uα.val, fun z ↦ uS⁻¹.val * z * uα⁻¹.val,
    fun z ↦ (by simp only [mul_assoc, ← mul_assoc uS⁻¹.val uS.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_inv_cancel, mul_one]),
    fun z ↦ (by simp only [mul_assoc, ← mul_assoc uS.val uS⁻¹.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, inv_mul_cancel, mul_one])⟩, fun z₁ z₂ ↦ (by simp [mul_add, add_mul])⟩
  let φ := (New.evalAt u).comp ((algebraMap E (New.𝔸f E)).comp (algebraMap F E))
  let wt : Fin 4 → New.LocField u := ![2, 2 * φ D.a, 2 * φ D.b, -(2 * φ D.a * φ D.b)]
  have hwt : ∀ i : Fin 4, wt i ≠ 0 := fun i ↦ (by have ha : φ D.a ≠ 0 := (by simpa using (RingHom.injective φ).ne D.ha); have hb : φ D.b ≠ 0 := (by simpa using (RingHom.injective φ).ne D.hb); fin_cases i <;> simp [wt, ha, hb])
  let wtEquiv : (Fin 4 → New.LocField u) ≃+ (Fin 4 → New.LocField u) := ⟨⟨fun v i ↦ wt i * v i, fun v i ↦ (wt i)⁻¹ * v i,
    fun v ↦ funext fun i ↦ (by simp [← mul_assoc, inv_mul_cancel₀ (hwt i)]), fun v ↦ funext fun i ↦ (by simp [← mul_assoc, mul_inv_cancel₀ (hwt i)])⟩, fun v₁ v₂ ↦ funext fun i ↦ (by simp [mul_add])⟩
  let Φ : carayolLocalAlg D E w ≃+ (Fin 4 → New.LocField u) := conjEquiv.trans (mulEquiv.trans ((carayolLocalCoordEquiv (D := D) u).trans wtEquiv))
  obtain ⟨hcu, hcu_s⟩ := carayolLocalCoordEquiv_cont (D := D) u
  refine ⟨Φ, (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).comp (hcu.comp ((continuous_carayolLocal_mul_lr u uS.val uα.val).comp (continuous_conjQuat rfl))),
    (continuous_conjQuat (star_star w)).comp ((continuous_carayolLocal_mul_lr u uS⁻¹.val uα⁻¹.val).comp (hcu_s.comp (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)))), fun x y ↦ ?_⟩
  have hml (t : carayolLocalAlg D E u) (A : carayolAdelicAlg D E) : carayolSingleAdd D d u t * A = carayolSingleAdd D d u (t * carayolEvalAtE D E u A) := by
    refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_mul]; cases eq_or_ne v u with | inl hv => subst hv; simp [carayolEvalAtE_singleAdd_same]; rfl | inr hv => simp [carayolEvalAtE_singleAdd_ne hv]
  have hprod : carayolSingleAdd D d u x * carayolDiagEmbE D E (carayolSkewElem F D d) * carayolStarAdelic (carayolSingleAdd D d w y) * carayolDiagEmbE D E α.val = carayolSingleAdd D d u (x * mulEquiv (conjEquiv y)) := by
    rw [carayolStarAdelic_singleAdd]; change carayolSingleAdd D d u x * _ * carayolSingleAdd D d u (conjEquiv y) * _ = _; rw [hml, ← carayolSingleAdd_mul, hml]; congr 1; simp only [mulEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, mul_assoc]; rfl
  have htrd (z : carayolLocalAlg D E u) : quatTrd (carayolSingleAdd D d u z) = New.singleAdele u (quatTrd z) := by
    simp only [quatTrd, LinearMap.coe_mk, AddHom.coe_mk, carayolSingleAdd, two_mul, map_add]
  have htrd_mul (z : carayolLocalAlg D E u) : quatTrd (x * z) = ∑ i : Fin 4, carayolLocalCoordEquiv (D := D) u x i * wtEquiv (carayolLocalCoordEquiv (D := D) u z) i := (by
    simp only [quatTrd, LinearMap.coe_mk, AddHom.coe_mk, carayolLocalCoordEquiv, wtEquiv, wt, AddEquiv.coe_mk, Equiv.coe_fn_mk, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]; simp [φ]; ring)
  rw [carayolAdelicPairing, hprod, htrd, htrd_mul]; change New.ψf E (New.singleAdele u (∑ i : Fin 4, carayolLocalCoordEquiv (D := D) u x i * Φ y i)) = locPair u (carayolLocalCoordEquiv (D := D) u x) (Φ y)
  dsimp only [locPair, E, u]; rw [Fin.sum_univ_four, Fin.prod_univ_four]; simp only [map_add, AddChar.map_add_eq_mul]

private lemma localCarayolOrder_map_isOpen_isCompact {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (e : carayolLocalAlg D (cmCompositum F d) v ≃+ (Fin 4 → New.LocField w)) (he_c : Continuous e) (he_sc : Continuous e.symm) :
    let L := (localCarayolOrder 𝒪 d v).toAddSubgroup.map e.toAddMonoidHom; IsOpen (L : Set (Fin 4 → New.LocField w)) ∧ IsCompact (L : Set (Fin 4 → New.LocField w)) := by
  have htc := localCarayolOrder_isOpen_isCompact 𝒪 d v
  have hpre : ((localCarayolOrder 𝒪 d v).toAddSubgroup.map e.toAddMonoidHom : Set (Fin 4 → New.LocField w)) = e.symm ⁻¹' (localCarayolOrder 𝒪 d v : Set _) :=
    Set.ext fun z ↦ ⟨fun ⟨x, hx, hx_eq⟩ ↦ (by simpa [← hx_eq] using hx), fun hz ↦ ⟨_, hz, e.apply_symm_apply z⟩⟩
  exact ⟨hpre ▸ htc.1.preimage he_sc, htc.2.image he_c⟩

private lemma carayolLocalDual_mem_iff {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (w : New.FinPlace (cmCompositum F d)) (Φ : carayolLocalAlg D (cmCompositum F d) w ≃+ (Fin 4 → New.LocField (star w)))
    (hpair : ∀ x y, carayolAdelicPairing α (carayolSingleAdd D d (star w) x) (carayolSingleAdd D d w y) = locPair (star w) (carayolLocalCoordEquiv (D := D) (star w) x) (Φ y))
    (y : carayolLocalAlg D (cmCompositum F d) w) :
    y ∈ carayolLocalDual 𝒪 d α w ↔ Φ y ∈ locDual (star w) ((localCarayolOrder 𝒪 d (star w)).toAddSubgroup.map (carayolLocalCoordEquiv (D := D) (star w)).toAddMonoidHom) := by
  change (∀ x ∈ localCarayolOrder 𝒪 d (star w), carayolAdelicPairing α (carayolSingleAdd D d (star w) x) (carayolSingleAdd D d w y) = 1) ↔
    ∀ a ∈ (localCarayolOrder 𝒪 d (star w)).toAddSubgroup.map (carayolLocalCoordEquiv (D := D) (star w)).toAddMonoidHom, locPair (star w) a (Φ y) = 1
  simp only [AddSubgroup.mem_map, Subring.mem_toAddSubgroup]; exact ⟨fun hy a ⟨x, hx, ha⟩ ↦ ha ▸ hpair x y ▸ hy x hx, fun hy x hx ↦ hpair x y ▸ hy _ ⟨x, hx, rfl⟩⟩

end LocalDualityGlue

/-- For every finite place `w` of `E_d`, `carayolLocalDual 𝒪 d α w` is open and compact in `B_w`
and commensurable with `localCarayolOrder 𝒪 d w` by positive integer scalars. -/
theorem carayolLocalDual_isOpen_isCompact_and_commensurable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (w : New.FinPlace (cmCompositum F d)) :
    IsOpen (carayolLocalDual 𝒪 d α w : Set (carayolLocalAlg D (cmCompositum F d) w)) ∧ IsCompact (carayolLocalDual 𝒪 d α w : Set (carayolLocalAlg D (cmCompositum F d) w)) ∧
    ∃ M₁ M₂ : ℕ, 0 < M₁ ∧ 0 < M₂ ∧ (∀ x ∈ localCarayolOrder 𝒪 d w, (M₁ : ℤ) • x ∈ carayolLocalDual 𝒪 d α w) ∧ (∀ y ∈ carayolLocalDual 𝒪 d α w, (M₂ : ℤ) • y ∈ localCarayolOrder 𝒪 d w) := by
  let E := cmCompositum F d; let u := star w; obtain ⟨Φ, hΦ_c, hΦ_sc, hpair⟩ := carayolAdelicPairing_singleAdd_eq d α w
  let ΦH : carayolLocalAlg D E w ≃ₜ (Fin 4 → New.LocField u) := ⟨Φ.toEquiv, hΦ_c, hΦ_sc⟩
  let L_u := (localCarayolOrder 𝒪 d u).toAddSubgroup.map (carayolLocalCoordEquiv (D := D) u).toAddMonoidHom; let L_w := (localCarayolOrder 𝒪 d w).toAddSubgroup.map Φ.toAddMonoidHom
  obtain ⟨hcu, hcu_s⟩ := carayolLocalCoordEquiv_cont (D := D) u
  obtain ⟨hLu_open, hLu_comp⟩ := localCarayolOrder_map_isOpen_isCompact 𝒪 d (carayolLocalCoordEquiv (D := D) u) hcu hcu_s; obtain ⟨hLw_open, hLw_comp⟩ := localCarayolOrder_map_isOpen_isCompact 𝒪 d Φ hΦ_c hΦ_sc
  have hpre : (carayolLocalDual 𝒪 d α w : Set (carayolLocalAlg D E w)) = ΦH ⁻¹' (locDual u L_u : Set (Fin 4 → New.LocField u)) := Set.ext fun y ↦ carayolLocalDual_mem_iff 𝒪 d α w Φ hpair y
  obtain ⟨hdual_open, hdual_comp, -⟩ := locDual_props u L_u hLu_open hLu_comp; obtain ⟨c₁, c₂, hc₁, hc₂⟩ := locSubgroup_sandwich u L_u hLu_open hLu_comp
  obtain ⟨d₁, d₂, hd₁, hd₂⟩ := locSubgroup_sandwich u L_w hLw_open hLw_comp; obtain ⟨tu, htu⟩ := exists_traceDual_locUnit u
  have hanti {A B : AddSubgroup (Fin 4 → New.LocField u)} (hAB : A ≤ B) : locDual u B ≤ locDual u A := fun y hy a ha ↦ hy a (hAB ha)
  have hdual1 : locBox u (c₂ * tu)⁻¹ ≤ locDual u L_u := locDual_locBox u tu htu c₂ ▸ hanti hc₂; have hdual2 : locDual u L_u ≤ locBox u (c₁ * tu)⁻¹ := locDual_locBox u tu htu c₁ ▸ hanti hc₁
  obtain ⟨M₁, hM₁, hM₁_sub⟩ := locBox_nat_smul_subset u d₂ (c₂ * tu)⁻¹; obtain ⟨M₂, hM₂, hM₂_sub⟩ := locBox_nat_smul_subset u (c₁ * tu)⁻¹ d₁
  refine ⟨hpre ▸ hdual_open.preimage ΦH.continuous, hpre ▸ ΦH.isCompact_preimage.mpr hdual_comp, M₁, M₂, hM₁, hM₂, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← SetLike.mem_coe, hpre]; change Φ ((M₁ : ℤ) • x) ∈ locDual u L_u; rw [map_zsmul]; exact hdual1 (hM₁_sub (Φ x) (hd₂ ⟨x, hx, rfl⟩))
  · have hmem : Φ ((M₂ : ℤ) • y) ∈ L_w := (by rw [map_zsmul]; exact hd₁ (hM₂_sub (Φ y) (hdual2 (Set.mem_preimage.mp (hpre ▸ hy))))); obtain ⟨x, hx, hxeq⟩ := hmem; exact (Φ.injective hxeq) ▸ hx

/-- Exact local Pontryagin biduality at a finite place `w`: `x ∈ localCarayolOrder 𝒪 d (star w)` iff
`carayolSingleAdd (star w) x` pairs trivially with `carayolSingleAdd w y` for every `y ∈ carayolLocalDual 𝒪 d α w`. -/
theorem mem_localCarayolOrder_iff_forall_localDual {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (w : New.FinPlace (cmCompositum F d)) (x : carayolLocalAlg D (cmCompositum F d) (star w)) :
    x ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ y ∈ carayolLocalDual 𝒪 d α w, carayolAdelicPairing α (carayolSingleAdd D d (star w) x) (carayolSingleAdd D d w y) = 1 := by
  let u := star w; obtain ⟨Φ, -, -, hpair⟩ := carayolAdelicPairing_singleAdd_eq d α w
  let L_u := (localCarayolOrder 𝒪 d u).toAddSubgroup.map (carayolLocalCoordEquiv (D := D) u).toAddMonoidHom
  obtain ⟨hcu, hcu_s⟩ := carayolLocalCoordEquiv_cont (D := D) u; obtain ⟨hLu_open, hLu_comp⟩ := localCarayolOrder_map_isOpen_isCompact 𝒪 d (carayolLocalCoordEquiv (D := D) u) hcu hcu_s
  obtain ⟨-, -, hbidual⟩ := locDual_props u L_u hLu_open hLu_comp
  rw [show x ∈ localCarayolOrder 𝒪 d u ↔ carayolLocalCoordEquiv (D := D) u x ∈ L_u from ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x₀, hx₀, hx_eq⟩ ↦ (carayolLocalCoordEquiv (D := D) u).injective hx_eq ▸ hx₀⟩, ← hbidual]
  refine ⟨fun h y hy ↦ (hpair x y).trans ?_, fun h b hb ↦ ?_⟩
  · have hb := h (Φ y) ((carayolLocalDual_mem_iff 𝒪 d α w Φ hpair y).mp hy); simpa [locPair, mul_comm] using hb
  · have h1 := h (Φ.symm b) ((carayolLocalDual_mem_iff 𝒪 d α w Φ hpair _).mpr (by rw [Φ.apply_symm_apply]; exact hb)); rw [hpair, Φ.apply_symm_apply] at h1; simpa [locPair, mul_comm] using h1

/-- Openness of `carayolSelfDualAdelicLat` and commensurability of `carayolSelfDualFrameLat` with `carayolOrder 𝒪 d` for every adelic unit `x`. -/
theorem isOpen_and_commensurable_carayolSelfDual {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (x : carayolAdelicUnits D (cmCompositum F d)) :
    IsOpen (carayolSelfDualAdelicLat 𝒪 d α Q b : Set (carayolAdelicAlg D (cmCompositum F d))) ∧
      ∃ M₁ M₂ : ℕ, 0 < M₁ ∧ 0 < M₂ ∧ (∀ a ∈ carayolOrder 𝒪 d, (M₁ : ℤ) • a ∈ carayolSelfDualFrameLat 𝒪 d α Q b x) ∧ (∀ a ∈ carayolSelfDualFrameLat 𝒪 d α Q b x, (M₂ : ℤ) • a ∈ carayolOrder 𝒪 d) := by
  classical
  let E := cmCompositum F d; let S := (carayolSplitNegHalf_finite (F := F) d Q b).toFinset
  choose m₁ m₂ hm₁_pos hm₂_pos hm₁ hm₂ using fun w : S ↦ (carayolLocalDual_isOpen_isCompact_and_commensurable 𝒪 d α w.1).2.2
  let K₁ : ℕ := ∏ w : S, m₁ w; let K₂ : ℕ := ∏ w : S, m₂ w; have hK₁_pos : 0 < K₁ := Finset.prod_pos fun w _ ↦ hm₁_pos w; have hK₂_pos : 0 < K₂ := Finset.prod_pos fun w _ ↦ hm₂_pos w
  have hlocal_K₁ (w : New.FinPlace E) {z : carayolLocalAlg D E w} (hz : z ∈ localCarayolOrder 𝒪 d w) : (K₁ : ℤ) • z ∈ carayolSelfDualLocal 𝒪 d α Q b w := by
    by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
    · have hwS : w ∈ S := (carayolSplitNegHalf_finite d Q b).mem_toFinset.mpr hw; obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m₁ (Finset.mem_univ (⟨w, hwS⟩ : S)); rw [show (K₁ : ℤ) = (k : ℤ) * m₁ ⟨w, hwS⟩ by exact_mod_cast hk.trans (mul_comm _ _), mul_smul]; simpa [carayolSelfDualLocal, hw] using (carayolLocalDual 𝒪 d α w).zsmul_mem (hm₁ ⟨w, hwS⟩ z hz) k
    · simpa [carayolSelfDualLocal, hw] using (localCarayolOrder 𝒪 d w).toAddSubgroup.zsmul_mem hz (K₁ : ℤ)
  have hlocal_K₂ (w : New.FinPlace E) {y : carayolLocalAlg D E w} (hy : y ∈ carayolSelfDualLocal 𝒪 d α Q b w) : (K₂ : ℤ) • y ∈ localCarayolOrder 𝒪 d w := by
    by_cases hw : w ∈ carayolSplitNegHalf (F := F) d Q b
    · have hwS : w ∈ S := (carayolSplitNegHalf_finite d Q b).mem_toFinset.mpr hw; obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m₂ (Finset.mem_univ (⟨w, hwS⟩ : S)); rw [show (K₂ : ℤ) = (k : ℤ) * m₂ ⟨w, hwS⟩ by exact_mod_cast hk.trans (mul_comm _ _), mul_smul]; simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hy; exact (localCarayolOrder 𝒪 d w).toAddSubgroup.zsmul_mem (hm₂ ⟨w, hwS⟩ y hy) k
    · simp only [carayolSelfDualLocal, hw, ↓reduceIte] at hy; exact (localCarayolOrder 𝒪 d w).toAddSubgroup.zsmul_mem hy (K₂ : ℤ)
  have hopen : IsOpen (carayolSelfDualAdelicLat 𝒪 d α Q b : Set (carayolAdelicAlg D E)) := by
    let _ : ContinuousAdd (carayolAdelicAlg D E) := quat_continuousAdd; let uK := (New.isUnit_natCast_finAdele (E := E) hK₁_pos.ne').unit
    let g : carayolAdelicAlg D E → carayolAdelicAlg D E := fun z ↦ ⟨uK⁻¹.val * z.re, uK⁻¹.val * z.imI, uK⁻¹.val * z.imJ, uK⁻¹.val * z.imK⟩
    have hg_cont : Continuous g := by
      have h : Continuous (QuaternionAlgebra.equivTuple _ 0 _ : carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
      refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_); fin_cases i <;> [exact continuous_const.mul ((continuous_apply 0).comp h); exact continuous_const.mul ((continuous_apply 1).comp h); exact continuous_const.mul ((continuous_apply 2).comp h); exact continuous_const.mul ((continuous_apply 3).comp h)]
    have hg_mul (z : carayolAdelicAlg D E) : (K₁ : ℤ) • g z = z := (by have hu : (K₁ : New.𝔸f E) * uK⁻¹.val = 1 := (by change uK.val * uK⁻¹.val = 1; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]); rcases z with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [g, zsmul_eq_mul, ← mul_assoc, hu])
    refine (carayolSelfDualAdelicLat 𝒪 d α Q b).isOpen_of_zero_mem_interior <| mem_interior.mpr ⟨g ⁻¹' (adelicCarayolOrder 𝒪 d : Set _), fun z hz w ↦ ?_, (isOpen_adelicCarayolOrder 𝒪 d).preimage hg_cont, by change g 0 ∈ adelicCarayolOrder 𝒪 d; simp [g, (adelicCarayolOrder 𝒪 d).zero_mem]⟩
    rw [← hg_mul z, map_zsmul]; exact hlocal_K₁ w (hz w)
  obtain ⟨N₁, N₂, hN₁_pos, hN₂_pos, hN₁, hN₂⟩ := carayolFrameLattice_commensurable 𝒪 d x
  refine ⟨hopen, K₁ * N₁, N₂ * K₂, Nat.mul_pos hK₁_pos hN₁_pos, Nat.mul_pos hN₂_pos hK₂_pos, fun a ha w ↦ ?_, fun a ha ↦ ?_⟩
  · change carayolEvalAtE D E w (carayolDiagEmbE D E (((K₁ * N₁ : ℕ) : ℤ) • a) * x.val) ∈ carayolSelfDualLocal 𝒪 d α Q b w; rw [Nat.cast_mul, mul_smul, map_zsmul, smul_mul_assoc, map_zsmul]; exact hlocal_K₁ w ((hN₁ a ha) w)
  · have hmem : (K₂ : ℤ) • a ∈ carayolFrameLattice 𝒪 d x := fun w ↦ (by change carayolEvalAtE D E w (carayolDiagEmbE D E ((K₂ : ℤ) • a) * x.val) ∈ localCarayolOrder 𝒪 d w; rw [map_zsmul, smul_mul_assoc, map_zsmul]; exact hlocal_K₂ w (ha w))
    rw [Nat.cast_mul, mul_smul]; exact hN₂ _ hmem

end Lib.HilbertGalois.Carayol
