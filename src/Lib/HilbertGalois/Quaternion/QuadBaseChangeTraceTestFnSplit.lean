module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormLoc
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsConv
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Split-place local completion isomorphisms and `localHeckeK1` transport

For a split place `w` of `F₀ = quadExtField F d` over `v = w.below F`, constructs
`splitLocRingEquiv : LocField v ≃+* LocField w` and `splitLocGLEquiv : GL₂(LocField v) ≃* GL₂(LocField w)`,
and proves they transport `localK1`, `localHeckeK1`, and `localConvPow` identically.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma ramificationIdx_eq_one_of_split {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v) :
    w₁.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w₁.q = v.q ∧ v ∉ quadRamSet F d := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w₁
  rw [hb₁, h2] at hmul
  have hfin : {w : New.FinPlace (quadExtField F d) | w.below F = v}.Finite :=
    Set.finite_of_ncard_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have hge2 : 2 ≤ {w : New.FinPlace (quadExtField F d) | w.below F = v}.ncard :=
    (Set.ncard_pair hne) ▸ Set.ncard_le_ncard
      (by rintro u (rfl | rfl) <;> assumption) hfin
  have hef_pos : 0 < w₁.asIdeal.ramificationIdx (𝓞 F) * w₁.asIdeal.inertiaDeg (𝓞 F) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hef1 : w₁.asIdeal.ramificationIdx (𝓞 F) * w₁.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
  have he1 : w₁.asIdeal.ramificationIdx (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_right hef1
  have hf1 : w₁.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left hef1
  have hq1 : w₁.q = v.q := by
    have : w₁.asIdeal.LiesOver v.asIdeal := ⟨hb₁.symm ▸ rfl⟩
    have hp := Ideal.absNorm_pow_inertiaDeg v.asIdeal w₁.asIdeal
    rw [hf1, pow_one] at hp; exact hp.symm
  refine ⟨he1, hq1, fun ⟨w, hwb, hram⟩ ↦ ?_⟩
  have hmulw := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [hwb, h2, hram] at hmulw
  have hfw := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  nlinarith

/-- Isometric local field isomorphism `LocField (w.below F) ≃+* LocField w` at a split place. -/
def splitLocRingEquiv {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q) :
    New.LocField (w.below F) ≃+* New.LocField w :=
  RingEquiv.ofBijective
    (New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl)
    ⟨RingHom.injective _, surjective_locMap_of_ram_one_q_eq F hram1 hq⟩

lemma splitLocRingEquiv_apply {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q)
    (x : New.LocField (w.below F)) :
    splitLocRingEquiv F hram1 hq x =
      New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl x := rfl

lemma splitLocRingEquiv_val {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q)
    (x : New.LocField (w.below F)) :
    Valued.v (splitLocRingEquiv F hram1 hq x) = Valued.v x := by
  obtain ⟨z, hz⟩ := (surjective_locMap_of_ram_one_q_eq F hram1 hq) (New.uniformizer w : New.LocField w)
  exact New.v_locMap_eq_of_isUnit_log _ rfl ⟨z, by rw [hz]; simp⟩ x

/-- Local `GL₂` group isomorphism induced by `splitLocRingEquiv`. -/
def splitLocGLEquiv {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q) :
    GL (Fin 2) (New.LocField (w.below F)) ≃* GL (Fin 2) (New.LocField w) :=
  { toFun := Matrix.GeneralLinearGroup.map (splitLocRingEquiv F hram1 hq).toRingHom
    invFun := Matrix.GeneralLinearGroup.map (splitLocRingEquiv F hram1 hq).symm.toRingHom
    left_inv := fun M ↦ Units.ext <| Matrix.ext fun i j ↦ by
      change (splitLocRingEquiv F hram1 hq).symm (splitLocRingEquiv F hram1 hq (M.1 i j)) = M.1 i j
      exact (splitLocRingEquiv F hram1 hq).symm_apply_apply _
    right_inv := fun M ↦ Units.ext <| Matrix.ext fun i j ↦ by
      change splitLocRingEquiv F hram1 hq ((splitLocRingEquiv F hram1 hq).symm (M.1 i j)) = M.1 i j
      exact (splitLocRingEquiv F hram1 hq).apply_symm_apply _
    map_mul' := fun A B ↦ map_mul _ A B }

lemma count_quadExtLevel_eq_of_ram_one {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {w : New.FinPlace (quadExtField F d)} (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    FractionalIdeal.count (quadExtField F d) w
        ((quadExtLevel F d 𝔫).1 : FractionalIdeal (𝓞 (quadExtField F d))⁰ (quadExtField F d)) =
      FractionalIdeal.count F (w.below F) (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  rw [FractionalIdeal.count_coeIdeal _ _ (ne_zero_ideal0 _),
    FractionalIdeal.count_coeIdeal _ _ (ne_zero_ideal0 _),
    Ideal.count_associates_factors_eq (ne_zero_ideal0 _) w.isPrime w.ne_bot,
    Ideal.count_associates_factors_eq (ne_zero_ideal0 _) (w.below F).isPrime (w.below F).ne_bot,
    w.count_normalizedFactors_eq_multiplicity (ne_zero_ideal0 _),
    (w.below F).count_normalizedFactors_eq_multiplicity (ne_zero_ideal0 _)]
  have hmult := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (R := 𝓞 F) (S := 𝓞 (quadExtField F d)) (I := 𝔫.1) (ne_zero_ideal0 𝔫)
    (w.below F).irreducible w.irreducible w.ne_bot
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.below F).ne_bot, hram1, Nat.cast_one, one_mul,
    (FiniteMultiplicity.of_prime_left (w.below F).prime (ne_zero_ideal0 𝔫)).emultiplicity_eq_multiplicity]
    at hmult
  change emultiplicity w.asIdeal (quadExtLevel F d 𝔫).1 = _ at hmult
  rw [(FiniteMultiplicity.of_prime_left w.prime
    (ne_zero_ideal0 (quadExtLevel F d 𝔫))).emultiplicity_eq_multiplicity] at hmult
  exact_mod_cast (ENat.natCast_inj.mp hmult)

lemma mem_localK1_splitLocGLEquiv_iff {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {w : New.FinPlace (quadExtField F d)}
    (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q)
    (M : GL (Fin 2) (New.LocField (w.below F))) :
    splitLocGLEquiv F hram1 hq M ∈ localK1 (quadExtLevel F d 𝔫) w ↔ M ∈ localK1 𝔫 (w.below F) := by
  let e := splitLocRingEquiv F hram1 hq
  have hv (x : New.LocField (w.below F)) : Valued.v (e x) = Valued.v x :=
    splitLocRingEquiv_val F hram1 hq x
  rw [mem_localK1_iff, mem_localK1_iff, mem_localIntGL_iff_val_le_one, mem_localIntGL_iff_val_le_one,
    count_quadExtLevel_eq_of_ram_one F 𝔫 hram1]
  have he_ent (i j : Fin 2) : (splitLocGLEquiv F hram1 hq M).1 i j = e (M.1 i j) := rfl
  have he_inv (i j : Fin 2) : ((splitLocGLEquiv F hram1 hq M)⁻¹).1 i j = e ((M⁻¹).1 i j) := by
    rw [← map_inv (splitLocGLEquiv F hram1 hq)]; rfl
  have hsub : (splitLocGLEquiv F hram1 hq M).1 1 1 - 1 = e (M.1 1 1 - 1) := by
    rw [he_ent, map_sub, map_one]
  rw [hsub]
  simp only [he_ent, he_inv, hv]

lemma localHeckeK1_splitLocGLEquiv {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {w : New.FinPlace (quadExtField F d)}
    (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q)
    (M : GL (Fin 2) (New.LocField (w.below F))) :
    localHeckeK1 (quadExtLevel F d 𝔫) w (splitLocGLEquiv F hram1 hq M) =
      localHeckeK1 𝔫 (w.below F) M := by
  let e := splitLocRingEquiv F hram1 hq
  let E := splitLocGLEquiv F hram1 hq
  let v := w.below F
  let u_val : New.LocField w := e (New.uniformizer v : New.LocField v) * ((New.uniformizer w)⁻¹ : (New.LocField w)ˣ).1
  have hu_v : Valued.v u_val = 1 := by
    rw [map_mul, splitLocRingEquiv_val F hram1 hq, New.v_uniformizer, Units.val_inv_eq_inv_val,
      map_inv₀, New.v_uniformizer, mul_inv_cancel₀ (WithZero.exp_ne_zero)]
  have hu_ne : u_val ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hu_v]; exact one_ne_zero)
  let D_u : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![u_val, 1]) (by simp [Matrix.det_diagonal, hu_ne])
  have hDu_mem : D_u ∈ localK1 (quadExtLevel F d 𝔫) w := by
    rw [mem_localK1_iff, mem_localIntGL_iff_val_le_one]
    have hinv_D : D_u⁻¹ = Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![u_val⁻¹, 1])
        (by simp [Matrix.det_diagonal, hu_ne]) := inv_eq_of_mul_eq_one_left (Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [D_u, hu_ne])
    refine ⟨⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [D_u, hu_v],
      fun i j ↦ by rw [hinv_D]; fin_cases i <;> fin_cases j <;> simp [hu_v]⟩,
      by change Valued.v (0 : New.LocField w) ≤ _; simp,
      by change Valued.v ((1 : New.LocField w) - 1) ≤ _; simp⟩
  have hdiag_eq : E (localHeckeDiag v) = D_u * localHeckeDiag w := Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [E, e, splitLocGLEquiv, D_u, localHeckeDiag, u_val]
  have hdc_eq : DoubleCoset.doubleCoset (E (localHeckeDiag v))
        (localK1 (quadExtLevel F d 𝔫) w : Set _) (localK1 (quadExtLevel F d 𝔫) w) =
      DoubleCoset.doubleCoset (localHeckeDiag w)
        (localK1 (quadExtLevel F d 𝔫) w : Set _) (localK1 (quadExtLevel F d 𝔫) w) :=
    DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr
      ⟨D_u, hDu_mem, 1, (localK1 _ w).one_mem, by rw [hdiag_eq, mul_one]⟩)
  have hiff : E M ∈ DoubleCoset.doubleCoset (localHeckeDiag w)
        (localK1 (quadExtLevel F d 𝔫) w : Set _) (localK1 (quadExtLevel F d 𝔫) w) ↔
      M ∈ DoubleCoset.doubleCoset (localHeckeDiag v) (localK1 𝔫 v : Set _) (localK1 𝔫 v) := by
    rw [← hdc_eq]
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, heq⟩ := DoubleCoset.mem_doubleCoset.mp h
      refine DoubleCoset.mem_doubleCoset.mpr ⟨E.symm a,
        (mem_localK1_splitLocGLEquiv_iff F 𝔫 hram1 hq _).mp (by simpa [E] using ha),
        E.symm b,
        (mem_localK1_splitLocGLEquiv_iff F 𝔫 hram1 hq _).mp (by simpa [E] using hb), ?_⟩
      apply E.injective; simpa [map_mul] using heq
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
      exact DoubleCoset.mem_doubleCoset.mpr ⟨E a, (mem_localK1_splitLocGLEquiv_iff F 𝔫 hram1 hq a).mpr ha,
        E b, (mem_localK1_splitLocGLEquiv_iff F 𝔫 hram1 hq b).mpr hb, by simp [map_mul]⟩
  exact if_congr hiff rfl rfl

theorem localConvPow_localHeckeK1_splitLocGLEquiv {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {w : New.FinPlace (quadExtField F d)}
    (hram1 : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = (w.below F).q) :
    ∀ (n : ℕ) (M : GL (Fin 2) (New.LocField (w.below F))),
      localConvPow w (localK1 (quadExtLevel F d 𝔫) w) (localHeckeK1 (quadExtLevel F d 𝔫) w) n
          (splitLocGLEquiv F hram1 hq M) =
        localConvPow (w.below F) (localK1 𝔫 (w.below F)) (localHeckeK1 𝔫 (w.below F)) n M := by
  let E := splitLocGLEquiv F hram1 hq
  let v := w.below F
  let eQ : (GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v) ≃
      (GL (Fin 2) (New.LocField w) ⧸ localK1 (quadExtLevel F d 𝔫) w) :=
    { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (E x)) fun a b h ↦
        QuotientGroup.eq.mpr (by
          rw [← map_inv, ← map_mul]; exact (mem_localK1_splitLocGLEquiv_iff F 𝔫 hram1 hq _).mpr
            (QuotientGroup.leftRel_apply.mp h))
      invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (E.symm x)) fun a b h ↦
        QuotientGroup.eq.mpr (by
          rw [← map_inv, ← map_mul]
          exact (mem_localK1_splitLocGLEquiv_iff F 𝔫 hram1 hq _).mp (by
            simpa [E] using QuotientGroup.leftRel_apply.mp h))
      left_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (E.symm (E x)) = _; simp
      right_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (E (E.symm x)) = _; simp }
  intro n
  induction n with
  | zero =>
    intro M; simp only [localConvPow, mem_localK1_splitLocGLEquiv_iff F 𝔫 hram1 hq]
  | succ n ih =>
    intro M
    change ∑' q : GL (Fin 2) (New.LocField w) ⧸ localK1 (quadExtLevel F d 𝔫) w,
        localHeckeK1 (quadExtLevel F d 𝔫) w q.out *
          localConvPow w (localK1 (quadExtLevel F d 𝔫) w) (localHeckeK1 (quadExtLevel F d 𝔫) w) n
            (q.out⁻¹ * E M) =
      ∑' r : GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v,
        localHeckeK1 𝔫 v r.out *
          localConvPow v (localK1 𝔫 v) (localHeckeK1 𝔫 v) n (r.out⁻¹ * M)
    rw [← eQ.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (localK1 (quadExtLevel F d 𝔫) w) (E r.out)
    have hmk : eQ r = QuotientGroup.mk (s := localK1 (quadExtLevel F d 𝔫) w) (E r.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' r]
      rfl
    have hout : (eQ r).out = E r.out * k.1 := by simpa [hmk] using hk
    rw [hout, (isLocalTestFn_localHeckeK1 (quadExtLevel F d 𝔫) w).2.1 k.1 k.2,
      localHeckeK1_splitLocGLEquiv F 𝔫 hram1 hq r.out,
      show (E r.out * k.1)⁻¹ * E M = k.1⁻¹ * E (r.out⁻¹ * M) by rw [map_mul, map_inv]; group,
      (isLocalTestFn_localConvPow (isLocalTestFn_localHeckeK1 (quadExtLevel F d 𝔫) w) n).1
        k.1⁻¹ ((localK1 _ w).inv_mem k.2), ih (r.out⁻¹ * M)]

end Lib.HilbertGalois
