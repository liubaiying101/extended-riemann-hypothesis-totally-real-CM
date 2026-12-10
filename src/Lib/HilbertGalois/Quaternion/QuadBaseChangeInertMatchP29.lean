module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP28
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP14
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma inert_resField_galois {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    let v := w.below F
    let resIncl := inertResIncl hd h2 hσ hwσ hinert
    let resSigma := inertResSigma (F := F) hwσ
    (∀ y : New.ResField w, resSigma y = y ^ v.q) ∧
    (∀ y : New.ResField w, resSigma y = y ↔ y ∈ Set.range resIncl) ∧
    (∃ θ : New.LocInt w,
      (∀ a b : New.LocField v,
        Valued.v (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a +
          New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b * θ.1) =
          max (Valued.v a) (Valued.v b)) ∧
      (∀ z : New.LocField w, ∃ a b : New.LocField v,
        z = New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a +
          New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b * θ.1) ∧
      Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ θ.1 - θ.1) = 1 ∧
      (∀ y : New.ResField w, ∃ a b : New.ResField v,
        y = resIncl a + resIncl b * New.residueOrZero θ.1)) := by
  intro v resIncl resSigma
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  obtain ⟨θ, hval, hspan_F, _⟩ := inert_locInt_basis hd h2 hσ hwσ hinert
  let θ_bar : New.ResField w := New.residueOrZero θ.1
  have hθ_not_mem : θ_bar ∉ Set.range resIncl := by
    rintro ⟨a_bar, ha⟩
    obtain ⟨a, ha_eq⟩ := IsLocalRing.residue_surjective a_bar
    rw [← New.residueOrZero_coe a] at ha_eq
    rw [← ha_eq, inertResIncl_residueOrZero] at ha
    have hιa : Valued.v (ι a.1) ≤ 1 := by rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact a.2
    have hsub_le : Valued.v (θ.1 - ι a.1) ≤ 1 := Valued.v.map_sub_le θ.2 hιa
    have hsub_lt : Valued.v (θ.1 - ι a.1) < 1 := by
      refine (New.residueOrZero_eq_zero_iff_lt hsub_le).mp ?_
      rw [residueOrZero_sub_of_le θ.2 hιa]
      change θ_bar - New.residueOrZero (ι a.1) = 0
      rw [← ha, sub_self]
    have hval1 := hval (-a.1) 1
    rw [map_neg, map_one, one_mul, map_one] at hval1
    rw [show -(ι a.1) + θ.1 = θ.1 - ι a.1 from by ring] at hval1
    have h1le : (1 : WithZero (Multiplicative ℤ)) ≤ Valued.v (θ.1 - ι a.1) :=
      (le_max_right (Valued.v (-a.1)) 1).trans_eq hval1.symm
    exact not_le_of_gt hsub_lt h1le
  have hbasis_res : ∀ y : New.ResField w, ∃ a b : New.ResField v,
      y = resIncl a + resIncl b * θ_bar := by
    let φ : New.ResField v × New.ResField v → New.ResField w :=
      fun p ↦ resIncl p.1 + resIncl p.2 * θ_bar
    have hinj : Function.Injective φ := by
      intro p₁ p₂ h
      by_cases hb : p₁.2 = p₂.2
      · have ha : resIncl p₁.1 = resIncl p₂.1 := by
          dsimp only [φ] at h
          rw [hb] at h
          exact add_right_cancel h
        exact Prod.ext (resIncl.injective ha) hb
      · exfalso
        apply hθ_not_mem
        refine ⟨(p₁.1 - p₂.1) / (p₂.2 - p₁.2), ?_⟩
        rw [map_div₀, map_sub, map_sub]
        have hne : resIncl p₂.2 - resIncl p₁.2 ≠ 0 :=
          sub_ne_zero.mpr (fun heq ↦ hb (resIncl.injective heq).symm)
        apply mul_left_cancel₀ hne
        rw [mul_div_cancel₀ _ hne]
        dsimp only [φ] at h
        linear_combination h
    let _ := Fintype.ofFinite (New.ResField v)
    let _ := Fintype.ofFinite (New.ResField w)
    have hcard : Fintype.card (New.ResField v × New.ResField v) = Fintype.card (New.ResField w) := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        New.card_ResField, New.card_ResField, hinert, sq]
    intro y
    obtain ⟨⟨a, b⟩, rfl⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩).2 y
    exact ⟨a, b, rfl⟩
  have hθ_sigma_int : Valued.v (σ θ.1) ≤ 1 := by rw [v_locSigma F hwσ]; exact θ.2
  let s_w := θ.1 + σ θ.1
  let p_w := θ.1 * σ θ.1
  have hs_fix : σ s_w = s_w := by
    dsimp only [s_w]; rw [map_add, locSigma_involutive F hσ hwσ, add_comm]
  have hp_fix : σ p_w = p_w := by
    dsimp only [p_w]; rw [map_mul, locSigma_involutive F hσ hwσ, mul_comm]
  obtain ⟨s₀, hs₀⟩ := (fixedPoints_locSigma F hd h2 hσ hwσ s_w).mp hs_fix
  obtain ⟨p₀, hp₀⟩ := (fixedPoints_locSigma F hd h2 hσ hwσ p_w).mp hp_fix
  have hs₀_int : Valued.v s₀ ≤ 1 := by
    rw [← v_locIncl_inert F hd h2 hσ hwσ hinert, hs₀]
    exact Valued.v.map_add_le θ.2 hθ_sigma_int
  have hp₀_int : Valued.v p₀ ≤ 1 := by
    rw [← v_locIncl_inert F hd h2 hσ hwσ hinert, hp₀, map_mul]
    exact mul_le_one' θ.2 hθ_sigma_int
  let s_bar := New.residueOrZero s₀
  let p_bar := New.residueOrZero p₀
  have hsum_bar : θ_bar + resSigma θ_bar = resIncl s_bar := by
    dsimp only [θ_bar, s_bar]
    rw [inertResSigma_residueOrZero hwσ θ, inertResIncl_residueOrZero hd h2 hσ hwσ hinert ⟨s₀, hs₀_int⟩,
      ← residueOrZero_add_of_le θ.2 hθ_sigma_int]
    change New.residueOrZero (θ.1 + σ θ.1) = New.residueOrZero (ι s₀)
    rw [hs₀]
  have hprod_bar : θ_bar * resSigma θ_bar = resIncl p_bar := by
    dsimp only [θ_bar, p_bar]
    rw [inertResSigma_residueOrZero hwσ θ, inertResIncl_residueOrZero hd h2 hσ hwσ hinert ⟨p₀, hp₀_int⟩,
      ← residueOrZero_mul_of_le θ.2 hθ_sigma_int]
    change New.residueOrZero (θ.1 * σ θ.1) = New.residueOrZero (ι p₀)
    rw [hp₀]
  have h2_incl : resIncl (2 : New.ResField v) = (2 : New.ResField w) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  have hθ_sigma_ne : resSigma θ_bar ≠ θ_bar := by
    intro heq
    by_cases h2ne : (2 : New.ResField v) ≠ 0
    · apply hθ_not_mem
      refine ⟨s_bar / 2, ?_⟩
      rw [map_div₀, h2_incl]
      have h2w : (2 : New.ResField w) ≠ 0 := by
        rw [← h2_incl]; exact (map_ne_zero_iff resIncl resIncl.injective).mpr h2ne
      apply mul_left_cancel₀ h2w
      rw [mul_div_cancel₀ _ h2w, ← hsum_bar, heq, two_mul]
    · rw [not_not] at h2ne
      have hsq_p : θ_bar ^ 2 = resIncl p_bar := by
        calc θ_bar ^ 2 = θ_bar * θ_bar := sq θ_bar
          _ = θ_bar * resSigma θ_bar := by rw [heq]
          _ = resIncl p_bar := hprod_bar
      have hsq_inj : Function.Injective (fun x : New.ResField v ↦ x ^ 2) := by
        intro x y hxy
        have hsub : (x - y) ^ 2 = 0 := by
          have h2xy : (2 : New.ResField v) * x * y = 0 := by rw [h2ne, zero_mul, zero_mul]
          have h2y : (2 : New.ResField v) * y ^ 2 = 0 := by rw [h2ne, zero_mul]
          linear_combination hxy - h2xy + h2y
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
      let _ := Fintype.ofFinite (New.ResField v)
      obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hsq_inj) p_bar
      change r ^ 2 = p_bar at hr
      apply hθ_not_mem
      refine ⟨r, ?_⟩
      have hsq0 : (resIncl r - θ_bar) ^ 2 = 0 := by
        have h2w : (2 : New.ResField w) = 0 := by rw [← h2_incl, h2ne, map_zero]
        rw [sub_sq, ← map_pow, hr, hsq_p, show (2 : New.ResField w) * resIncl r * θ_bar = 0 by
          rw [h2w, zero_mul, zero_mul], sub_zero, ← two_mul, h2w, zero_mul]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hθ_diff_v : Valued.v (σ θ.1 - θ.1) = 1 := by
    refine le_antisymm (Valued.v.map_sub_le hθ_sigma_int θ.2) ?_
    by_contra hlt; rw [not_le] at hlt
    have h0 : New.residueOrZero (σ θ.1 - θ.1) = 0 :=
      (New.residueOrZero_eq_zero_iff_lt (le_of_lt hlt)).mpr hlt
    rw [residueOrZero_sub_of_le hθ_sigma_int θ.2, ← inertResSigma_residueOrZero hwσ θ] at h0
    exact hθ_sigma_ne (sub_eq_zero.mp h0)
  let _ := Fintype.ofFinite (New.ResField v)
  let _ := Fintype.ofFinite (New.ResField w)
  let p_ch := ringChar (New.ResField w)
  have hp_ch : Nat.Prime p_ch := by
    refine (CharP.char_is_prime_or_zero (New.ResField w) p_ch).resolve_right fun h0 ↦ ?_
    obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (Nat.cast : ℕ → New.ResField w)
    rcases lt_trichotomy a b with hab | rfl | hab
    · have hcast0 : ((b - a : ℕ) : New.ResField w) = 0 := by
        rw [Nat.cast_sub hab.le, heq, sub_self]
      have hdvd : p_ch ∣ b - a := (CharP.cast_eq_zero_iff (New.ResField w) p_ch _).mp hcast0
      rw [h0, zero_dvd_iff] at hdvd; omega
    · exact hne rfl
    · have hcast0 : ((a - b : ℕ) : New.ResField w) = 0 := by
        rw [Nat.cast_sub hab.le, heq, sub_self]
      have hdvd : p_ch ∣ a - b := (CharP.cast_eq_zero_iff (New.ResField w) p_ch _).mp hcast0
      rw [h0, zero_dvd_iff] at hdvd; omega
  have _ : Fact p_ch.Prime := ⟨hp_ch⟩
  have _ : CharP (New.ResField w) p_ch :=
    (inferInstance : CharP (New.ResField w) (ringChar (New.ResField w)))
  have _ : CharP (New.ResField v) p_ch := by
    refine ⟨fun a ↦ ?_⟩
    rw [← resIncl.injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff (New.ResField w) p_ch]
  obtain ⟨k_ch, _, hk_ch⟩ := FiniteField.card (New.ResField v) p_ch
  have hvq_eq : v.q = p_ch ^ (k_ch : ℕ) := by
    rw [← New.card_ResField v, Nat.card_eq_fintype_card, hk_ch]
  let frob : New.ResField w →+* New.ResField w :=
    { toFun := fun y ↦ y ^ v.q
      map_one' := one_pow _
      map_mul' := fun x y ↦ mul_pow x y v.q
      map_zero' := zero_pow (by rw [hvq_eq]; exact pow_ne_zero _ hp_ch.ne_zero)
      map_add' := fun x y ↦ by
        rw [hvq_eq]; exact add_pow_char_pow x y p_ch k_ch }
  have hfrob_incl (a : New.ResField v) : frob (resIncl a) = resIncl a := by
    change (resIncl a) ^ v.q = resIncl a
    rw [← map_pow]
    congr 1
    by_cases ha : a = 0
    · rw [ha, zero_pow (by rw [hvq_eq]; exact pow_ne_zero _ hp_ch.ne_zero)]
    · have hu : (Units.mk0 a ha) ^ (v.q - 1) = 1 := by
        have hcard_u : Fintype.card (New.ResField v)ˣ = v.q - 1 := by
          rw [Fintype.card_units, ← Nat.card_eq_fintype_card, New.card_ResField]
        rw [← hcard_u]
        exact pow_card_eq_one
      have h1 : a ^ (v.q - 1) = 1 := congrArg Units.val hu
      have hq_pos : 1 ≤ v.q := by rw [hvq_eq]; exact Nat.one_le_pow _ _ hp_ch.pos
      calc a ^ v.q = a * a ^ (v.q - 1) := by
            conv_lhs => rw [show v.q = (v.q - 1) + 1 by omega, pow_succ']
        _ = a * 1 := by rw [h1]
        _ = a := mul_one a
  have hfrob_θ : frob θ_bar = resSigma θ_bar := by
    have hpoly : (θ_bar ^ v.q - θ_bar) * (θ_bar ^ v.q - resSigma θ_bar) = 0 := by
      have h1 : θ_bar ^ 2 - resIncl s_bar * θ_bar + resIncl p_bar = 0 := by
        rw [← hsum_bar, ← hprod_bar]; ring
      have h2f := congrArg frob h1
      rw [map_zero, map_add, map_sub, map_pow, map_mul, hfrob_incl, hfrob_incl] at h2f
      change (θ_bar ^ v.q) ^ 2 - resIncl s_bar * (θ_bar ^ v.q) + resIncl p_bar = 0 at h2f
      rw [← hsum_bar, ← hprod_bar] at h2f
      linear_combination h2f
    rcases mul_eq_zero.mp hpoly with h_eq | h_eq
    · exfalso
      let P : Polynomial (New.ResField w) := Polynomial.X ^ v.q - Polynomial.X
      have hq_gt : 1 < v.q := by
        rw [← New.card_ResField v, Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card
      have hX_lt : (Polynomial.X : Polynomial (New.ResField w)).natDegree <
          (Polynomial.X ^ v.q : Polynomial (New.ResField w)).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact hq_gt
      have hP_deg : P.natDegree = v.q := by
        dsimp only [P]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hX_lt, Polynomial.natDegree_X_pow]
      have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
      let f_rt : Option (New.ResField v) → New.ResField w := Option.elim' θ_bar resIncl
      have hf_inj : Function.Injective f_rt := by
        intro o₁ o₂ h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some a => exact absurd h.symm (fun heq ↦ hθ_not_mem ⟨a, heq⟩)
        | some a =>
          cases o₂ with
          | none => exact absurd h (fun heq ↦ hθ_not_mem ⟨a, heq⟩)
          | some b => exact congrArg some (resIncl.injective h)
      have hf_mem : ∀ o : Option (New.ResField v), f_rt o ∈ P.roots := by
        intro o
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        dsimp only [P]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        cases o with
        | none => exact sub_eq_zero.mp h_eq
        | some a => exact hfrob_incl a
      have hsub : (Finset.univ.image f_rt) ⊆ P.roots.toFinset := by
        intro x hx
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr (hf_mem o)
      have hcard_le : v.q + 1 ≤ v.q := by
        calc v.q + 1 = Fintype.card (Option (New.ResField v)) := by
              rw [Fintype.card_option, ← Nat.card_eq_fintype_card, New.card_ResField]
          _ = (Finset.univ.image f_rt).card := by
              rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ = v.q := hP_deg
      omega
    · exact sub_eq_zero.mp h_eq
  have hsigma_eq_pow : ∀ y : New.ResField w, resSigma y = y ^ v.q := by
    intro y
    obtain ⟨a, b, rfl⟩ := hbasis_res y
    change resSigma (resIncl a + resIncl b * θ_bar) = frob (resIncl a + resIncl b * θ_bar)
    rw [map_add, map_mul, map_add, map_mul, inertResSigma_comp_incl, inertResSigma_comp_incl,
      hfrob_incl, hfrob_incl, hfrob_θ]
  refine ⟨hsigma_eq_pow, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩,
    ⟨θ, hval, hspan_F, hθ_diff_v, hbasis_res⟩⟩
  · obtain ⟨a, b, rfl⟩ := hbasis_res y
    rw [map_add, map_mul, inertResSigma_comp_incl, inertResSigma_comp_incl] at hy
    have hmul0 : resIncl b * (resSigma θ_bar - θ_bar) = 0 := by linear_combination hy
    rcases mul_eq_zero.mp hmul0 with hb0 | hdiff0
    · have hb : b = 0 := resIncl.injective (by simpa using hb0)
      rw [hb, map_zero, zero_mul, add_zero]
      exact ⟨a, rfl⟩
    · exact absurd (sub_eq_zero.mp hdiff0) hθ_sigma_ne
  · rintro ⟨a, rfl⟩
    exact inertResSigma_comp_incl hd h2 hσ hwσ hinert a

noncomputable def inertResNorm {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) :
    (New.ResField w)ˣ →* (New.ResField (w.below F))ˣ :=
  let resIncl := inertResIncl hd h2 hσ hwσ hinert
  let resSigma := inertResSigma (F := F) hwσ
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  let normFun (u : (New.ResField w)ˣ) : New.ResField (w.below F) :=
    ((hgal.2.1 (u.1 * resSigma u.1)).mp (by rw [map_mul, inertResSigma_sq hσ hwσ, mul_comm])).choose
  have hnormSpec (u : (New.ResField w)ˣ) : resIncl (normFun u) = u.1 * resSigma u.1 :=
    ((hgal.2.1 (u.1 * resSigma u.1)).mp (by rw [map_mul, inertResSigma_sq hσ hwσ, mul_comm])).choose_spec
  { toFun := fun u ↦
      have hr_ne : normFun u ≠ 0 := fun h0 ↦ by
        have hr := hnormSpec u
        rw [h0, map_zero] at hr
        rcases mul_eq_zero.mp hr.symm with h1 | h2'
        · exact u.ne_zero h1
        · exact u.ne_zero (by
            have := congrArg resSigma h2'
            rwa [map_zero, inertResSigma_sq hσ hwσ] at this)
      Units.mk0 (normFun u) hr_ne
    map_one' := Units.ext <| resIncl.injective <| by
      change resIncl (normFun 1) = resIncl 1
      rw [hnormSpec 1, Units.val_one, map_one, mul_one, map_one]
    map_mul' := fun x y ↦ Units.ext <| resIncl.injective <| by
      change resIncl (normFun (x * y)) = resIncl (normFun x * normFun y)
      rw [map_mul, hnormSpec (x * y), hnormSpec x, hnormSpec y, Units.val_mul, map_mul]
      ring }

lemma inertResNorm_spec {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2) (u : (New.ResField w)ˣ) :
    inertResIncl hd h2 hσ hwσ hinert (inertResNorm hd h2 hσ hwσ hinert u).1 =
      u.1 * inertResSigma (F := F) hwσ u.1 := by
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  have hfix : inertResSigma (F := F) hwσ (u.1 * inertResSigma (F := F) hwσ u.1) =
      u.1 * inertResSigma (F := F) hwσ u.1 := by
    rw [map_mul, inertResSigma_sq hσ hwσ, mul_comm]
  exact ((hgal.2.1 _).mp hfix).choose_spec

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
