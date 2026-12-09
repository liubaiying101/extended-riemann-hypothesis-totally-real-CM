module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Simplicity of `B = D ⊗_F E_d`, Rank-1 `B`-Freeness of `L ⊗ ℚ`, and `φ_ℝ`

Proves:
1. Any ring homomorphism from `carayolAlg D E` to a nontrivial ring is injective (`B` is simple).
2. Any `carayolAlg D E`-module of `E`-dimension `4` is free of rank `1` (`B ≃ₗ[B] W`).
3. Any `4g`-dim complex torus `V / L` with an `𝒪_B`-action extends uniquely to a `B`-action,
   making `span_ℚ L` free of rank `1` over `B`, and yielding `φ_ℝ : carayolComplexMatrix F ≃ₗ[ℝ] V`
   intertwining left `B`-multiplication with `carayolRealEmb`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Submodule
open scoped NumberField Matrix Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F]

section SimpleAndRankOne

omit [NumberField F] in
/-- Every ring homomorphism from `carayolAlg D E` to a nontrivial ring is injective. -/
theorem carayolAlg_ringHom_injective {D : QuatAlg F} {E : Type} [Field E] [CharZero E]
    [Algebra F E] {R : Type*} [Ring R] [Nontrivial R] (ρ : carayolAlg D E →+* R) :
    Function.Injective ρ := by
  rw [injective_iff_map_eq_zero]
  let a := algebraMap F E D.a; let b := algebraMap F E D.b
  have ha : a ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.ha
  have hb : b ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.hb
  let i₀ : carayolAlg D E := ⟨0, 1, 0, 0⟩
  let j₀ : carayolAlg D E := ⟨0, 0, 1, 0⟩
  let k₀ : carayolAlg D E := ⟨0, 0, 0, 1⟩
  have hproj (q : carayolAlg D E) (hq : ρ q = 0) : q.re = 0 := by
    let q₁ := q + a⁻¹ • (i₀ * q * i₀)
    have hq₁ : ρ q₁ = 0 := by
      have ha1 : q₁ = q + (⟨a⁻¹, 0, 0, 0⟩ : carayolAlg D E) * (i₀ * q * i₀) := by
        ext <;> simp [q₁, Algebra.smul_def]
      rw [ha1, map_add, map_mul, map_mul, map_mul, hq, mul_zero, zero_mul, mul_zero, add_zero]
    have hq₁_val : q₁ = ⟨2 * q.re, 2 * q.imI, 0, 0⟩ := by
      rcases q with ⟨_, _, _, _⟩; ext <;> simp [q₁, i₀, a] <;> field_simp [show algebraMap F E D.a ≠ 0 from ha] <;> ring
    let q₂ := q₁ + b⁻¹ • (j₀ * q₁ * j₀)
    have hq₂ : ρ q₂ = 0 := by
      have hb1 : q₂ = q₁ + (⟨b⁻¹, 0, 0, 0⟩ : carayolAlg D E) * (j₀ * q₁ * j₀) := by
        ext <;> simp [q₂, Algebra.smul_def]
      rw [hb1, map_add, map_mul, map_mul, map_mul, hq₁, mul_zero, zero_mul, mul_zero, add_zero]
    have hq₂_val : q₂ = ⟨4 * q.re, 0, 0, 0⟩ := by
      dsimp only [q₂]; rw [hq₁_val]; ext <;> simp [j₀, b] <;> field_simp [show algebraMap F E D.b ≠ 0 from hb] <;> ring
    by_contra hne
    have h4ne : (4 * q.re : E) ≠ 0 := mul_ne_zero (by norm_num) hne
    have hinv : (⟨(4 * q.re)⁻¹, 0, 0, 0⟩ : carayolAlg D E) * q₂ = 1 := by
      rw [hq₂_val]
      refine QuaternionAlgebra.ext ?_ (by simp) (by simp) (by simp)
      simp; field_simp [hne]
    have h1 := congrArg ρ hinv; rw [map_mul, hq₂, mul_zero, map_one] at h1
    exact zero_ne_one h1
  intro q hq
  have hi_re : (i₀ * q).re = a * q.imI := by rcases q with ⟨_, _, _, _⟩; simp [i₀, a]
  have hj_re : (j₀ * q).re = b * q.imJ := by rcases q with ⟨_, _, _, _⟩; simp [j₀, b]
  have hk_re : (k₀ * q).re = -a * b * q.imK := by rcases q with ⟨_, _, _, _⟩; simp [k₀, a, b]
  have hr := hproj q hq
  have hi := (mul_eq_zero.mp (hi_re ▸ hproj (i₀ * q) (by rw [map_mul, hq, mul_zero]))).resolve_left ha
  have hj := (mul_eq_zero.mp (hj_re ▸ hproj (j₀ * q) (by rw [map_mul, hq, mul_zero]))).resolve_left hb
  have hk := (mul_eq_zero.mp (hk_re ▸ hproj (k₀ * q) (by rw [map_mul, hq, mul_zero]))).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr ha) hb)
  exact QuaternionAlgebra.ext hr hi hj hk

omit [NumberField F] in
private lemma carayolAlg_finrank_over_E' (D : QuatAlg F) (E : Type) [Field E] [Algebra F E] :
    Module.finrank E (carayolAlg D E) = 4 := by
  let e : carayolAlg D E ≃ₗ[E] (Fin 4 → E) :=
    { toFun q := ![q.re, q.imI, q.imJ, q.imK]
      invFun v := ⟨v 0, v 1, v 2, v 3⟩
      left_inv q := by rcases q with ⟨_, _, _, _⟩; rfl
      right_inv v := by ext i; fin_cases i <;> rfl
      map_add' x y := by ext i; fin_cases i <;> rfl
      map_smul' c x := by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

omit [NumberField F] in
private lemma carayolAlg_add_star {D : QuatAlg F} {E : Type} [Field E] [Algebra F E]
    (x : carayolAlg D E) : x + star x = quatTrd x • (1 : carayolAlg D E) := by
  ext <;> simp [quatTrd, two_mul]

omit [NumberField F] in
private lemma carayolAlg_mul_star {D : QuatAlg F} {E : Type} [Field E] [Algebra F E]
    (x : carayolAlg D E) : x * star x = quatNrd x • (1 : carayolAlg D E) := by
  ext <;> simp [quatNrd] <;> ring

omit [NumberField F] in
private lemma carayolAlg_star_mul {D : QuatAlg F} {E : Type} [Field E] [Algebra F E]
    (x : carayolAlg D E) : star x * x = quatNrd x • (1 : carayolAlg D E) := by
  ext <;> simp [quatNrd] <;> ring

omit [NumberField F] in
private lemma carayolAlg_sq_eq {D : QuatAlg F} {E : Type} [Field E] [Algebra F E]
    (x : carayolAlg D E) : x * x = quatTrd x • x - quatNrd x • (1 : carayolAlg D E) := by
  ext <;> simp [quatTrd, quatNrd] <;> ring

omit [NumberField F] in
private lemma carayolAlg_trd_apply {D : QuatAlg F} {E : Type} [Field E] [Algebra F E]
    (x : carayolAlg D E) : quatTrd x = 2 * x.re := by
  simp [quatTrd]

omit [NumberField F] in
private lemma carayolAlg_re_mul {D : QuatAlg F} {E : Type} [Field E] [Algebra F E]
    (x y : carayolAlg D E) :
    (x * y).re = x.re * y.re + algebraMap F E D.a * x.imI * y.imI +
      algebraMap F E D.b * x.imJ * y.imJ -
      algebraMap F E D.a * algebraMap F E D.b * x.imK * y.imK := by
  simp

omit [NumberField F] in
private lemma carayolAlg_proj_kill {D : QuatAlg F} {E : Type} [Field E] [Algebra F E]
    (f : carayolAlg D E →+ carayolAlg D E)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : E) x, f (c • x) = c • f x)
    (hf_mul : ∀ x y, f (x * y) = x * f y)
    {q : carayolAlg D E} (hq : ∀ y : carayolAlg D E, f (q * y) = 0)
    (y : carayolAlg D E) : f ((⟨4 * q.re, 0, 0, 0⟩ : carayolAlg D E) * y) = 0 := by
  have ha_F : algebraMap F E D.a ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.ha
  have hb_F : algebraMap F E D.b ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.hb
  let a := algebraMap F E D.a; let b := algebraMap F E D.b
  let i₀ : carayolAlg D E := ⟨0, 1, 0, 0⟩; let j₀ : carayolAlg D E := ⟨0, 0, 1, 0⟩
  let q₁ := q + a⁻¹ • (i₀ * q * i₀)
  have hq₁ : ∀ z, f (q₁ * z) = 0 := fun z ↦ by
    dsimp [q₁]
    rw [add_mul, smul_mul_assoc, hf_add, hf_smul, hq, zero_add,
      mul_assoc i₀ q i₀, mul_assoc i₀, hf_mul, mul_assoc q, hq, mul_zero, smul_zero]
  have hq₁_val : q₁ = ⟨2 * q.re, 2 * q.imI, 0, 0⟩ := by
    rcases q with ⟨_, _, _, _⟩; ext <;> simp [q₁, i₀, a] <;> field_simp [ha_F] <;> ring
  let q₂ := q₁ + b⁻¹ • (j₀ * q₁ * j₀)
  have hq₂ : f (q₂ * y) = 0 := by
    dsimp [q₂]
    rw [add_mul, smul_mul_assoc, hf_add, hf_smul, hq₁, zero_add,
      mul_assoc j₀ q₁ j₀, mul_assoc j₀, hf_mul, mul_assoc q₁, hq₁, mul_zero, smul_zero]
  have hq₂_val : q₂ = ⟨4 * q.re, 0, 0, 0⟩ := by
    dsimp [q₂]; rw [hq₁_val]; ext <;> simp [j₀, b] <;> field_simp [hb_F] <;> ring
  rwa [← hq₂_val]

omit [NumberField F] in
/-- Any left `B`-module `W` with `dim_E W = 4` is free of rank `1` over `B`. -/
theorem carayolAlg_module_free_rank_one {D : QuatAlg F} {E : Type} [Field E] [CharZero E]
    [Algebra F E] (W : Type*) [AddCommGroup W] [Module (carayolAlg D E) W] [Module E W]
    [IsScalarTower E (carayolAlg D E) W] [Module.Finite E W] (hdim : Module.finrank E W = 4) :
    ∃ w₀ : W, Function.Bijective (fun b : carayolAlg D E ↦ b • w₀) := by
  let B := carayolAlg D E
  have hfinB : Module.finrank E B = 4 := carayolAlg_finrank_over_E' D E
  have hbij_of_surj (f : B →ₗ[E] W) (hs : Function.Surjective f) : Function.Bijective f :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfinB.trans hdim.symm)).mpr hs, hs⟩
  have hbij_of_inj (f : B →ₗ[E] W) (hi : Function.Injective f) : Function.Bijective f :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfinB.trans hdim.symm)).mp hi⟩
  by_cases hdiv : ∀ b : B, b ≠ 0 → IsUnit b
  · have hnt : Nontrivial W := Module.nontrivial_of_finrank_eq_succ (by omega : Module.finrank E W = 3 + 1)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    let f : B →ₗ[E] W := { toFun b := b • w₀, map_add' _ _ := add_smul _ _ _, map_smul' c b := by simp [smul_assoc] }
    refine ⟨w₀, hbij_of_inj f ((injective_iff_map_eq_zero f).mpr fun b hb ↦ by_contra fun hb0 ↦ ?_)⟩
    obtain ⟨u, rfl⟩ := hdiv b hb0
    have h0 : (u⁻¹.val * u.val) • w₀ = 0 := by
      calc (u⁻¹.val * u.val) • w₀ = u⁻¹.val • (u.val • w₀) := mul_smul u⁻¹.val u.val w₀
        _ = u⁻¹.val • f u.val := rfl
        _ = 0 := by rw [hb, smul_zero]
    rw [Units.inv_mul, one_smul] at h0; exact hw₀ h0
  · push Not at hdiv
    obtain ⟨z, hz0, hz_nu⟩ := hdiv
    have hnrd0 : quatNrd z = 0 := by_contra fun hne ↦ by
      let zi : B := (quatNrd z)⁻¹ • star z
      refine hz_nu ⟨⟨z, zi, ?_, ?_⟩, rfl⟩
      · dsimp [zi]; rw [mul_smul_comm, carayolAlg_mul_star, smul_smul, inv_mul_cancel₀ hne, one_smul]
      · dsimp [zi]; rw [smul_mul_assoc, carayolAlg_star_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hch (x : B) : x * x = quatTrd x • x - quatNrd x • 1 := carayolAlg_sq_eq x
    have hz_sq : z * z = quatTrd z • z := by rw [hch, hnrd0, zero_smul, sub_zero]
    have hadd_st (x : B) : x + star x = quatTrd x • 1 := carayolAlg_add_star x
    have hre_mul := carayolAlg_re_mul (D := D) (E := E)
    have htr_comm (x y : B) : quatTrd (x * y) = quatTrd (y * x) := by
      simp only [carayolAlg_trd_apply, hre_mul]; ring
    have hex_idemp : ∃ e : B, e * e = e ∧ quatTrd e = 1 := by
      by_cases htr : quatTrd z ≠ 0
      · refine ⟨(quatTrd z)⁻¹ • z, ?_, ?_⟩
        · rw [smul_mul_smul_comm, hz_sq, smul_smul, mul_assoc, inv_mul_cancel₀ htr, mul_one]
        · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ htr]
      · have htr0 : quatTrd z = 0 := not_ne_iff.mp htr
        have hz2 : z * z = 0 := by rw [hz_sq, htr0, zero_smul]
        have hstz : star z = -z := by
          have h := hadd_st z; rw [htr0, zero_smul, add_eq_zero_iff_neg_eq] at h; exact h.symm
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : B, quatTrd (z * u₀) ≠ 0 := by
          by_contra! hall
          have ha := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.ha
          have hb := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.hb
          have hr : z.re = 0 := by
            have : (2 : E) * z.re = 0 := by simpa [carayolAlg_trd_apply] using htr0
            exact (mul_eq_zero.mp this).resolve_left two_ne_zero
          have hi : z.imI = 0 := by
            have h0 : 2 * (algebraMap F E D.a * z.imI) = 0 := by
              have := hall ⟨0, 1, 0, 0⟩; rw [carayolAlg_trd_apply, hre_mul] at this
              simpa [hr] using this
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)).resolve_left ha
          have hj : z.imJ = 0 := by
            have h0 : 2 * (algebraMap F E D.b * z.imJ) = 0 := by
              have := hall ⟨0, 0, 1, 0⟩; rw [carayolAlg_trd_apply, hre_mul] at this
              simpa [hr] using this
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)).resolve_left hb
          have hk : z.imK = 0 := by
            have h0 : 2 * (-algebraMap F E D.a * algebraMap F E D.b * z.imK) = 0 := by
              have := hall ⟨0, 0, 0, 1⟩; rw [carayolAlg_trd_apply, hre_mul] at this
              simpa [hr] using this
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)).resolve_left
              (mul_ne_zero (neg_ne_zero.mpr ha) hb)
          exact hz0 (QuaternionAlgebra.ext hr hi hj hk)
        let u := (quatTrd (z * u₀))⁻¹ • u₀
        have htr_zu : quatTrd (z * u) = 1 := by
          dsimp [u]; rw [mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
        have hzu_rel : z * u * z = z := by
          have h1 : z * u + star (z * u) = 1 := by
            have h := hadd_st (z * u); rwa [htr_zu, one_smul] at h
          have h2 := congrArg (· * z) h1
          rw [add_mul, one_mul, star_mul, hstz, mul_assoc (star u), neg_mul, hz2, neg_zero, mul_zero, add_zero] at h2
          exact h2
        refine ⟨u * z, by rw [mul_assoc, ← mul_assoc z u z, hzu_rel], ?_⟩
        rw [htr_comm u z, htr_zu]
    obtain ⟨e, he_sq, he_tr⟩ := hex_idemp
    have hst_e : star e = 1 - e := by
      have h := hadd_st e; rw [he_tr, one_smul] at h; exact eq_sub_of_add_eq' h
    have he_one_sub : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he_sq, sub_self]
    have hone_sub_e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he_sq, sub_self]
    have he_sand (y : B) : e * y * e = quatTrd (y * e) • e := by
      have h1 := hadd_st (y * e)
      have h2 := congrArg (e * ·) h1
      rw [mul_add, mul_smul_comm, mul_one, star_mul, hst_e, ← mul_assoc e (1 - e) (star y), he_one_sub, zero_mul, add_zero] at h2
      simpa [mul_assoc] using h2
    have hone_sand (y : B) : (1 - e) * y * (1 - e) = quatTrd (y * (1 - e)) • (1 - e) := by
      have h1 := hadd_st (y * (1 - e))
      have h2 := congrArg ((1 - e) * ·) h1
      have hst1 : star (1 - e) = e := by rw [star_sub, star_one, hst_e]; abel
      rw [mul_add, mul_smul_comm, mul_one, star_mul, hst1, ← mul_assoc (1 - e) e (star y), hone_sub_e, zero_mul, add_zero] at h2
      simpa [mul_assoc] using h2
    have he_ne0 : e ≠ 0 := fun h ↦ by simp [h] at he_tr
    have h1e_ne0 : 1 - e ≠ 0 := fun h ↦ by
      have ht := congrArg quatTrd h
      have h1tr : quatTrd (1 : B) = 2 := by change 2 * (1 : carayolAlg D E).re = 2; simp
      rw [map_sub, h1tr, he_tr, map_zero] at ht; norm_num at ht
    have ha_F : algebraMap F E D.a ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.ha
    have hb_F : algebraMap F E D.b ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr D.hb
    let a := algebraMap F E D.a; let b := algebraMap F E D.b
    let i₀ : carayolAlg D E := ⟨0, 1, 0, 0⟩; let j₀ : carayolAlg D E := ⟨0, 0, 1, 0⟩
    obtain ⟨x, hx⟩ : ∃ x : B, e * x * (1 - e) ≠ 0 := by
      by_contra! hall
      let f : B →+ B := ⟨⟨fun x ↦ x * (1 - e), zero_mul _⟩, fun _ _ ↦ add_mul _ _ _⟩
      have hf_sm : ∀ (c : E) x, f (c • x) = c • f x := fun c x ↦ smul_mul_assoc c x (1 - e)
      have hf_mul : ∀ x y, f (x * y) = x * f y := fun x y ↦ mul_assoc x y (1 - e)
      have hq (y : B) : f (e * y) = 0 := by simpa [f] using hall y
      have h4 := carayolAlg_proj_kill f (fun _ _ ↦ add_mul _ _ _) hf_sm hf_mul hq 1
      have h4_val : (⟨4 * e.re, 0, 0, 0⟩ : carayolAlg D E) * 1 = (4 * e.re : E) • (1 : carayolAlg D E) := by
        rw [mul_one]; exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
      have he_re : 4 * e.re = 2 := by
        have ht : quatTrd e = 2 * e.re := carayolAlg_trd_apply e
        calc 4 * e.re = 2 * (2 * e.re) := by ring
          _ = 2 * quatTrd e := by rw [← ht]
          _ = 2 := by rw [he_tr, mul_one]
      have h4_ne : (4 * e.re : E) ≠ 0 := by rw [he_re]; exact two_ne_zero
      rw [h4_val, hf_sm, show f 1 = 1 - e from by dsimp [f]; exact one_mul (1 - e)] at h4
      exact h1e_ne0 ((smul_eq_zero.mp h4).resolve_left h4_ne)
    let u := e * x * (1 - e)
    have hue : u * e = 0 := by dsimp [u]; rw [mul_assoc, hone_sub_e, mul_zero]
    have heu : e * u = u := by dsimp [u]; rw [← mul_assoc, ← mul_assoc, he_sq]
    have h1e_sq : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, hone_sub_e, sub_zero]
    have hu1e : u * (1 - e) = u := by dsimp [u]; rw [mul_assoc (e * x), h1e_sq]
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : B, quatTrd (u * u₀) ≠ 0 := by
      by_contra! hall
      have htr0 : quatTrd u = 0 := by simpa using hall 1
      have hr : u.re = 0 := (mul_eq_zero.mp (by simpa [carayolAlg_trd_apply] using htr0)).resolve_left two_ne_zero
      have hi : u.imI = 0 := by
        have h0 : 2 * (a * u.imI) = 0 := by
          have := hall i₀; rw [carayolAlg_trd_apply, hre_mul] at this; simpa [i₀, a, hr] using this
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)).resolve_left ha_F
      have hj : u.imJ = 0 := by
        have h0 : 2 * (b * u.imJ) = 0 := by
          have := hall j₀; rw [carayolAlg_trd_apply, hre_mul] at this; simpa [j₀, b, hr] using this
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)).resolve_left hb_F
      have hk : u.imK = 0 := by
        have h0 : 2 * (-a * b * u.imK) = 0 := by
          have := hall ⟨0, 0, 0, 1⟩; rw [carayolAlg_trd_apply, hre_mul] at this; simpa [a, b, hr] using this
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr ha_F) hb_F)
      exact hx (QuaternionAlgebra.ext hr hi hj hk)
    let y := (quatTrd (u * u₀))⁻¹ • u₀
    have htr_uy : quatTrd (u * y) = 1 := by
      dsimp [y]; rw [mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
    let v := (1 - e) * y * e
    have huv : u * v = e := by
      have h1 : u * v = e * (u * y) * e := by
        calc u * v = u * (1 - e) * y * e := by dsimp [v]; simp only [mul_assoc]
          _ = u * y * e := by rw [hu1e]
          _ = (e * u) * y * e := by rw [heu]
          _ = e * (u * y) * e := by simp only [mul_assoc]
      have htr_uye : quatTrd (u * y * e) = 1 := by
        rw [htr_comm (u * y) e, ← mul_assoc, heu, htr_uy]
      rw [h1, he_sand, htr_uye, one_smul]
    have hvu : v * u = 1 - e := by
      have h1 : v * u = (1 - e) * (y * u) * (1 - e) := by
        calc v * u = (1 - e) * (y * (e * u)) := by dsimp [v]; simp only [mul_assoc]
          _ = (1 - e) * (y * u) := by rw [heu]
          _ = (1 - e) * (y * (u * (1 - e))) := by rw [hu1e]
          _ = (1 - e) * (y * u) * (1 - e) := by simp only [mul_assoc]
      have htr_yu1e : quatTrd (y * u * (1 - e)) = 1 := by
        rw [mul_assoc y u (1 - e), hu1e, htr_comm y u, htr_uy]
      rw [h1, hone_sand, htr_yu1e, one_smul]
    have hsm_comm (c : E) (q : B) (w : W) : q • (c • w) = c • (q • w) := by
      rw [← algebraMap_smul B c w, ← algebraMap_smul B c (q • w), ← mul_smul, ← mul_smul, Algebra.commutes]
    let We : Submodule E W :=
      { carrier := {w | e • w = w}, zero_mem' := smul_zero _,
        add_mem' := fun ha hb ↦ by show e • (_ + _) = _; rw [smul_add, ha, hb],
        smul_mem' := fun c w hw ↦ by change e • (c • w) = c • w; rw [hsm_comm, hw] }
    let W1e : Submodule E W :=
      { carrier := {w | (1 - e) • w = w}, zero_mem' := smul_zero _,
        add_mem' := fun ha hb ↦ by show (1 - e) • (_ + _) = _; rw [smul_add, ha, hb],
        smul_mem' := fun c w hw ↦ by change (1 - e) • (c • w) = c • w; rw [hsm_comm, hw] }
    have hv_mem (w : W) : v • w ∈ W1e := by
      change (1 - e) • (v • w) = v • w
      rw [← mul_smul]; dsimp [v]; rw [← mul_assoc, ← mul_assoc, h1e_sq]
    have hu_mem (w : W) : u • w ∈ We := by
      change e • (u • w) = u • w; rw [← mul_smul, heu]
    let φ12 : We ≃ₗ[E] W1e :=
      { toFun w := ⟨v • w.1, hv_mem w.1⟩
        invFun w' := ⟨u • w'.1, hu_mem w'.1⟩
        left_inv w := Subtype.ext (by change u • (v • w.1) = w.1; rw [← mul_smul, huv]; exact w.2)
        right_inv w' := Subtype.ext (by change v • (u • w'.1) = w'.1; rw [← mul_smul, hvu]; exact w'.2)
        map_add' _ _ := Subtype.ext (smul_add _ _ _)
        map_smul' c w := Subtype.ext (by change v • (c • w.1) = c • (v • w.1); rw [hsm_comm]) }
    have hsplit_W : IsCompl We W1e := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]; refine ⟨eq_bot_iff.mpr fun w hw ↦ ?_, eq_top_iff.mpr fun w _ ↦ ?_⟩
      · change w ∈ We ∧ w ∈ W1e at hw
        have h1 : e • ((1 - e) • w) = w := by rw [hw.2, hw.1]
        rw [← mul_smul, he_one_sub, zero_smul] at h1; exact h1.symm
      · rw [show w = e • w + (1 - e) • w from by rw [← add_smul, add_sub_cancel, one_smul]]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (by change e • (e • w) = e • w; rw [← mul_smul, he_sq]))
          (Submodule.mem_sup_right (by change (1 - e) • ((1 - e) • w) = (1 - e) • w; rw [← mul_smul, h1e_sq]))
    have hfin_eq : Module.finrank E We = Module.finrank E W1e := φ12.finrank_eq
    have hfin_sum : Module.finrank E We + Module.finrank E W1e = Module.finrank E W := by
      have h := (Submodule.finrank_sup_add_finrank_inf_eq We W1e).symm
      rwa [hsplit_W.sup_eq_top, hsplit_W.inf_eq_bot, finrank_top E W, finrank_bot E W, add_zero] at h
    rw [hdim, hfin_eq] at hfin_sum
    have hfin_We : Module.finrank E We = 2 := by omega
    let bWe : Module.Basis (Fin 2) E We := Module.finBasisOfFinrankEq E We hfin_We
    let w₁ := bWe 0; let w₂ := bWe 1
    let w₀ : W := w₁.1 + v • w₂.1
    let f : B →ₗ[E] W := { toFun x := x • w₀, map_add' _ _ := add_smul _ _ _, map_smul' c x := by simp [smul_assoc] }
    refine ⟨w₀, hbij_of_surj f (LinearMap.range_eq_top.mp (eq_top_iff.mpr fun w _ ↦ ?_))⟩
    have hw_split : w = e • w + (1 - e) • w := by rw [← add_smul, add_sub_cancel, one_smul]
    have hmem_e : e • w ∈ We := by change e • (e • w) = e • w; rw [← mul_smul, he_sq]
    have hmem_1e : (1 - e) • w ∈ W1e := by change (1 - e) • ((1 - e) • w) = (1 - e) • w; rw [← mul_smul, h1e_sq]
    let a1e := φ12.symm ⟨(1 - e) • w, hmem_1e⟩
    have hrepr1 : ∃ c₀ c₁ : E, e • w = c₀ • w₁.1 + c₁ • w₂.1 := by
      let y1 : We := ⟨e • w, hmem_e⟩
      refine ⟨bWe.repr y1 0, bWe.repr y1 1, ?_⟩
      have hb := bWe.sum_repr y1
      rw [Fin.sum_univ_two] at hb
      exact (congrArg Subtype.val hb).symm
    have hrepr2 : ∃ d₀ d₁ : E, (1 - e) • w = d₀ • (v • w₁.1) + d₁ • (v • w₂.1) := by
      refine ⟨bWe.repr a1e 0, bWe.repr a1e 1, ?_⟩
      have hb := congrArg (fun t : We ↦ (φ12 t).1) (bWe.sum_repr a1e)
      have hs' : (1 - e) • w = (φ12 a1e).1 := by simp [a1e]
      rw [hs', ← hb, map_sum, Fin.sum_univ_two]; simp [φ12, w₁, w₂]
    obtain ⟨c₀, c₁, hc⟩ := hrepr1; obtain ⟨d₀, d₁, hd⟩ := hrepr2
    have hev : e * v = 0 := by dsimp [v]; rw [← mul_assoc, ← mul_assoc, he_one_sub, zero_mul, zero_mul]
    have hfe : f e = w₁.1 := by
      dsimp [f, w₀]; rw [smul_add, w₁.2, ← mul_smul, hev, zero_smul, add_zero]
    have hfu : f u = w₂.1 := by
      dsimp [f, w₀]; rw [smul_add, show u • w₁.1 = 0 by rw [← w₁.2, ← mul_smul, hue, zero_smul],
        zero_add, ← mul_smul, huv, w₂.2]
    have hfve : f (v * e) = v • w₁.1 := by
      dsimp [f, w₀]; rw [smul_add, mul_smul v e w₁.1, w₁.2, ← mul_smul (v * e) v w₂.1,
        mul_assoc v e v, hev, mul_zero, zero_smul, add_zero]
    have hf1e : f (1 - e) = v • w₂.1 := by
      dsimp [f, w₀]; rw [smul_add, show (1 - e) • w₁.1 = 0 by rw [← w₁.2, ← mul_smul, hone_sub_e, zero_smul],
        zero_add, hv_mem w₂.1]
    rw [hw_split, hc, hd, ← hfve, ← hf1e, ← hfe, ← hfu]
    rw [← map_smul f, ← map_smul f, ← map_smul f, ← map_smul f, ← map_add f, ← map_add f, ← map_add f]
    exact ⟨_, rfl⟩

end SimpleAndRankOne

end Lib.HilbertGalois.Carayol
