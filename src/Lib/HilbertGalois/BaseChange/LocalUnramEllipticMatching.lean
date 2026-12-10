module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticDescent
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramOrbital
import Lib.HilbertGalois.BaseChange.LocalUnramOrbitalMatch
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Inert unramified fundamental lemma: regular elliptic case

Proves `unramified_unit_elliptic_matching`: at an inert unramified place `u` (`w.q = u.q ^ p`),
`TO_δ(1_{GL₂(𝓞_w)})` equals `O_γ(1_{GL₂(𝓞_u)})` when `2 p ∣ v_u(det γ)` (via fixed-point
counting on the `Gal(L_w/F_u)`-action on the Bruhat–Tits tree of `PGL₂(L_w)`) and `0` otherwise
(handling the `p = 2`, `v_u(det γ) ≡ 2 (mod 4)` case cleanly!).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramEllipticMatching

open Matrix (GeneralLinearGroup)

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma v_pow_eq_one_iff {a : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : 0 < n) (ha : a ^ n = 1) : a = 1 := by
  have ha0 : a ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, zero_pow hn.ne'] at ha)
  rw [← WithZero.exp_log ha0] at ha ⊢; rw [← WithZero.exp_nsmul, WithZero.exp_eq_one, nsmul_eq_mul] at ha
  rw [(mul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr hn.ne'), WithZero.exp_zero]

private lemma det_map_gl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    (GeneralLinearGroup.map f g).val.det = f g.val.det := by simp [Matrix.det_fin_two]

private lemma gl_conj_det {R : Type*} [CommRing R] (x δ : GL (Fin 2) R) : (x⁻¹ * δ * x).val.det = δ.val.det := by
  change (GeneralLinearGroup.det (x⁻¹ * δ * x)).val = _
  rw [map_mul, map_mul, map_inv, mul_comm _ (GeneralLinearGroup.det δ), mul_assoc, inv_mul_cancel, mul_one]; rfl

private lemma v_inv_scalar_mul_det {E : Type} [Field E] [NumberField E] {v : New.FinPlace E}
    (z : (New.LocField v)ˣ) (g : GL (Fin 2) (New.LocField v)) :
    Valued.v ((GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g).val.det = (Valued.v z.val ^ 2)⁻¹ * Valued.v g.val.det := by
  change Valued.v (GeneralLinearGroup.det ((GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g)).val = _
  rw [map_mul, map_inv, GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_mul,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Valuation.map_mul, map_inv₀, map_pow]; rfl

private lemma v_twisted_conj_det {w : New.FinPlace L} (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (x δ : GL (Fin 2) (New.LocField w)) :
    Valued.v (x⁻¹ * δ * GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) x).val.det = Valued.v δ.val.det := by
  change Valued.v (GeneralLinearGroup.det (x⁻¹ * δ * GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) x)).val = _
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
  change Valued.v ((x.val.det)⁻¹ * δ.val.det * (GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) x).val.det) = _
  rw [det_map_gl, Valuation.map_mul, Valuation.map_mul, map_inv₀, unram_v_sigma σ hw_fix,
    mul_comm (Valued.v x.val.det)⁻¹, mul_assoc, inv_mul_cancel₀ (by simp [x.det_ne_zero]), mul_one]

private lemma map_scalar_gl {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : Rˣ) :
    GeneralLinearGroup.map (n := Fin 2) f (GeneralLinearGroup.scalar (Fin 2) z) =
      GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom z) := by
  ext i j; by_cases hij : i = j <;> simp [GeneralLinearGroup.coe_scalar, hij]

private lemma mem_maxCompact_of_mem_sup_of_v_det_eq_one {E : Type} [Field E] [NumberField E]
    {v : New.FinPlace E} {g : GL (Fin 2) (New.LocField v)}
    (hg : g ∈ locCenter v ⊔ locMaxCompact v) (hdet : Valued.v g.val.det = 1) : g ∈ locMaxCompact v := by
  obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff g).mp hg
  have hz_det := ((locMaxCompact_mem_iff _).mp hz).2
  rw [v_inv_scalar_mul_det, hdet, mul_one, inv_eq_one] at hz_det
  have hz1 : Valued.v z.val = 1 := v_pow_eq_one_iff (by norm_num) hz_det
  have hsc : GeneralLinearGroup.scalar (Fin 2) z ∈ locMaxCompact v := by
    rw [locMaxCompact_mem_iff]; refine ⟨fun i j ↦ ?_, by simp [GeneralLinearGroup.coe_scalar, hz1]⟩
    by_cases hij : i = j <;> simp [GeneralLinearGroup.coe_scalar, hij, hz1]
  rw [← show GeneralLinearGroup.scalar (Fin 2) z * ((GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) = g by group]
  exact mul_mem hsc hz

private lemma map_sigma_comp_incl {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (x : GL (Fin 2) (New.LocField u)) :
    GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) (GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x) =
      GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x := by
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, unram_locMap_sigma_comp_incl hw σ hw_fix]

private lemma map_sigma_pow {w : New.FinPlace L} {p : ℕ} (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (h : GL (Fin 2) (New.LocField w)) :
    GeneralLinearGroup.map ((New.locMap σ.toRingHom hw_fix) ^ p) h = h := by
  rw [unram_locMap_sigma_pow σ hσ_ord hw_fix]; change GeneralLinearGroup.map (RingHom.id _) h = h; simp

private lemma localNormAt_incl_pow {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L)
    (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (z : (New.LocField u)ˣ) :
    localNormAt hw (Units.map (New.locMap (algebraMap F L) hw).toMonoidHom z) = z ^ p := by
  apply Units.ext; apply (New.locMap (algebraMap F L) hw).injective
  rw [unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix]
  have hfix : ∀ n (y : New.LocField u), ((New.locMap σ.toRingHom hw_fix) ^ n) (New.locMap (algebraMap F L) hw y) =
      New.locMap (algebraMap F L) hw y := fun n y ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; exact RingHom.congr_fun (unram_locMap_sigma_comp_incl hw σ hw_fix) y
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [Finset.prod_congr rfl (fun i _ ↦ hfix i z.val), Finset.prod_const, Finset.card_range, Units.val_pow_eq_pow_val, map_pow]

private lemma locTwistedNorm_scalar_incl_mul {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (z : (New.LocField u)ˣ) (n : ℕ) (δ : GL (Fin 2) (New.LocField w)) :
    let ι := New.locMap (algebraMap F L) hw
    locTwistedNorm (New.locMap σ.toRingHom hw_fix) n (GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom z) * δ) =
      GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom (z ^ n)) * locTwistedNorm (New.locMap σ.toRingHom hw_fix) n δ := by
  intro ι; set σ_loc := New.locMap σ.toRingHom hw_fix; set S := GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom z)
  induction n with | zero => simp [locTwistedNorm] | succ n ih =>
    set S_n := GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom (z ^ n))
    have h1 : GeneralLinearGroup.map σ_loc S_n = S_n := by dsimp only [S_n]; rw [← map_scalar_gl ι (z ^ n), map_sigma_comp_incl]
    calc locTwistedNorm σ_loc (n + 1) (S * δ) = (S * δ) * GeneralLinearGroup.map σ_loc (S_n * locTwistedNorm σ_loc n δ) := by rw [locTwistedNorm, ih]
      _ = S * (δ * S_n) * GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc n δ) := by rw [map_mul, h1]; group
      _ = S * (S_n * δ) * GeneralLinearGroup.map σ_loc (locTwistedNorm σ_loc n δ) := by
          rw [← GeneralLinearGroup.scalar_commute (Units.map ι.toMonoidHom (z ^ n)) δ]
      _ = GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom (z ^ (n + 1))) * locTwistedNorm σ_loc (n + 1) δ := by
          dsimp only [S, S_n]; rw [pow_succ', map_mul, map_mul, locTwistedNorm]; group

private lemma unramified_unit_elliptic_matching_det_one {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p) (hw_inert : w.q = u.q ^ p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (ω_u : (New.LocField u)ˣ →* ℂˣ) (hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → ω_u z = 1)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hdet : Valued.v γ.val.det = 1) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0) :
    let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
    localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ) (locTwistedCompactModCenter σ_loc δ) (locMaxCompact w)
      (localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1) δ =
    localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (locMaxCompact u)
      (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ := by
  intro σ_loc
  set ι : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  set Φ := localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1
  set φ := localDoubleCosetTestFn ω_u (locMaxCompact u) 1
  obtain ⟨M, a, d, _, hM_tr, hM_det, ha, hγ_eq, hmax⟩ := elliptic_exists_maximal_order_gen γ hdet hreg hellip
  have hdescent : ∃ (g : GL (Fin 2) (New.LocField w)) (c r : New.LocField w), Valued.v c ≤ 1 ∧ Valued.v r ≤ 1 ∧
      locTwistedNorm σ_loc p (g⁻¹ * δ * GeneralLinearGroup.map σ_loc g) = GeneralLinearGroup.map ι γ ∧
      (g⁻¹ * δ * GeneralLinearGroup.map σ_loc g).val =
        c • (1 : Matrix (Fin 2) (Fin 2) _) + (ι ((New.uniformizer u).val ^ d) * r) • M.map ι := by
    by_cases hsplit : ∃ μ : New.LocField w, μ ^ 2 - ι γ.val.trace * μ + ι γ.val.det = 0
    · exact elliptic_exists_twisted_conj_split hw hp hdeg hw_inert σ hσ_ord hw_fix γ δ hnorm hdet hreg hellip hsplit M a d hM_tr hM_det ha hγ_eq hmax
    · push Not at hsplit
      exact elliptic_exists_twisted_conj_inert hw hp hdeg hw_inert σ hσ_ord hw_fix γ δ hnorm hdet hreg hellip hsplit M a d hM_tr hM_det ha hγ_eq hmax
  obtain ⟨g, c, r, hc, hr, hN_eq, hδ₀_eq⟩ := hdescent
  generalize hδ₀_def : g⁻¹ * δ * GeneralLinearGroup.map σ_loc g = δ₀ at hN_eq hδ₀_eq
  rw [← unram_localTwistedOrbitalSum_twisted_conj σ_loc (locMaxCompact w) Φ
    (unram_testFn_unit_twisted_conj hw hw_inert σ hw_fix ω_u hω_unram) δ g, hδ₀_def]
  have hv_incl := unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix
  have hv_δ₀_det : Valued.v δ₀.val.det = 1 := by
    have h1 := unram_locTwistedNorm_det hw hp hdeg σ hσ_ord hw_fix δ₀; rw [hN_eq, det_map_gl] at h1
    have h2 : Valued.v (localNormAt hw (GeneralLinearGroup.det δ₀)).val = 1 := by rw [← hv_incl, h1, hv_incl, hdet]
    rw [unram_v_localNormAt hw hw_inert] at h2; exact v_pow_eq_one_iff hp.pos h2
  have hγ_map : (GeneralLinearGroup.map ι γ).val = (ι a) • (1 : Matrix (Fin 2) (Fin 2) _) +
      ι ((New.uniformizer u).val ^ d) • M.map ι := by
    ext i j; simp [congrFun (congrFun hγ_eq i) j, Matrix.one_apply]; split_ifs <;> simp
  have hH : locTwistedCentralizer σ_loc δ₀ = (locCentralizer γ).map (GeneralLinearGroup.map ι) := by
    ext h; rw [Subgroup.mem_map]; constructor
    · intro hh; change h⁻¹ * δ₀ * GeneralLinearGroup.map σ_loc h = δ₀ at hh
      have hconj_N := unram_locTwistedNorm_conj σ_loc p h δ₀; rw [hh, hN_eq, map_sigma_pow σ hσ_ord hw_fix] at hconj_N
      have hcomm_γ : h.val * (GeneralLinearGroup.map ι γ).val = (GeneralLinearGroup.map ι γ).val * h.val :=
        (congrArg Units.val (show GeneralLinearGroup.map ι γ * h = h * GeneralLinearGroup.map ι γ by
          calc _ = h * (h⁻¹ * GeneralLinearGroup.map ι γ * h) := by group
            _ = _ := by rw [← hconj_N])).symm
      have hreg_w : (GeneralLinearGroup.map ι γ).val.trace ^ 2 ≠ 4 * (GeneralLinearGroup.map ι γ).val.det := by
        rw [show (GeneralLinearGroup.map ι γ).val.trace = ι γ.val.trace by simp [Matrix.trace_fin_two], det_map_gl]
        exact fun heq ↦ hreg (ι.injective (by simpa [map_pow, map_mul, map_ofNat] using heq))
      obtain ⟨s, t, hh_span⟩ := (regular_centralizer_eq_span (GeneralLinearGroup.map ι γ) hreg_w h.val).mp hcomm_γ
      have hcomm_δ₀ : h * δ₀ = δ₀ * h := by
        ext : 1; rw [Units.val_mul, Units.val_mul, hh_span, hγ_map, hδ₀_eq,
          show s • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + t • ((ι a) • 1 + ι ((New.uniformizer u).val ^ d) • M.map ι) =
            (s + t * ι a) • 1 + (t * ι ((New.uniformizer u).val ^ d)) • M.map ι by rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, mul_comm]; abel
      have hfix_h : GeneralLinearGroup.map σ_loc h = h := by
        have hcomm_inv : δ₀ * h⁻¹ = h⁻¹ * δ₀ := by
          calc δ₀ * h⁻¹ = h⁻¹ * (h * δ₀) * h⁻¹ := by group
            _ = h⁻¹ * (δ₀ * h) * h⁻¹ := by rw [hcomm_δ₀]
            _ = h⁻¹ * δ₀ := by group
        exact (inv_mul_eq_one.mp (mul_left_cancel (show δ₀ * (h⁻¹ * GeneralLinearGroup.map σ_loc h) = δ₀ * 1 by
          rw [← mul_assoc, hcomm_inv, hh, mul_one]))).symm
      have hentry : ∀ i j : Fin 2, ∃ x : New.LocField u, ι x = h.val i j := fun i j ↦
        (unram_fixedField_eq_range hw hp hdeg hw_inert σ hσ_ord hw_fix (h.val i j)).mp ((GeneralLinearGroup.ext_iff _ _).mp hfix_h i j)
      let H₀ : Matrix (Fin 2) (Fin 2) (New.LocField u) := Matrix.of fun i j ↦ (hentry i j).choose
      have hH₀_map : H₀.map ι = h.val := Matrix.ext fun i j ↦ (hentry i j).choose_spec
      have hH₀_det : H₀.det ≠ 0 := fun h0 ↦ h.det_ne_zero (by
        rw [← hH₀_map, show (H₀.map ι).det = ι H₀.det by simp [Matrix.det_fin_two], h0, map_zero])
      let h₀ := GeneralLinearGroup.mkOfDetNeZero H₀ hH₀_det
      have hh₀_map : GeneralLinearGroup.map ι h₀ = h := GeneralLinearGroup.ext fun i j ↦ (hentry i j).choose_spec
      exact ⟨h₀, GeneralLinearGroup.ext fun i j ↦ ι.injective ((GeneralLinearGroup.ext_iff _ _).mp
        (show GeneralLinearGroup.map ι (h₀⁻¹ * γ * h₀) = GeneralLinearGroup.map ι γ by
          rw [map_mul, map_mul, map_inv, hh₀_map, ← hconj_N]) i j), hh₀_map⟩
    · rintro ⟨h₀, hh₀, rfl⟩
      change (GeneralLinearGroup.map ι h₀)⁻¹ * δ₀ * GeneralLinearGroup.map σ_loc (GeneralLinearGroup.map ι h₀) = δ₀
      rw [map_sigma_comp_incl]
      have hh₀_comm : h₀.val * γ.val = γ.val * h₀.val := (congrArg Units.val (by
        calc γ * h₀ = h₀ * (h₀⁻¹ * γ * h₀) := by group
          _ = h₀ * γ := by rw [hh₀] : γ * h₀ = h₀ * γ)).symm
      have hM_comm_h₀ : h₀.val * M = M * h₀.val := by
        have heq : h₀.val * (a • 1 + ((New.uniformizer u).val ^ d) • M) = (a • 1 + ((New.uniformizer u).val ^ d) • M) * h₀.val := by
          simpa [hγ_eq] using hh₀_comm
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] at heq
        exact smul_right_injective _ (pow_ne_zero d (New.uniformizer u).ne_zero) (add_left_cancel heq)
      have hcomm_δ₀ : GeneralLinearGroup.map ι h₀ * δ₀ = δ₀ * GeneralLinearGroup.map ι h₀ := by
        ext : 1; rw [Units.val_mul, Units.val_mul, hδ₀_eq]
        have hM_map : (GeneralLinearGroup.map ι h₀).val * M.map ι = M.map ι * (GeneralLinearGroup.map ι h₀).val := by
          change h₀.val.map ι * M.map ι = M.map ι * h₀.val.map ι; rw [← Matrix.map_mul, hM_comm_h₀, Matrix.map_mul]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hM_map]
      dsimp only [ι] at hcomm_δ₀; rw [mul_assoc, ← hcomm_δ₀, ← mul_assoc, inv_mul_cancel, one_mul]
  have hT₀ : locTwistedCompactModCenter σ_loc δ₀ = (locCompactModCenter γ).map (GeneralLinearGroup.map ι) := by
    rw [locTwistedCompactModCenter, locCompactModCenter, Subgroup.map_sup]; congr 1
    · ext t; simp only [Subgroup.mem_map, Subgroup.mem_inf]; constructor
      · rintro ⟨⟨z, rfl⟩, ht⟩
        obtain ⟨t₀, ht₀, ht₀_eq⟩ := (hH ▸ ht : GeneralLinearGroup.scalar (Fin 2) z ∈ (locCentralizer γ).map (GeneralLinearGroup.map ι))
        have h00 : t₀.val 0 0 ≠ 0 := fun h0 ↦ z.ne_zero (by
          have := (GeneralLinearGroup.ext_iff _ _).mp ht₀_eq 0 0; simp [GeneralLinearGroup.coe_scalar, h0] at this; exact this.symm)
        let z₀ := Units.mk0 (t₀.val 0 0) h00
        have ht₀_sc : t₀ = GeneralLinearGroup.scalar (Fin 2) z₀ := GeneralLinearGroup.ext fun i j ↦ ι.injective <| by
          have h1 := (GeneralLinearGroup.ext_iff _ _).mp ht₀_eq i j
          have h2 := (GeneralLinearGroup.ext_iff _ _).mp ht₀_eq 0 0
          simp only [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h1 h2 ⊢
          by_cases hij : i = j
          · simp [hij, z₀] at h1 h2 ⊢; exact h1.trans h2.symm
          · simp [hij] at h1 ⊢; simpa using h1
        exact ⟨t₀, ⟨⟨z₀, ht₀_sc.symm⟩, ht₀⟩, ht₀_eq⟩
      · rintro ⟨t₀, ⟨⟨z₀, rfl⟩, ht₀⟩, rfl⟩
        exact ⟨⟨Units.map ι.toMonoidHom z₀, (map_scalar_gl ι z₀).symm⟩, hH ▸ ⟨GeneralLinearGroup.scalar (Fin 2) z₀, ht₀, rfl⟩⟩
    · have htr_eq : ∀ g : GL (Fin 2) (New.LocField u), (GeneralLinearGroup.map ι g).val.trace = ι g.val.trace :=
        fun g ↦ by simp [Matrix.trace_fin_two]
      refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.mpr ?_)
      · rw [Subgroup.closure_le]; rintro t ⟨ht, htr, htdet⟩
        obtain ⟨t₀, ht₀, rfl⟩ := (hH ▸ ht : t ∈ (locCentralizer γ).map _)
        exact ⟨t₀, Subgroup.subset_closure ⟨ht₀, by rwa [htr_eq, hv_incl] at htr, by rwa [det_map_gl, hv_incl] at htdet⟩, rfl⟩
      · rw [Subgroup.closure_le]; rintro t₀ ⟨ht₀, htr₀, htdet₀⟩
        exact Subgroup.subset_closure ⟨hH ▸ ⟨t₀, ht₀, rfl⟩, by rwa [htr_eq, hv_incl], by rwa [det_map_gl, hv_incl]⟩
  have hδ₀_conj_mem : ∀ x : GL (Fin 2) (New.LocField w),
      x⁻¹ * GeneralLinearGroup.map ι γ * x ∈ locMaxCompact w → x⁻¹ * δ₀ * x ∈ locMaxCompact w := by
    intro x hxγ; rw [locMaxCompact_mem_iff] at hxγ ⊢; refine ⟨fun i j ↦ ?_, by rw [gl_conj_det, hv_δ₀_det]⟩
    have hconj_mat : (x⁻¹ * δ₀ * x).val = c • (1 : Matrix (Fin 2) (Fin 2) _) +
        r • ((x⁻¹ * GeneralLinearGroup.map ι γ * x).val - (ι a) • (1 : Matrix (Fin 2) (Fin 2) _)) := by
      have hδ₀_mat : δ₀.val = c • (1 : Matrix (Fin 2) (Fin 2) _) + r • ((GeneralLinearGroup.map ι γ).val - (ι a) • (1 : Matrix (Fin 2) (Fin 2) _)) := by
        rw [hδ₀_eq, hγ_map, add_sub_cancel_left, smul_smul, mul_comm r]
      have hx1 : x⁻¹.val * x.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc (x⁻¹ * δ₀ * x).val = x⁻¹.val * (c • 1 + r • ((GeneralLinearGroup.map ι γ).val - (ι a) • 1)) * x.val := by rw [Units.val_mul, Units.val_mul, hδ₀_mat]
        _ = c • (x⁻¹.val * x.val) + r • (x⁻¹.val * (GeneralLinearGroup.map ι γ).val * x.val - (ι a) • (x⁻¹.val * x.val)) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by rw [hx1, Units.val_mul, Units.val_mul]
    have h1_le : ∀ p₁ p₂ : Fin 2, Valued.v ((1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) p₁ p₂) ≤ 1 :=
      fun p₁ p₂ ↦ by by_cases hp₁₂ : p₁ = p₂ <;> simp [Matrix.one_apply, hp₁₂]
    rw [hconj_mat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_mul]; exact (mul_le_of_le_one_left' hc).trans (h1_le i j)
    · rw [Valuation.map_mul]; refine (mul_le_of_le_one_left' hr).trans (le_trans (Valuation.map_sub _ _ _) (max_le (hxγ.1 i j) ?_))
      rw [Valuation.map_mul, hv_incl]; exact (mul_le_of_le_one_left' ha).trans (h1_le i j)
  have hdesc : ∀ x : GL (Fin 2) (New.LocField w), Φ (x⁻¹ * δ₀ * GeneralLinearGroup.map σ_loc x) ≠ 0 →
      ∃ x₀ : GL (Fin 2) (New.LocField u), ∃ h ∈ locTwistedCentralizer σ_loc δ₀,
        ∃ k ∈ locCenter w ⊔ locMaxCompact w, x = h * GeneralLinearGroup.map ι x₀ * k := by
    intro x hxΦ
    have hx_mem := mem_maxCompact_of_mem_sup_of_v_det_eq_one
      (by by_contra hnot; exact hxΦ (unram_testFn_unit_eq_zero _ hnot)) (by rw [v_twisted_conj_det, hv_δ₀_det])
    have hxγ : x⁻¹ * GeneralLinearGroup.map ι γ * x ∈ locMaxCompact w := by
      have hN := unram_locTwistedNorm_mem_maxCompact σ_loc (unram_v_sigma σ hw_fix) p hx_mem
      rwa [unram_locTwistedNorm_conj, hN_eq, map_sigma_pow σ hσ_ord hw_fix] at hN
    have hxσ : x⁻¹ * GeneralLinearGroup.map σ_loc x ∈ locCenter w ⊔ locMaxCompact w :=
      (show (x⁻¹ * δ₀ * x)⁻¹ * (x⁻¹ * δ₀ * GeneralLinearGroup.map σ_loc x) = x⁻¹ * GeneralLinearGroup.map σ_loc x by group) ▸
        Subgroup.mem_sup_right (mul_mem (inv_mem (hδ₀_conj_mem x hxγ)) hx_mem)
    obtain ⟨x₀, k, hk, hxeq⟩ := unram_sigma_fixed_coset_descent hw hp hdeg hw_inert σ hσ_ord hw_fix hxσ
    exact ⟨x₀, 1, one_mem _, k, Subgroup.mem_sup_right hk, by simpa using hxeq⟩
  have hval : ∀ x₀ : GL (Fin 2) (New.LocField u),
      Φ ((GeneralLinearGroup.map ι x₀)⁻¹ * δ₀ * GeneralLinearGroup.map σ_loc (GeneralLinearGroup.map ι x₀)) = φ (x₀⁻¹ * γ * x₀) := by
    intro x₀; rw [map_sigma_comp_incl]
    set γ₀ := x₀⁻¹ * γ * x₀; set δ' := (GeneralLinearGroup.map ι x₀)⁻¹ * δ₀ * GeneralLinearGroup.map ι x₀
    by_cases hγ₀_mem : γ₀ ∈ locCenter u ⊔ locMaxCompact u
    · have hγ₀_K := mem_maxCompact_of_mem_sup_of_v_det_eq_one hγ₀_mem (by rw [gl_conj_det, hdet])
      have hγ₀_map_K : GeneralLinearGroup.map ι γ₀ ∈ locMaxCompact w := by
        rw [locMaxCompact_mem_iff] at hγ₀_K ⊢; exact ⟨fun i j ↦ by rw [GeneralLinearGroup.map_apply, hv_incl]; exact hγ₀_K.1 i j, by rw [det_map_gl, hv_incl, hγ₀_K.2]⟩
      have hδ'_K : δ' ∈ locMaxCompact w := hδ₀_conj_mem _ (by simpa [γ₀, map_mul, map_inv] using hγ₀_map_K)
      have hΦ1 : Φ δ' = 1 := by simpa [Φ] using unram_testFn_unit_eq (ω_u.comp (localNormAt hw)) (fun z hz ↦ by simp [unram_v_localNormAt hw hw_inert, hz, hω_unram]) (by simpa using hδ'_K : (GeneralLinearGroup.scalar (Fin 2) 1)⁻¹ * δ' ∈ _)
      have hφ1 : φ γ₀ = 1 := by simpa [φ] using unram_testFn_unit_eq ω_u hω_unram (by simpa using hγ₀_K : (GeneralLinearGroup.scalar (Fin 2) 1)⁻¹ * γ₀ ∈ _)
      rw [hΦ1, hφ1]
    · have hδ'_not : δ' ∉ locCenter w ⊔ locMaxCompact w := fun hmem ↦ by
        have hδ'_K := mem_maxCompact_of_mem_sup_of_v_det_eq_one hmem (by rw [gl_conj_det, hv_δ₀_det])
        have hN_K := unram_locTwistedNorm_mem_maxCompact σ_loc (unram_v_sigma σ hw_fix) p hδ'_K
        have hN_eq' : locTwistedNorm σ_loc p δ' = GeneralLinearGroup.map ι γ₀ := by
          calc locTwistedNorm σ_loc p δ' = locTwistedNorm σ_loc p ((GeneralLinearGroup.map ι x₀)⁻¹ * δ₀ * GeneralLinearGroup.map σ_loc (GeneralLinearGroup.map ι x₀)) := by rw [map_sigma_comp_incl]
            _ = (GeneralLinearGroup.map ι x₀)⁻¹ * locTwistedNorm σ_loc p δ₀ * GeneralLinearGroup.map (σ_loc ^ p) (GeneralLinearGroup.map ι x₀) := unram_locTwistedNorm_conj _ _ _ _
            _ = _ := by rw [hN_eq, map_sigma_pow σ hσ_ord hw_fix]; simp [γ₀, map_mul, map_inv]
        rw [hN_eq'] at hN_K
        exact hγ₀_mem ((unram_locMap_mem_center_sup_maxCompact_iff hw hp hdeg hw_inert σ hσ_ord hw_fix γ₀).mp (Subgroup.mem_sup_right hN_K))
      dsimp only [Φ, φ]; rw [unram_testFn_unit_eq_zero _ hδ'_not, unram_testFn_unit_eq_zero ω_u hγ₀_mem]
  exact unram_orbital_match_of_incl hw hp hdeg hw_inert σ hσ_ord hw_fix φ Φ (unram_testFn_unit_conj ω_u hω_unram) (unram_testFn_unit_twisted_conj hw hw_inert σ hw_fix ω_u hω_unram) γ δ₀ hH hT₀ hdesc hval

/-- **Inert unramified fundamental lemma (elliptic regular case, valid for ALL primes `p` including
`p = 2`)**: at an inert unramified place `u`, `TO_δ(1_{GL₂(𝓞_w)})` matches `O_γ(1_{GL₂(𝓞_u)})`
when `2 p ∣ (Valued.v γ.val.det).log` and vanishes otherwise. -/
theorem unramified_unit_elliptic_matching {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → ω_u z = 1)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det)
    (hellip : ∀ μ : New.LocField u, μ ^ 2 - γ.val.trace * μ + γ.val.det ≠ 0) :
    let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
    localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ) (locTwistedCompactModCenter σ_loc δ) (locMaxCompact w)
      (localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1) δ =
    if (2 * (p : ℤ)) ∣ (Valued.v γ.val.det).log then
      localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (locMaxCompact u) (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ
    else 0 := by
  intro σ_loc; set ι : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  have hv_incl := unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    let z_u : (New.LocField u)ˣ := (New.uniformizer u) ^ ((p : ℤ) * k)
    let z_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom ((New.uniformizer u) ^ k)
    let γ' := GeneralLinearGroup.scalar (Fin 2) z_u * γ; let δ' := GeneralLinearGroup.scalar (Fin 2) z_w * δ
    have htr' : γ'.val.trace = z_u.val * γ.val.trace := by simp [γ', GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two]; ring
    have hdt' : γ'.val.det = z_u.val ^ 2 * γ.val.det := by simp [γ', GeneralLinearGroup.coe_scalar, Matrix.det_fin_two]
    have hdet' : Valued.v γ'.val.det = 1 := by
      have hv_zu : Valued.v z_u.val = WithZero.exp (-((p : ℤ) * k)) := by simp [z_u, Units.val_zpow_eq_zpow_val, ← WithZero.exp_zsmul]
      rw [hdt', Valuation.map_mul, map_pow, hv_zu, ← WithZero.exp_log (show Valued.v γ.val.det ≠ 0 by simp [γ.det_ne_zero]),
        hk, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, show ((2 : ℕ) : ℤ) * -((p : ℤ) * k) + 2 * (p : ℤ) * k = 0 by simp; ring, WithZero.exp_zero]
    have hnorm' : IsLocalNormAt hw σ_loc p δ' γ' := by
      obtain ⟨h, hh⟩ := hnorm; refine ⟨h, ?_⟩; dsimp only [δ', γ']
      rw [locTwistedNorm_scalar_incl_mul hw σ hw_fix ((New.uniformizer u) ^ k) p δ, show ((New.uniformizer u) ^ k) ^ p = z_u by rw [← zpow_natCast, ← zpow_mul, mul_comm]]
      calc h⁻¹ * (GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom z_u) * locTwistedNorm σ_loc p δ) * h
          = GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom z_u) * (h⁻¹ * locTwistedNorm σ_loc p δ * h) := by rw [← mul_assoc, ← GeneralLinearGroup.scalar_commute]; group
        _ = GeneralLinearGroup.map ι γ' := by rw [hh, map_mul, map_scalar_gl]
    have hreg' : γ'.val.trace ^ 2 ≠ 4 * γ'.val.det := fun heq ↦ hreg <| mul_left_cancel₀ (pow_ne_zero 2 z_u.ne_zero) (by rw [htr', hdt'] at heq; linear_combination heq)
    have hellip' : ∀ μ : New.LocField u, μ ^ 2 - γ'.val.trace * μ + γ'.val.det ≠ 0 := fun μ hμ ↦
      hellip (z_u⁻¹.val * μ) <| mul_left_cancel₀ (pow_ne_zero 2 z_u.ne_zero) <| by
        have hz : z_u.val * z_u⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [htr', hdt'] at hμ; calc z_u.val ^ 2 * ((z_u⁻¹.val * μ) ^ 2 - γ.val.trace * (z_u⁻¹.val * μ) + γ.val.det)
            = (z_u.val * z_u⁻¹.val * μ) ^ 2 - z_u.val * γ.val.trace * (z_u.val * z_u⁻¹.val * μ) + z_u.val ^ 2 * γ.val.det := by ring
          _ = μ ^ 2 - z_u.val * γ.val.trace * μ + z_u.val ^ 2 * γ.val.det := by rw [hz, one_mul]
          _ = z_u.val ^ 2 * 0 := by rw [hμ, mul_zero]
    have hmatch' := unramified_unit_elliptic_matching_det_one hw hp hdeg hw_inert σ hσ_ord hw_fix ω_u hω_unram γ' δ' hnorm' hdet' hreg' hellip'
    dsimp only [δ', γ'] at hmatch'
    rw [unram_localTwistedOrbitalSum_scalar_mul hw hw_inert σ hw_fix ω_u hω_unram z_w δ, unram_localOrbitalSum_scalar_mul ω_u hω_unram z_u γ,
      show localNormAt hw z_w = z_u by dsimp only [z_w, z_u]; rw [localNormAt_incl_pow hw hp hdeg σ hσ_ord hw_fix, ← zpow_natCast, ← zpow_mul, mul_comm]] at hmatch'
    exact mul_left_cancel₀ (inv_ne_zero (Units.ne_zero (ω_u z_u))) hmatch'
  · have hzero : ∀ x : GL (Fin 2) (New.LocField w), localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1 (x⁻¹ * δ * GeneralLinearGroup.map σ_loc x) = 0 := by
      intro x; by_contra hne
      obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff _).mp (by by_contra hnot; exact hne (unram_testFn_unit_eq_zero _ hnot))
      have hz_det := ((locMaxCompact_mem_iff _).mp hz).2
      rw [v_inv_scalar_mul_det, v_twisted_conj_det, inv_mul_eq_one₀ (pow_ne_zero 2 (by simp [z.ne_zero]))] at hz_det
      have hv_γ : Valued.v γ.val.det = Valued.v δ.val.det ^ p := by
        obtain ⟨h, hh⟩ := hnorm; have h1 := unram_locTwistedNorm_det hw hp hdeg σ hσ_ord hw_fix δ
        rw [show (locTwistedNorm σ_loc p δ).val.det = ι γ.val.det by rw [← gl_conj_det h, hh, det_map_gl]] at h1
        have h5 : Valued.v (ι γ.val.det) = Valued.v (ι (localNormAt hw (GeneralLinearGroup.det δ)).val) := by rw [h1]
        rwa [hv_incl, hv_incl, unram_v_localNormAt hw hw_inert] at h5
      apply hdvd; refine ⟨(Valued.v z.val).log, ?_⟩
      rw [hv_γ, ← hz_det, ← pow_mul, WithZero.log_pow, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm 2 (p : ℤ)]
    simp [localTwistedOrbitalSum, hzero]

end UnramEllipticMatching

end Lib.HilbertGalois.BaseChange
