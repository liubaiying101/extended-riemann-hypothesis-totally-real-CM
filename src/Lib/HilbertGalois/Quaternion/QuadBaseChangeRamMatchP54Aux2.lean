module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP54Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma elliptic_w_sum_tau_comm {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (d_Δ : ℕ) (γ_eff : GL (Fin 2) (New.LocField w)) (π : (New.LocField w)ˣ)
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (hιsc_comm : ∀ (c : (New.LocField (w.below F))ˣ) (M : GL (Fin 2) (New.LocField w)),
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
      M * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c))
    (M_γ : Subgroup (GL (Fin 2) (New.LocField w)))
    (hmZ : ∀ m : M_γ, m.1 ∈ twistedCentralizer w hwσ γ_eff)
    (Pi_γ : GL (Fin 2) (New.LocField w))
    (hPiγ_Z : Pi_γ ∈ twistedCentralizer w hwσ γ_eff)
    (hZγ_comm : ∀ z₁ z₂ : GL (Fin 2) (New.LocField w),
      z₁ ∈ twistedCentralizer w hwσ γ_eff → z₂ ∈ twistedCentralizer w hwσ γ_eff → z₁ * z₂ = z₂ * z₁)
    (act : ∀ z ∈ twistedCentralizer w hwσ γ_eff, WRepSet w L_max valid → WRepSet w L_max valid)
    (hact_eq : ∀ (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ twistedCentralizer w hwσ γ_eff) a,
      ∃ c : (New.LocField (w.below F))ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) w,
        z * wRep w π Pw L_max valid a =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
          wRep w π Pw L_max valid (act z hz a) * k₁)
    (huniq : ∀ {a b : WRepSet w L_max valid} {c : (New.LocField (w.below F))ˣ}
      {k₁ : GL (Fin 2) (New.LocField w)}, k₁ ∈ New.localIntGL (Fin 2) w →
      wRep w π Pw L_max valid a =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * wRep w π Pw L_max valid b * k₁ → a = b)
    [MulAction M_γ (WRepSet w L_max valid)]
    (hsmul : ∀ (m : M_γ) (a : WRepSet w L_max valid), m • a = act m.1 (hmZ m) a)
    (m : M_γ) (a : WRepSet w L_max valid) :
    let τ_fun := fun x ↦ if Even d_Δ then x else act Pi_γ hPiγ_Z x
    τ_fun (m • a) = m • τ_fun a := by
  intro τ_fun
  let v := w.below F
  let ι_loc : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
  let K_w := New.localIntGL (Fin 2) w
  let rep := wRep w π Pw L_max valid
  have hsc_mul (x y : (New.LocField v)ˣ) :
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x) *
          ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) y) =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (x * y)) := by
    rw [← map_mul, ← map_mul]
  have hsc_inv (x : (New.LocField v)ˣ) :
      (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x))⁻¹ =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x⁻¹) := by
    rw [← map_inv, ← map_inv]
  rw [hsmul, hsmul]
  dsimp only [τ_fun]
  split_ifs with he
  · rfl
  · obtain ⟨c₁, k₁, hk₁, h1⟩ := hact_eq m.1 (hmZ m) a
    obtain ⟨c₂, k₂, hk₂, h2⟩ := hact_eq Pi_γ hPiγ_Z (act m.1 (hmZ m) a)
    obtain ⟨c₃, k₃, hk₃, h3⟩ := hact_eq Pi_γ hPiγ_Z a
    obtain ⟨c₄, k₄, hk₄, h4⟩ := hact_eq m.1 (hmZ m) (act Pi_γ hPiγ_Z a)
    have hcomm : Pi_γ * (m.1 * rep a) = m.1 * (Pi_γ * rep a) := by
      rw [← mul_assoc, hZγ_comm Pi_γ m.1 hPiγ_Z (hmZ m), mul_assoc]
    have hL : Pi_γ * (m.1 * rep a) = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
        rep (act Pi_γ hPiγ_Z (act m.1 (hmZ m) a)) * (k₂ * k₁) := by
      calc Pi_γ * (m.1 * rep a)
          = Pi_γ * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
              rep (act m.1 (hmZ m) a) * k₁) := by rw [h1]
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
              (Pi_γ * rep (act m.1 (hmZ m) a)) * k₁ := by
              calc Pi_γ * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                    rep (act m.1 (hmZ m) a) * k₁)
                  = (Pi_γ * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)) *
                      rep (act m.1 (hmZ m) a) * k₁ := by group
                _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) * Pi_γ) *
                      rep (act m.1 (hmZ m) a) * k₁ := by rw [hιsc_comm c₁ Pi_γ]
                _ = _ := by dsimp only [ι_loc]; group
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
              (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                rep (act Pi_γ hPiγ_Z (act m.1 (hmZ m) a)) * k₂) * k₁ := by rw [h2]
        _ = _ := by
              rw [← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)),
                ← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)),
                hsc_mul c₁ c₂]; group
    have hR : m.1 * (Pi_γ * rep a) = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₃ * c₄)) *
        rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * (k₄ * k₃) := by
      calc m.1 * (Pi_γ * rep a)
          = m.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃) *
              rep (act Pi_γ hPiγ_Z a) * k₃) := by rw [h3]
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃) *
              (m.1 * rep (act Pi_γ hPiγ_Z a)) * k₃ := by
              calc m.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃) *
                    rep (act Pi_γ hPiγ_Z a) * k₃)
                  = (m.1 * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃)) *
                      rep (act Pi_γ hPiγ_Z a) * k₃ := by group
                _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃) * m.1) *
                      rep (act Pi_γ hPiγ_Z a) * k₃ := by rw [hιsc_comm c₃ m.1]
                _ = _ := by dsimp only [ι_loc]; group
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃) *
              (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₄) *
                rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * k₄) * k₃ := by rw [h4]
        _ = _ := by
              rw [← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃)),
                ← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₃)),
                hsc_mul c₃ c₄]; group
    have heq : rep (act Pi_γ hPiγ_Z (act m.1 (hmZ m) a)) =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) ((c₁ * c₂)⁻¹ * (c₃ * c₄))) *
          rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * (k₄ * k₃ * (k₂ * k₁)⁻¹) := by
      calc rep (act Pi_γ hPiγ_Z (act m.1 (hmZ m) a))
          = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)))⁻¹ *
              (Pi_γ * (m.1 * rep a)) * (k₂ * k₁)⁻¹ := by rw [hL]; group
        _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)))⁻¹ *
              (m.1 * (Pi_γ * rep a)) * (k₂ * k₁)⁻¹ := by rw [hcomm]
        _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)⁻¹) *
              ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₃ * c₄))) *
              rep (act m.1 (hmZ m) (act Pi_γ hPiγ_Z a)) * (k₄ * k₃ * (k₂ * k₁)⁻¹) := by
              rw [hR, hsc_inv]; group
        _ = _ := by rw [hsc_mul]
    exact huniq (K_w.mul_mem (K_w.mul_mem hk₄ hk₃) (K_w.inv_mem (K_w.mul_mem hk₂ hk₁))) heq

lemma elliptic_w_sum_tau_free {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (d_Δ : ℕ)
    (γ_eff : GL (Fin 2) (New.LocField w)) (π : (New.LocField w)ˣ)
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (hιsc_comm : ∀ (c : (New.LocField (w.below F))ˣ) (M : GL (Fin 2) (New.LocField w)),
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
      M * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c))
    (M_γ : Subgroup (GL (Fin 2) (New.LocField w)))
    (hmZ : ∀ m : M_γ, m.1 ∈ twistedCentralizer w hwσ γ_eff)
    (hm_det : ∀ m : M_γ, Valued.v (m.1.det : New.LocField w) = 1)
    (Pi_δ : GL (Fin 2) (New.LocField (w.below F)))
    (hPi_det : Valued.v (Pi_δ.det : New.LocField (w.below F)) = WithZero.exp (-(d_Δ : ℤ)))
    (hPiγ_Z : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) Pi_δ ∈
      twistedCentralizer w hwσ γ_eff)
    (act : ∀ z ∈ twistedCentralizer w hwσ γ_eff, WRepSet w L_max valid → WRepSet w L_max valid)
    (hact_eq : ∀ (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ twistedCentralizer w hwσ γ_eff) a,
      ∃ c : (New.LocField (w.below F))ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) w,
        z * wRep w π Pw L_max valid a =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
          wRep w π Pw L_max valid (act z hz a) * k₁)
    [MulAction M_γ (WRepSet w L_max valid)]
    (hsmul : ∀ (m : M_γ) (a : WRepSet w L_max valid), m • a = act m.1 (hmZ m) a)
    (hc2 : (if Even d_Δ then 1 else 2) = 2)
    (m : M_γ) (a : WRepSet w L_max valid) :
    m • (if Even d_Δ then a else act
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) Pi_δ)
      hPiγ_Z a) ≠ a := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let K_w := New.localIntGL (Fin 2) w
  let rep := wRep w π Pw L_max valid
  let Pi_γ := ι_loc Pi_δ
  have hsc_mul (x y : (New.LocField v)ˣ) :
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x) *
          ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) y) =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (x * y)) := by
    rw [← map_mul, ← map_mul]
  intro hma
  have ho : ¬ Even d_Δ := fun he ↦ by rw [ite_eq_left he] at hc2; omega
  rw [ite_eq_right ho, hsmul] at hma
  obtain ⟨c₁, k₁, hk₁, h1⟩ := hact_eq Pi_γ hPiγ_Z a
  obtain ⟨c₂, k₂, hk₂, h2⟩ := hact_eq m.1 (hmZ m) (act Pi_γ hPiγ_Z a)
  rw [hma] at h2
  have heq : m.1 * Pi_γ * rep a =
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) * rep a * (k₂ * k₁) := by
    calc m.1 * Pi_γ * rep a = m.1 * (Pi_γ * rep a) := by group
      _ = m.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
            rep (act Pi_γ hPiγ_Z a) * k₁) := by rw [h1]
      _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
            (m.1 * rep (act Pi_γ hPiγ_Z a)) * k₁ := by
            calc m.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                  rep (act Pi_γ hPiγ_Z a) * k₁)
                = (m.1 * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)) *
                    rep (act Pi_γ hPiγ_Z a) * k₁ := by group
              _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) * m.1) *
                    rep (act Pi_γ hPiγ_Z a) * k₁ := by rw [hιsc_comm c₁ m.1]
              _ = _ := by dsimp only [ι_loc]; group
      _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
            (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) * rep a * k₂) * k₁ := by rw [h2]
      _ = _ := by
            rw [← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)),
              ← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)),
              hsc_mul c₁ c₂]; group
  have h' : m.1 * Pi_γ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
      (rep a * (k₂ * k₁) * (rep a)⁻¹) := by
    calc m.1 * Pi_γ = (m.1 * Pi_γ * rep a) * (rep a)⁻¹ := by group
      _ = _ := by rw [heq]; group
  have hdet_eq := congrArg (fun g : GL (Fin 2) (New.LocField w) ↦ Valued.v (g.det : New.LocField w)) h'
  have hPi_det_w : Valued.v (Pi_γ.det : New.LocField w) = WithZero.exp (-(2 * d_Δ : ℤ)) := by
    have hdt : (Pi_γ.det : New.LocField w) = ι (Pi_δ.det : New.LocField v) := by
      simp [Pi_γ, ι_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
    rw [hdt, v_locMap_ram_eq_sq w hram, hPi_det]
    simp only [WithZero.exp]; rw [← WithZero.coe_pow, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp)
  have hsc_det : Valued.v (((ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂))).det :
      New.LocField w)) = Valued.v ((c₁ * c₂ : (New.LocField v)ˣ) : New.LocField v) ^ 4 := by
    have hdt : ((ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂))).det : New.LocField w) =
        ι (((Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)).det : New.LocField v)) := by
      simp [ι_loc, Matrix.GeneralLinearGroup.map]
    have hsc_F : ((Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)).det : New.LocField v) =
        ((c₁ * c₂ : (New.LocField v)ˣ) : New.LocField v) ^ 2 := by
      change (Matrix.scalar (Fin 2) ((c₁ * c₂ : (New.LocField v)ˣ).1)).det = _
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, ← sq]
    rw [hdt, hsc_F, v_locMap_ram_eq_sq w hram, map_pow, ← pow_mul]
  have hconj_det : Valued.v (((rep a * (k₂ * k₁) * (rep a)⁻¹).det : New.LocField w)) = 1 := by
    rw [conj_det_eq (rep a) (k₂ * k₁)]
    exact ((mem_localIntGL_iff_det w _).mp (K_w.mul_mem hk₂ hk₁)).2
  rw [map_mul, Units.val_mul, map_mul, hm_det m, one_mul, hPi_det_w,
    map_mul, Units.val_mul, map_mul, hsc_det, hconj_det, mul_one] at hdet_eq
  obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr (c₁ * c₂).ne_zero)
  rw [← hr, WithZero.exp, ← WithZero.coe_pow, WithZero.coe_inj] at hdet_eq
  have hlog := congrArg Multiplicative.toAdd hdet_eq
  simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at hlog
  obtain ⟨d₀, hd₀⟩ := Nat.not_even_iff_odd.mp ho
  omega

lemma elliptic_w_sum_stab {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (δ₀ : GL (Fin 2) (New.LocField (w.below F)))
    (γ_eff : GL (Fin 2) (New.LocField w)) (π : (New.LocField w)ˣ)
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (hιsc_comm : ∀ (c : (New.LocField (w.below F))ˣ) (M : GL (Fin 2) (New.LocField w)),
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
      M * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c))
    (hZγ_eq : twistedCentralizer w hwσ γ_eff = (Subgroup.centralizer {δ₀}).map
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)))
    (M₀ : Subgroup (GL (Fin 2) (New.LocField (w.below F))))
    (hM₀_iff : ∀ g : GL (Fin 2) (New.LocField (w.below F)),
      g ∈ M₀ ↔ g ∈ Subgroup.centralizer {δ₀} ∧ Valued.v (g.det : New.LocField (w.below F)) = 1)
    (hmZ : ∀ m : M₀.map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)),
      m.1 ∈ twistedCentralizer w hwσ γ_eff)
    (hm_det : ∀ m : M₀.map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)),
      Valued.v (m.1.det : New.LocField w) = 1)
    (act : ∀ z ∈ twistedCentralizer w hwσ γ_eff, WRepSet w L_max valid → WRepSet w L_max valid)
    (hact_eq : ∀ (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ twistedCentralizer w hwσ γ_eff) a,
      ∃ c : (New.LocField (w.below F))ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) w,
        z * wRep w π Pw L_max valid a =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
          wRep w π Pw L_max valid (act z hz a) * k₁)
    (huniq : ∀ {a b : WRepSet w L_max valid} {c : (New.LocField (w.below F))ˣ}
      {k₁ : GL (Fin 2) (New.LocField w)}, k₁ ∈ New.localIntGL (Fin 2) w →
      wRep w π Pw L_max valid a =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * wRep w π Pw L_max valid b * k₁ → a = b)
    [MulAction (M₀.map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)))
      (WRepSet w L_max valid)]
    (hsmul : ∀ (m : M₀.map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)))
      (a : WRepSet w L_max valid), m • a = act m.1 (hmZ m) a)
    (a : WRepSet w L_max valid) :
    let ι_loc : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ_eff
    let M_γ := M₀.map ι_loc
    let rep := wRep w π Pw L_max valid
    (Z_γ ⊓ K_w.map (MulAut.conj (rep a)).toMonoidHom) ≤ M_γ ∧
      MulAction.stabilizer M_γ a =
        (Z_γ ⊓ K_w.map (MulAut.conj (rep a)).toMonoidHom).subgroupOf M_γ := by
  intro ι_loc K_w Z_γ M_γ rep
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  have hle : Z_γ ⊓ K_w.map (MulAut.conj (rep a)).toMonoidHom ≤ M_γ := by
    rintro z ⟨hzZ, k₁, hk₁, hzk⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hzk
    change z ∈ twistedCentralizer w hwσ γ_eff at hzZ
    rw [hZγ_eq] at hzZ; obtain ⟨z_F, hz_F, rfl⟩ := hzZ
    refine ⟨z_F, (hM₀_iff z_F).mpr ⟨hz_F, ?_⟩, rfl⟩
    have hd_w : Valued.v ((ι_loc z_F).det : New.LocField w) = 1 := by
      rw [← hzk, conj_det_eq (rep a) k₁]
      exact ((mem_localIntGL_iff_det w k₁).mp hk₁).2
    have hdt : ((ι_loc z_F).det : New.LocField w) = ι (z_F.det : New.LocField v) := by
      simp [ι_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]; rfl
    rw [hdt, v_locMap_ram_eq_sq w hram] at hd_w
    by_contra! hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact (pow_lt_one₀ zero_le hlt two_ne_zero).ne hd_w
    · exact (one_lt_pow₀ hgt two_ne_zero).ne' hd_w
  refine ⟨hle, ?_⟩
  ext m
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, hsmul]
  change act m.1 (hmZ m) a = a ↔ m.1 ∈ Z_γ ∧ m.1 ∈ K_w.map (MulAut.conj (rep a)).toMonoidHom
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hm
    refine ⟨hmZ m, ?_⟩
    obtain ⟨c, k₁, hk₁, heq⟩ := hact_eq m.1 (hmZ m) a
    rw [hm] at heq
    have hconj : (rep a)⁻¹ * m.1 * rep a =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * k₁ := by
      calc (rep a)⁻¹ * m.1 * rep a = (rep a)⁻¹ * (m.1 * rep a) := by group
        _ = (rep a)⁻¹ * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * rep a * k₁) := by rw [heq]
        _ = ((rep a)⁻¹ * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) * rep a * k₁ := by group
        _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * (rep a)⁻¹) * rep a * k₁ := by
              rw [hιsc_comm c (rep a)⁻¹]
        _ = _ := by dsimp only [ι_loc]; group
    have hc_v : Valued.v (c : New.LocField v) = 1 := by
      have hdet_eq := congrArg (fun g : GL (Fin 2) (New.LocField w) ↦ Valued.v (g.det : New.LocField w)) hconj
      have hl : Valued.v (((rep a)⁻¹ * m.1 * rep a).det : New.LocField w) = 1 := by
        rw [det_conj_eq (rep a) m.1]; exact hm_det m
      have hsc_det : Valued.v (((ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).det : New.LocField w)) =
          Valued.v (c : New.LocField v) ^ 4 := by
        have hdt : ((ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).det : New.LocField w) =
            ι (((Matrix.GeneralLinearGroup.scalar (Fin 2) c).det : New.LocField v)) := by
          simp [ι_loc, Matrix.GeneralLinearGroup.map]; rfl
        have hsc_F : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).det : New.LocField v) =
            (c : New.LocField v) ^ 2 := by
          change (Matrix.scalar (Fin 2) c.1).det = _
          rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, ← sq]
        rw [hdt, hsc_F, v_locMap_ram_eq_sq w hram, map_pow, ← pow_mul]
      rw [hl, map_mul, Units.val_mul, map_mul, hsc_det, ((mem_localIntGL_iff_det w k₁).mp hk₁).2,
        mul_one] at hdet_eq
      by_contra! hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact (pow_lt_one₀ zero_le hlt (by norm_num)).ne hdet_eq.symm
      · exact (one_lt_pow₀ hgt (by norm_num)).ne' hdet_eq.symm
    have hsc_K : ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) ∈ K_w := by
      refine (mem_localIntGL_iff_det w _).mpr ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (ι ((Matrix.scalar (Fin 2) c.1) i j)) ≤ 1
        rw [v_locMap_ram_eq_sq w hram]
        fin_cases i <;> fin_cases j <;> simp [hc_v]
      · change Valued.v ((ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).1.det) = 1
        have hsc_F : (Matrix.scalar (Fin 2) c.1).det = c.1 ^ 2 := by
          rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, ← sq]
        rw [show (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).1.det =
            ι ((Matrix.scalar (Fin 2) c.1).det) by simp [ι_loc, Matrix.GeneralLinearGroup.map]; rfl,
          hsc_F, v_locMap_ram_eq_sq w hram, map_pow, hc_v, one_pow]; simp
    exact ⟨(rep a)⁻¹ * m.1 * rep a, hconj ▸ K_w.mul_mem hsc_K hk₁, by group⟩
  · rintro ⟨_, k₁, hk₁, hmk⟩
    have hmeq : rep a = (m.1 * rep a) * k₁⁻¹ := by rw [← hmk]; group
    obtain ⟨c, k₂, hk₂, h1⟩ := hact_eq m.1 (hmZ m) a
    exact (huniq (c := c) (K_w.mul_mem hk₂ (K_w.inv_mem hk₁)) (by
      calc rep a = (m.1 * rep a) * k₁⁻¹ := hmeq
        _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * rep (act m.1 (hmZ m) a) * k₂) * k₁⁻¹ := by
              rw [h1]
        _ = _ := by dsimp only [rep, ι_loc, ι]; group)).symm

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
