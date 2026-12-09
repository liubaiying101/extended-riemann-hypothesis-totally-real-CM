module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramCohomology
import Lib.HilbertGalois.BaseChange.LocalUnramHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramOrbital
import Lib.HilbertGalois.BaseChange.LocalUnramOrbitalMatch
import Lib.HilbertGalois.BaseChange.LocalUnramSplitHelpers
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Inert unramified fundamental lemma: regular split case

Proves `unramified_unit_split_matching`: at an inert unramified place `u` (`w.q = u.q ^ p`),
`1_{GL₂(𝓞_w)}` matches `1_{GL₂(𝓞_u)}` for regular split `γ ∼ diag(μ₁, μ₂)` via
`det_{F_u}(1 - c σ_loc) = 1 - N_{L_w/F_u}(c)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramSplitMatching

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private def unipotentGL {R : Type*} [CommRing R] (c : R) : GL (Fin 2) R where
  val := !![1, c; 0, 1]
  inv := !![1, -c; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma unipotentGL_mul {R : Type*} [CommRing R] (c d : R) :
    unipotentGL c * unipotentGL d = unipotentGL (c + d) := Units.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unipotentGL, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma map_unipotentGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R) :
    Matrix.GeneralLinearGroup.map f (unipotentGL c) = unipotentGL (f c) := Units.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentGL]

private lemma diagGL_comm {R : Type*} [CommRing R] (s d : Fin 2 → Rˣ) :
    (TauCeti.diagGL s)⁻¹ * TauCeti.diagGL d * TauCeti.diagGL s = TauCeti.diagGL d := by
  rw [← map_inv, ← map_mul, ← map_mul]; congr 1; funext i; simp [mul_comm]

private lemma scalar_inv_mul_diagGL {R : Type*} [CommRing R] (z d₁ d₂ : Rˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * TauCeti.diagGL ![d₁, d₂] =
      TauCeti.diagGL ![z⁻¹ * d₁, z⁻¹ * d₂] := by
  rw [← map_inv, ← TauCeti.diagGL_const, ← map_mul]; congr 1; funext i; fin_cases i <;> simp

private lemma map_locMaxCompact {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) {k : GL (Fin 2) (New.LocField u)}
    (hk : k ∈ locMaxCompact u) :
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) k ∈ locMaxCompact w := by
  rw [locMaxCompact_mem_iff] at hk ⊢
  refine ⟨fun i j ↦ by simpa [unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix] using hk.1 i j, ?_⟩
  have hdet_ι : (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) k).val.det =
      New.locMap (algebraMap F L) hw k.val.det := by simp [Matrix.det_fin_two]
  rw [hdet_ι, unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]; exact hk.2

private lemma scalar_comm {R : Type*} [CommRing R] (z : Rˣ) (g : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) z * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 2) z := Units.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma scalar_inv_conj_pull {R : Type*} [CommRing R] (z : Rˣ) (x D y : GL (Fin 2) R) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (x⁻¹ * D * y) =
      x⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * D) * y := by
  rw [← map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) z, ← mul_assoc, ← mul_assoc,
    scalar_comm z⁻¹ x⁻¹, map_inv]; simp only [mul_assoc]

private lemma val_mul_eq_one_of_le_one {x y : WithZero (Multiplicative ℤ)}
    (hx : x ≤ 1) (hy : y ≤ 1) (hxy : x * y = 1) : x = 1 ∧ y = 1 := by
  have hx1 : x = 1 := le_antisymm hx (not_lt.mp fun hlt ↦ ne_of_lt (mul_lt_one_of_lt_of_le hlt hy) hxy)
  exact ⟨hx1, by rwa [hx1, one_mul] at hxy⟩

private lemma val_eq_of_conj_diag_mem_maxCompact {v : New.FinPlace F}
    {d : Fin 2 → (New.LocField v)ˣ} {x : GL (Fin 2) (New.LocField v)}
    (hx : x⁻¹ * TauCeti.diagGL d * x ∈ locMaxCompact v) :
    Valued.v (d 0).val = Valued.v (d 1).val := by
  obtain ⟨hent, hdet⟩ := (locMaxCompact_mem_iff _).mp hx
  have htr_eq : (x⁻¹ * TauCeti.diagGL d * x).val.trace = (d 0).val + (d 1).val := by
    rw [Units.val_mul, Matrix.trace_mul_comm, Units.val_mul, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mul, TauCeti.trace_diagGL, Fin.sum_univ_two]
  have htr_le : Valued.v ((d 0).val + (d 1).val) ≤ 1 := by
    rw [← htr_eq, Matrix.trace_fin_two]
    exact (Valuation.map_add _ _ _).trans (max_le (hent 0 0) (hent 1 1))
  have hdet_eq : Valued.v (d 0).val * Valued.v (d 1).val = 1 := by
    have h1 : (x⁻¹ * TauCeti.diagGL d * x).val.det = (d 0).val * (d 1).val := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
        mul_comm (x⁻¹.val.det * (TauCeti.diagGL d).val.det) _,
        ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.det_one, one_mul, TauCeti.diagGL_coe, Matrix.det_diagonal,
        Fin.prod_univ_two]
    rw [h1, Valuation.map_mul] at hdet; exact hdet
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [Valuation.map_add_eq_of_lt_right Valued.v hlt] at htr_le
    exact ne_of_lt (mul_lt_one_of_lt_of_le (hlt.trans_le htr_le) htr_le) hdet_eq
  · rw [Valuation.map_add_eq_of_lt_left Valued.v hlt] at htr_le
    exact ne_of_lt (mul_lt_one_of_lt_of_le (hlt.trans_le htr_le) htr_le) (by rw [mul_comm]; exact hdet_eq)

private lemma locTwistedNorm_diagGL {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (a b : (New.LocField w)ˣ) :
    locTwistedNorm (New.locMap σ.toRingHom hw_fix) p (TauCeti.diagGL ![a, b]) =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
        (TauCeti.diagGL ![localNormAt hw a, localNormAt hw b]) := by
  set σ_loc := New.locMap σ.toRingHom hw_fix
  have hstep : ∀ n : ℕ, locTwistedNorm σ_loc n (TauCeti.diagGL ![a, b]) =
      TauCeti.diagGL ![∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom a,
        ∏ i ∈ Finset.range n, Units.map (σ_loc ^ i).toMonoidHom b] := by
    intro n; induction n with
    | zero => rw [locTwistedNorm, ← map_one TauCeti.diagGL]; congr 1; funext i; fin_cases i <;> simp
    | succ n ih =>
      rw [unram_locTwistedNorm_succ_right, ih, TauCeti.map_diagGL, ← map_mul]
      congr 1; funext i; fin_cases i <;> simp [Finset.prod_range_succ]
  rw [hstep p, TauCeti.map_diagGL]
  congr 1; funext i; fin_cases i <;> apply Units.ext
  · change (Units.coeHom (New.LocField w))
        (∏ j ∈ Finset.range p, Units.map (σ_loc ^ j).toMonoidHom a) =
      New.locMap (algebraMap F L) hw (localNormAt hw a).val
    rw [map_prod, unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix a]; rfl
  · change (Units.coeHom (New.LocField w))
        (∏ j ∈ Finset.range p, Units.map (σ_loc ^ j).toMonoidHom b) =
      New.locMap (algebraMap F L) hw (localNormAt hw b).val
    rw [map_prod, unram_localNormAt_eq_prod hw hp hdeg σ hσ_ord hw_fix b]; rfl

private lemma map_sigma_comp_incl {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (σ : L ≃ₐ[F] L)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (x₀ : GL (Fin 2) (New.LocField u)) :
    Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix)
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀) =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀ := by
  change (Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix)).comp
    (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)) x₀ = _
  rw [← Matrix.GeneralLinearGroup.map_comp, unram_locMap_sigma_comp_incl hw σ hw_fix]

private lemma scalar_inv_unipotent_diag_val {R : Type*} [CommRing R]
    (z d₁ d₂ : Rˣ) (c₁ c₂ : R) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ *
        ((unipotentGL c₁)⁻¹ * TauCeti.diagGL ![d₁, d₂] * unipotentGL c₂)).val =
      !![z⁻¹.val * d₁.val, z⁻¹.val * (d₁.val * c₂ - d₂.val * c₁); 0, z⁻¹.val * d₂.val] := by
  have hsc : ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ : GL (Fin 2) R).val =
      Matrix.scalar (Fin 2) z⁻¹.val := by
    rw [← map_inv, Matrix.GeneralLinearGroup.coe_scalar]
  have hu : ((unipotentGL c₁)⁻¹ : GL (Fin 2) R).val = !![1, -c₁; 0, 1] := rfl
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hsc, hu, TauCeti.diagGL_coe]
  funext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    [simp [unipotentGL]; (simp [unipotentGL, mul_sub]; ring); simp [unipotentGL]; simp [unipotentGL]]

private lemma scalar_inv_unipotent_diag_mem_maxCompact {v : New.FinPlace F}
    {d₁ d₂ : (New.LocField v)ˣ} (hv : Valued.v d₁.val = Valued.v d₂.val)
    {c₁ c₂ : New.LocField v} (hle : Valued.v ((d₁ * d₂⁻¹).val * c₂ - c₁) ≤ 1) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) d₂)⁻¹ *
      ((unipotentGL c₁)⁻¹ * TauCeti.diagGL ![d₁, d₂] * unipotentGL c₂) ∈ locMaxCompact v := by
  rw [locMaxCompact_mem_iff]
  have hmat : ((Matrix.GeneralLinearGroup.scalar (Fin 2) d₂)⁻¹ *
      ((unipotentGL c₁)⁻¹ * TauCeti.diagGL ![d₁, d₂] * unipotentGL c₂)).val =
      !![(d₁ * d₂⁻¹).val, (d₁ * d₂⁻¹).val * c₂ - c₁; 0, 1] := by
    rw [scalar_inv_unipotent_diag_val]
    funext i j; fin_cases i <;> fin_cases j
    · simp [Units.val_mul, Units.val_inv_eq_inv_val, mul_comm]
    · dsimp; rw [mul_sub, ← mul_assoc d₂⁻¹.val d₂.val c₁, ← Units.val_mul d₂⁻¹ d₂,
        inv_mul_cancel, Units.val_one, one_mul, ← mul_assoc, mul_comm d₂⁻¹.val, ← Units.val_mul]
    · simp
    · simp [Units.val_mul, Units.val_inv_eq_inv_val]
  have hv_ratio : Valued.v (d₁ * d₂⁻¹).val = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀, hv,
      mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr d₂.ne_zero)]
  refine ⟨fun i j ↦ ?_, by rw [hmat, Matrix.det_fin_two]; simpa using hv_ratio⟩
  rw [hmat]; fin_cases i <;> fin_cases j <;> [exact hv_ratio.le; exact hle; simp; simp]

private lemma le_one_of_unipotent_diag_mem_sup {v : New.FinPlace F}
    {d₁ d₂ : (New.LocField v)ˣ} {c₁ c₂ : New.LocField v}
    (hmem : (unipotentGL c₁)⁻¹ * TauCeti.diagGL ![d₁, d₂] * unipotentGL c₂ ∈
      locCenter v ⊔ locMaxCompact v) :
    Valued.v ((d₁ * d₂⁻¹).val * c₂ - c₁) ≤ 1 := by
  obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff _).mp hmem
  obtain ⟨hent, hdet⟩ := (locMaxCompact_mem_iff _).mp hz
  have hmat := scalar_inv_unipotent_diag_val z d₁ d₂ c₁ c₂
  obtain ⟨_, hzd₂⟩ := val_mul_eq_one_of_le_one
    (x := Valued.v (z⁻¹.val * d₁.val)) (y := Valued.v (z⁻¹.val * d₂.val))
    (by have := hent 0 0; rw [hmat] at this; exact this)
    (by have := hent 1 1; rw [hmat] at this; exact this)
    (by rw [← Valuation.map_mul]; rw [hmat, Matrix.det_fin_two] at hdet; simpa using hdet)
  have heq : (d₁ * d₂⁻¹).val * c₂ - c₁ =
      (z⁻¹.val * d₂.val)⁻¹ * (z⁻¹.val * (d₁.val * c₂ - d₂.val * c₁)) := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp
  rw [heq, Valuation.map_mul, map_inv₀, hzd₂, inv_one, one_mul]
  have := hent 0 1; rw [hmat] at this; exact this

/-- **Inert unramified fundamental lemma (split regular case)**: at an inert unramified place `u`,
`1_{GL₂(𝓞_w)}` matches `1_{GL₂(𝓞_u)}` for regular split `γ ∼ diag(μ₁, μ₂)` via
`det_{F_u}(1 - c σ_loc) = 1 - N_{L_w/F_u}(c)`. -/
theorem unramified_unit_split_matching {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (ω_u : (New.LocField u)ˣ →* ℂˣ)
    (hω_unram : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → ω_u z = 1)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hnorm : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ)
    (hsplit : ∃ (h : GL (Fin 2) (New.LocField u)) (μ₁ μ₂ : (New.LocField u)ˣ),
      μ₁ ≠ μ₂ ∧ h⁻¹ * γ * h = TauCeti.diagGL ![μ₁, μ₂]) :
    let σ_loc : New.LocField w →+* New.LocField w := New.locMap σ.toRingHom hw_fix
    localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ)
      (locTwistedCompactModCenter σ_loc δ) (locMaxCompact w)
      (localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1) δ =
    localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (locMaxCompact u)
      (localDoubleCosetTestFn ω_u (locMaxCompact u) 1) γ := by
  intro σ_loc
  set φ : GL (Fin 2) (New.LocField u) → ℂ := localDoubleCosetTestFn ω_u (locMaxCompact u) 1
  set Φ : GL (Fin 2) (New.LocField w) → ℂ :=
    localDoubleCosetTestFn (ω_u.comp (localNormAt hw)) (locMaxCompact w) 1
  have hφ_conj : ∀ g k, k ∈ locCenter u ⊔ locMaxCompact u → φ (k⁻¹ * g * k) = φ g :=
    unram_testFn_unit_conj ω_u hω_unram
  have hΦ_conj : ∀ g k, k ∈ locCenter w ⊔ locMaxCompact w →
      Φ (k⁻¹ * g * Matrix.GeneralLinearGroup.map σ_loc k) = Φ g :=
    unram_testFn_unit_twisted_conj hw hw_inert σ hw_fix ω_u hω_unram
  have hω_w_unram : ∀ z : (New.LocField w)ˣ,
      Valued.v z.val = 1 → (ω_u.comp (localNormAt hw)) z = 1 := fun z hz ↦
    hω_unram _ (by rw [unram_v_localNormAt hw hw_inert z, hz, one_pow])
  obtain ⟨h_u, μ₁, μ₂, hμ_ne, hγ_diag⟩ := hsplit
  set γ₀ : GL (Fin 2) (New.LocField u) := TauCeti.diagGL ![μ₁, μ₂]
  have hnorm₀ : IsLocalNormAt hw (New.locMap σ.toRingHom hw_fix) p δ γ₀ := by
    obtain ⟨y, hy⟩ := hnorm
    refine ⟨y * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u, ?_⟩
    rw [mul_inv_rev, show ((Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u)⁻¹ *
        y⁻¹) * locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ *
        (y * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u) =
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u)⁻¹ *
        (y⁻¹ * locTwistedNorm (New.locMap σ.toRingHom hw_fix) p δ * y) *
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) h_u by simp only [mul_assoc],
      hy, ← hγ_diag, map_mul, map_mul, map_inv]
  obtain ⟨h_w, α₁, α₂, hα₁, hα₂, hδ_diag⟩ :=
    unram_exists_diag_twisted_conj_of_split_norm hw hp hdeg σ hσ_ord hw_fix hμ_ne hnorm₀
  set δ₀ : GL (Fin 2) (New.LocField w) := TauCeti.diagGL ![α₁, α₂]
  rw [← unram_localTwistedOrbitalSum_twisted_conj σ_loc (locMaxCompact w) Φ hΦ_conj δ h_w,
    ← unram_localOrbitalSum_conj (locMaxCompact u) φ hφ_conj γ h_u, hδ_diag, hγ_diag]
  by_cases hv_eq : Valued.v μ₁.val = Valued.v μ₂.val
  · obtain ⟨u₀, _, hα₁', hdiff⟩ :=
      unram_split_diag_normalize_ratio hw hp hdeg hw_inert σ hσ_ord hw_fix hμ_ne hv_eq hα₁ hα₂
    set α₁' : (New.LocField w)ˣ := u₀⁻¹ * α₁ * Units.map σ_loc.toMonoidHom u₀
    set δ₁ : GL (Fin 2) (New.LocField w) := TauCeti.diagGL ![α₁', α₂]
    have hδ₀_conj : (TauCeti.diagGL ![u₀, (1 : (New.LocField w)ˣ)])⁻¹ * δ₀ *
        Matrix.GeneralLinearGroup.map σ_loc (TauCeti.diagGL ![u₀, (1 : (New.LocField w)ˣ)]) = δ₁ := by
      rw [TauCeti.map_diagGL, ← map_inv, ← map_mul, ← map_mul]
      congr 1; funext i; fin_cases i <;> [rfl; simp]
    rw [← unram_localTwistedOrbitalSum_twisted_conj σ_loc (locMaxCompact w) Φ hΦ_conj δ₀
      (TauCeti.diagGL ![u₀, 1]), hδ₀_conj]
    have hv_α_eq : Valued.v α₁'.val = Valued.v α₂.val :=
      (pow_left_inj₀ zero_le zero_le hp.ne_zero).mp <| by
        rw [← unram_v_localNormAt hw hw_inert α₁', ← unram_v_localNormAt hw hw_inert α₂,
          hα₁', hα₂, hv_eq]
    have htw_diag : ∀ (s : Fin 2 → (New.LocField u)ˣ) (u_mat k : GL (Fin 2) (New.LocField w)),
        k ∈ locMaxCompact w →
        Φ ((Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (TauCeti.diagGL s) *
              u_mat * k)⁻¹ * δ₁ *
            Matrix.GeneralLinearGroup.map σ_loc
              (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (TauCeti.diagGL s) *
                u_mat * k)) =
          Φ (u_mat⁻¹ * δ₁ * Matrix.GeneralLinearGroup.map σ_loc u_mat) := by
      intro s u_mat k hk
      set d_w := Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (TauCeti.diagGL s)
      have hd_comm : d_w⁻¹ * δ₁ * d_w = δ₁ := by dsimp [d_w]; rw [TauCeti.map_diagGL]; exact diagGL_comm _ _
      rw [mul_inv_rev, mul_inv_rev, map_mul, map_mul, map_sigma_comp_incl hw σ hw_fix,
        show (k⁻¹ * (u_mat⁻¹ * d_w⁻¹)) * δ₁ * (d_w * Matrix.GeneralLinearGroup.map σ_loc u_mat *
            Matrix.GeneralLinearGroup.map σ_loc k) =
          k⁻¹ * (u_mat⁻¹ * (d_w⁻¹ * δ₁ * d_w) * Matrix.GeneralLinearGroup.map σ_loc u_mat) *
            Matrix.GeneralLinearGroup.map σ_loc k by simp only [mul_assoc],
        hd_comm, hΦ_conj _ k (Subgroup.mem_sup_right hk)]
    have hdesc : ∀ x : GL (Fin 2) (New.LocField w),
        Φ (x⁻¹ * δ₁ * Matrix.GeneralLinearGroup.map σ_loc x) ≠ 0 →
        ∃ x₀ : GL (Fin 2) (New.LocField u),
          ∃ h ∈ locTwistedCentralizer σ_loc δ₁,
            ∃ k ∈ locCenter w ⊔ locMaxCompact w,
              x = h * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀ * k := by
      intro x hx_ne
      obtain ⟨s₁, s₂, b, u_mat, k, hu_mat, hk_mem, hx_eq⟩ :=
        unram_gl2_iwasawa_right_diag hw hp hdeg hw_inert σ hσ_ord hw_fix x
      have hu_eq : u_mat = unipotentGL b := Units.ext hu_mat
      rw [hx_eq, htw_diag ![s₁, s₂] u_mat k hk_mem] at hx_ne
      have hmem : (unipotentGL b)⁻¹ * δ₁ * unipotentGL (σ_loc b) ∈
          locCenter w ⊔ locMaxCompact w := by
        rw [← map_unipotentGL σ_loc b, ← hu_eq]
        by_contra hnot; exact hx_ne (unram_testFn_unit_eq_zero _ hnot)
      have ha_val : Valued.v (α₁' * α₂⁻¹).val = 1 := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀, hv_α_eq,
          mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr α₂.ne_zero)]
      have hN_a : localNormAt hw (α₁' * α₂⁻¹) = μ₁ * μ₂⁻¹ := by rw [map_mul, map_inv, hα₁', hα₂]
      have hN_ne : localNormAt hw (α₁' * α₂⁻¹) ≠ 1 := fun heq ↦
        hμ_ne (mul_inv_eq_one.mp (hN_a ▸ heq))
      obtain ⟨b₀, hb₀⟩ := unram_split_twisted_unipotent_descent hw hp hdeg hw_inert σ hσ_ord
        hw_fix ha_val hN_ne (by rw [hN_a]; exact hdiff) (le_one_of_unipotent_diag_mem_sup hmem)
      set k' : GL (Fin 2) (New.LocField w) :=
        unipotentGL (b - New.locMap (algebraMap F L) hw b₀)
      have hk'_mem : k' ∈ locMaxCompact w := (locMaxCompact_mem_iff _).mpr ⟨fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [k', unipotentGL, hb₀],
        by simp [k', unipotentGL, Matrix.det_fin_two]⟩
      have hu_decomp : u_mat =
          Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (unipotentGL b₀) * k' := by
        rw [hu_eq, map_unipotentGL, unipotentGL_mul, add_sub_cancel]
      refine ⟨TauCeti.diagGL ![s₁, s₂] * unipotentGL b₀, 1, one_mem _, k' * k,
        Subgroup.mem_sup_right (mul_mem hk'_mem hk_mem), by
          rw [one_mul, map_mul, hx_eq, hu_decomp]; simp only [mul_assoc]⟩
    have hval : ∀ x₀ : GL (Fin 2) (New.LocField u),
        Φ ((Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀)⁻¹ * δ₁ *
            Matrix.GeneralLinearGroup.map σ_loc
              (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀)) =
          φ (x₀⁻¹ * γ₀ * x₀) := by
      intro x₀
      obtain ⟨t₁, t₂, b₀, u₀_mat, k₀, hu₀_mat, hk₀_mem, hx₀_eq⟩ := gl2_iwasawa_right x₀
      have hφ_red : φ (x₀⁻¹ * γ₀ * x₀) = φ (u₀_mat⁻¹ * γ₀ * u₀_mat) := by
        rw [hx₀_eq, mul_inv_rev, mul_inv_rev,
          show (k₀⁻¹ * (u₀_mat⁻¹ * (TauCeti.diagGL ![t₁, t₂])⁻¹)) * γ₀ *
              (TauCeti.diagGL ![t₁, t₂] * u₀_mat * k₀) =
            k₀⁻¹ * (u₀_mat⁻¹ * ((TauCeti.diagGL ![t₁, t₂])⁻¹ * γ₀ * TauCeti.diagGL ![t₁, t₂]) *
              u₀_mat) * k₀ by simp only [mul_assoc],
          diagGL_comm, hφ_conj _ k₀ (Subgroup.mem_sup_right hk₀_mem)]
      have hu₀_eq : u₀_mat = unipotentGL b₀ := Units.ext hu₀_mat
      rw [hφ_red, hx₀_eq, map_mul, map_mul,
        htw_diag ![t₁, t₂] _ _ (map_locMaxCompact hw hp hdeg hw_inert σ hσ_ord hw_fix hk₀_mem),
        map_sigma_comp_incl hw σ hw_fix, hu₀_eq, map_unipotentGL]
      have hvw_eq : Valued.v ((α₁' * α₂⁻¹).val * New.locMap (algebraMap F L) hw b₀ -
            New.locMap (algebraMap F L) hw b₀) =
          Valued.v ((μ₁ * μ₂⁻¹).val * b₀ - b₀) := by
        rw [← sub_one_mul, ← sub_one_mul, Valuation.map_mul, Valuation.map_mul, hdiff,
          unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix]
      dsimp only [φ, Φ, γ₀, δ₁]; by_cases hval_le : Valued.v ((μ₁ * μ₂⁻¹).val * b₀ - b₀) ≤ 1
      · have hle_w : Valued.v ((α₁' * α₂⁻¹).val * New.locMap (algebraMap F L) hw b₀ -
            New.locMap (algebraMap F L) hw b₀) ≤ 1 := hvw_eq ▸ hval_le
        rw [unram_testFn_unit_eq ω_u hω_unram (scalar_inv_unipotent_diag_mem_maxCompact hv_eq hval_le),
          unram_testFn_unit_eq (ω_u.comp (localNormAt hw)) hω_w_unram
            (scalar_inv_unipotent_diag_mem_maxCompact hv_α_eq hle_w),
          MonoidHom.comp_apply, hα₂]
      · rw [unram_testFn_unit_eq_zero _ (fun hmem ↦ hval_le (le_one_of_unipotent_diag_mem_sup hmem)),
          unram_testFn_unit_eq_zero _
            (fun hmem ↦ hval_le (hvw_eq ▸ le_one_of_unipotent_diag_mem_sup hmem))]
    exact unram_orbital_match_of_incl hw hp hdeg hw_inert σ hσ_ord hw_fix φ Φ hφ_conj hΦ_conj
      γ₀ δ₁
      (unram_diag_twistedCentralizer_eq hw hp hdeg hw_inert σ hσ_ord hw_fix hμ_ne hα₁' hα₂)
      (unram_diag_twistedCompactModCenter_eq hw hp hdeg hw_inert σ hσ_ord hw_fix hμ_ne hα₁' hα₂)
      hdesc hval
  · have hterm_w : ∀ x : GL (Fin 2) (New.LocField w),
        Φ (x⁻¹ * δ₀ * Matrix.GeneralLinearGroup.map σ_loc x) = 0 := by
      intro x; by_contra hx_ne
      obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff _).mp
        (not_not.mp fun hnot ↦ hx_ne (unram_testFn_unit_eq_zero _ hnot))
      have hk_norm := unram_locTwistedNorm_mem_maxCompact σ_loc (unram_v_sigma σ hw_fix) p hz
      have hpow : Matrix.GeneralLinearGroup.map (σ_loc ^ p) x = x := by
        rw [unram_locMap_sigma_pow σ hσ_ord hw_fix]; exact Units.ext rfl
      rw [scalar_inv_conj_pull, unram_locTwistedNorm_conj, hpow, scalar_inv_mul_diagGL,
        locTwistedNorm_diagGL hw hp hdeg σ hσ_ord hw_fix, TauCeti.map_diagGL] at hk_norm
      have hveq := val_eq_of_conj_diag_mem_maxCompact hk_norm
      have hvi := unram_v_incl hw hp hdeg hw_inert σ hσ_ord hw_fix
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at hveq
      rw [hvi, hvi, map_mul, map_mul, Units.val_mul, Units.val_mul,
        Valuation.map_mul, Valuation.map_mul, hα₁, hα₂] at hveq
      exact hv_eq (mul_left_cancel₀ (Valued.v.ne_zero_iff.mpr (Units.ne_zero _)) hveq)
    have hterm_u : ∀ x : GL (Fin 2) (New.LocField u), φ (x⁻¹ * γ₀ * x) = 0 := by
      intro x; by_contra hx_ne
      obtain ⟨z, hz⟩ := (locCenter_sup_maxCompact_mem_iff _).mp
        (not_not.mp fun hnot ↦ hx_ne (unram_testFn_unit_eq_zero _ hnot))
      have hk_eq := (scalar_inv_conj_pull z x γ₀ x).trans (by rw [scalar_inv_mul_diagGL])
      have hveq := val_eq_of_conj_diag_mem_maxCompact (hk_eq ▸ hz)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, Valuation.map_mul] at hveq
      exact hv_eq (mul_left_cancel₀ (Valued.v.ne_zero_iff.mpr (Units.ne_zero _)) hveq)
    simp only [localTwistedOrbitalSum, localOrbitalSum, hterm_w, hterm_u, mul_zero, finsum_zero]

end UnramSplitMatching

end Lib.HilbertGalois.BaseChange
