module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Unified double-coset bijection matcher along `map ι`

Provides `unram_orbital_match_of_incl`: equates `localTwistedOrbitalSum` and `localOrbitalSum`
term for term whenever centralizers, compact-mod-center subgroups, supported double cosets, and
test-function values match along `Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section UnramOrbitalMatch

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma scalar_mul_comm {K : Type*} [Field K] (z : Kˣ) (g : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) z * g =
      g * Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
  ext i j
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]

private lemma map_locMap_injective {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) :
    Function.Injective (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) :
      GL (Fin 2) (New.LocField u) →* GL (Fin 2) (New.LocField w)) := by
  intro a b hab
  exact Units.ext (Matrix.ext fun i j ↦
    (New.locMap (algebraMap F L) hw).injective
      (congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val i j) hab))

private lemma conjAct_locTwistedCompactModCenter_eq_self {L : Type} [Field L] [NumberField L]
    {w : New.FinPlace L} (σ_loc : New.LocField w →+* New.LocField w)
    (δ : GL (Fin 2) (New.LocField w)) {h : GL (Fin 2) (New.LocField w)}
    (hh : h ∈ locTwistedCentralizer σ_loc δ) :
    ConjAct.toConjAct h • locTwistedCompactModCenter σ_loc δ =
      locTwistedCompactModCenter σ_loc δ := by
  have hmem : ∀ g ∈ locTwistedCentralizer σ_loc δ,
      ∀ t ∈ locTwistedCompactModCenter σ_loc δ,
        g * t * g⁻¹ ∈ locTwistedCompactModCenter σ_loc δ := by
    intro g hg t ht
    change t ∈ (locTwistedCompactModCenter σ_loc δ).comap (MulAut.conj g).toMonoidHom
    have hle : locTwistedCompactModCenter σ_loc δ ≤
        (locTwistedCompactModCenter σ_loc δ).comap (MulAut.conj g).toMonoidHom := by
      rw [locTwistedCompactModCenter, sup_le_iff]
      constructor
      · rintro s ⟨⟨c, hc⟩, hsH⟩
        change g * s * g⁻¹ ∈ locTwistedCompactModCenter σ_loc δ
        have hcomm : g * s * g⁻¹ = s := by
          rw [← hc, (scalar_mul_comm c g).symm, mul_assoc, mul_inv_cancel, mul_one]
        rw [hcomm]
        exact Subgroup.mem_sup_left ⟨⟨c, hc⟩, hsH⟩
      · rw [Subgroup.closure_le]
        rintro s ⟨hsH, htr, hdet⟩
        change g * s * g⁻¹ ∈ locTwistedCompactModCenter σ_loc δ
        refine Subgroup.mem_sup_right (Subgroup.subset_closure ⟨?_, ?_, ?_⟩)
        · exact (locTwistedCentralizer σ_loc δ).mul_mem
            ((locTwistedCentralizer σ_loc δ).mul_mem hg hsH)
            ((locTwistedCentralizer σ_loc δ).inv_mem hg)
        · have htr_eq : (g * s * g⁻¹).val.trace = s.val.trace := by
            rw [Units.val_mul, Units.val_mul, mul_assoc, Matrix.trace_mul_comm, mul_assoc,
              ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
          rw [htr_eq]
          exact htr
        · have hdet_eq : (g * s * g⁻¹).val.det = s.val.det := by
            rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_assoc,
              mul_comm s.val.det, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, Matrix.det_one, one_mul]
          rw [hdet_eq]
          exact hdet
    exact hle ht
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, inv_inv]
  exact ⟨fun hx ↦ by simpa [mul_assoc] using hmem h hh (h⁻¹ * x * h) hx,
    fun hx ↦ hmem h⁻¹ ((locTwistedCentralizer σ_loc δ).inv_mem hh) x hx⟩

/-- **Unified double-coset matching along `map ι`**: if centralizers, compact-mod-center
subgroups, every supported double coset, and test-function values agree along `map ι`, then
`localTwistedOrbitalSum` equals `localOrbitalSum` term for term. -/
theorem unram_orbital_match_of_incl {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (hw_inert : w.q = u.q ^ p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (φ : GL (Fin 2) (New.LocField u) → ℂ) (Φ : GL (Fin 2) (New.LocField w) → ℂ)
    (hφ : ∀ g k, k ∈ locCenter u ⊔ locMaxCompact u → φ (k⁻¹ * g * k) = φ g)
    (hΦ : ∀ g k, k ∈ locCenter w ⊔ locMaxCompact w →
      Φ (k⁻¹ * g * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) k) = Φ g)
    (γ : GL (Fin 2) (New.LocField u)) (δ : GL (Fin 2) (New.LocField w))
    (hH : locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ =
      (locCentralizer γ).map (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)))
    (hT₀ : locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ =
      (locCompactModCenter γ).map
        (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)))
    (hdesc : ∀ x : GL (Fin 2) (New.LocField w),
      Φ (x⁻¹ * δ * Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix) x) ≠ 0 →
      ∃ x₀ : GL (Fin 2) (New.LocField u),
        ∃ h ∈ locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ,
          ∃ k ∈ locCenter w ⊔ locMaxCompact w,
            x = h * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀ * k)
    (hval : ∀ x₀ : GL (Fin 2) (New.LocField u),
      Φ ((Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀)⁻¹ * δ *
          Matrix.GeneralLinearGroup.map (New.locMap σ.toRingHom hw_fix)
            (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) x₀)) =
        φ (x₀⁻¹ * γ * x₀)) :
    localTwistedOrbitalSum (New.locMap σ.toRingHom hw_fix)
        (locTwistedCentralizer (New.locMap σ.toRingHom hw_fix) δ)
        (locTwistedCompactModCenter (New.locMap σ.toRingHom hw_fix) δ)
        (locMaxCompact w) Φ δ =
      localOrbitalSum (locCentralizer γ) (locCompactModCenter γ) (locMaxCompact u) φ γ := by
  let ι : GL (Fin 2) (New.LocField u) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw)
  let σ_loc := New.locMap σ.toRingHom hw_fix
  let map_σ : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ_loc
  let H_u := locCentralizer γ
  let T_u := locCompactModCenter γ
  let ZK_u := locCenter u ⊔ locMaxCompact u
  let H_w := locTwistedCentralizer σ_loc δ
  let T_w := locTwistedCompactModCenter σ_loc δ
  let ZK_w := locCenter w ⊔ locMaxCompact w
  have _ := hφ γ 1 ZK_u.one_mem
  have hH' : H_w = H_u.map ι := hH
  have hT₀' : T_w = T_u.map ι := hT₀
  have hι_inj : Function.Injective ι := map_locMap_injective hw
  have hZK : ∀ g : GL (Fin 2) (New.LocField u), ι g ∈ ZK_w ↔ g ∈ ZK_u :=
    unram_locMap_mem_center_sup_maxCompact_iff hw hp hdeg hw_inert σ hσ_ord hw_fix
  let termW : GL (Fin 2) (New.LocField w) → ℂ := fun g ↦
    let S := H_w ⊓ (ConjAct.toConjAct g • ZK_w)
    ((T_w.relIndex S : ℂ)⁻¹ * (S.relIndex T_w : ℂ)) * Φ (g⁻¹ * δ * map_σ g)
  let termU : GL (Fin 2) (New.LocField u) → ℂ := fun g ↦
    let S := H_u ⊓ (ConjAct.toConjAct g • ZK_u)
    ((T_u.relIndex S : ℂ)⁻¹ * (S.relIndex T_u : ℂ)) * φ (g⁻¹ * γ * g)
  have htermW_inv : ∀ g h k, h ∈ H_w → k ∈ ZK_w → termW (h * g * k) = termW g := by
    intro g h k hh hk
    dsimp only [termW]
    have hΦ_eq : Φ ((h * g * k)⁻¹ * δ * map_σ (h * g * k)) = Φ (g⁻¹ * δ * map_σ g) := by
      have hh' : h⁻¹ * δ * map_σ h = δ := hh
      have harg : (h * g * k)⁻¹ * δ * map_σ (h * g * k) =
          k⁻¹ * (g⁻¹ * δ * map_σ g) * map_σ k := by
        simp only [map_mul, mul_inv_rev]
        rw [show k⁻¹ * (g⁻¹ * h⁻¹) * δ * (map_σ h * map_σ g * map_σ k) =
          k⁻¹ * (g⁻¹ * (h⁻¹ * δ * map_σ h) * map_σ g) * map_σ k by group, hh']
      rw [harg]
      exact hΦ (g⁻¹ * δ * map_σ g) k hk
    have hS_eq : H_w ⊓ (ConjAct.toConjAct (h * g * k) • ZK_w) =
        ConjAct.toConjAct h • (H_w ⊓ (ConjAct.toConjAct g • ZK_w)) := by
      have hk_smul : ConjAct.toConjAct k • ZK_w = ZK_w :=
        Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hk)
      have hh_smul : ConjAct.toConjAct h • H_w = H_w :=
        Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hh)
      rw [map_mul, map_mul, mul_smul, mul_smul, hk_smul, Subgroup.smul_inf, hh_smul]
    have hT_smul : ConjAct.toConjAct h • T_w = T_w :=
      conjAct_locTwistedCompactModCenter_eq_self σ_loc δ hh
    let e := (MulAut.conj h).toMonoidHom
    have he_inj : Function.Injective e := (MulAut.conj h).injective
    have hconj_map : ∀ A : Subgroup (GL (Fin 2) (New.LocField w)),
        ConjAct.toConjAct h • A = A.map e := fun A ↦ by
      ext y
      simp only [e, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
        ConjAct.toConjAct_smul, inv_inv, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      exact ⟨fun hy ↦ ⟨h⁻¹ * y * h, hy, by group⟩,
        fun ⟨z, hz, hy⟩ ↦ by subst hy; simpa [mul_assoc] using hz⟩
    have hS_map : H_w ⊓ (ConjAct.toConjAct (h * g * k) • ZK_w) =
        (H_w ⊓ (ConjAct.toConjAct g • ZK_w)).map e := by rw [hS_eq, hconj_map]
    have hT_map : T_w = T_w.map e := by conv_lhs => rw [← hT_smul, hconj_map]
    have h1 : T_w.relIndex (H_w ⊓ (ConjAct.toConjAct (h * g * k) • ZK_w)) =
        T_w.relIndex (H_w ⊓ (ConjAct.toConjAct g • ZK_w)) := by
      conv_lhs => rw [hT_map, hS_map]
      exact Subgroup.relIndex_map_map_of_injective _ _ he_inj
    have h2 : (H_w ⊓ (ConjAct.toConjAct (h * g * k) • ZK_w)).relIndex T_w =
        (H_w ⊓ (ConjAct.toConjAct g • ZK_w)).relIndex T_w := by
      conv_lhs => rw [hT_map, hS_map]
      exact Subgroup.relIndex_map_map_of_injective _ _ he_inj
    rw [hΦ_eq, h1, h2]
  have hterm_eq : ∀ g₀ : GL (Fin 2) (New.LocField u), termW (ι g₀) = termU g₀ := fun g₀ ↦ by
    dsimp only [termW, termU]
    have hS_map : H_w ⊓ (ConjAct.toConjAct (ι g₀) • ZK_w) =
        (H_u ⊓ (ConjAct.toConjAct g₀ • ZK_u)).map ι := by
      ext y
      simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]
      constructor
      · rintro ⟨hyH, hyZK⟩
        rw [hH', Subgroup.mem_map] at hyH; obtain ⟨x, hxH, rfl⟩ := hyH
        refine ⟨x, ⟨hxH, ?_⟩, rfl⟩; rw [← hZK, map_mul, map_mul, map_inv]; exact hyZK
      · rintro ⟨x, ⟨hxH, hxZK⟩, rfl⟩
        exact ⟨hH'.symm ▸ Subgroup.mem_map.mpr ⟨x, hxH, rfl⟩,
          by rw [← map_inv, ← map_mul, ← map_mul, hZK]; exact hxZK⟩
    rw [show T_w.relIndex (H_w ⊓ (ConjAct.toConjAct (ι g₀) • ZK_w)) =
        T_u.relIndex (H_u ⊓ (ConjAct.toConjAct g₀ • ZK_u)) by
      rw [hT₀', hS_map]; exact Subgroup.relIndex_map_map_of_injective _ _ hι_inj,
      show (H_w ⊓ (ConjAct.toConjAct (ι g₀) • ZK_w)).relIndex T_w =
        (H_u ⊓ (ConjAct.toConjAct g₀ • ZK_u)).relIndex T_u by
      rw [hT₀', hS_map]; exact Subgroup.relIndex_map_map_of_injective _ _ hι_inj, hval g₀]
  let s_u := DoubleCoset.setoid (H_u : Set (GL (Fin 2) (New.LocField u)))
    (ZK_u : Set (GL (Fin 2) (New.LocField u)))
  let s_w := DoubleCoset.setoid (H_w : Set (GL (Fin 2) (New.LocField w)))
    (ZK_w : Set (GL (Fin 2) (New.LocField w)))
  let Q_u := _root_.Quotient s_u
  let Q_w := _root_.Quotient s_w
  let mkU (a : GL (Fin 2) (New.LocField u)) : Q_u := _root_.Quotient.mk s_u a
  let mkW (a : GL (Fin 2) (New.LocField w)) : Q_w := _root_.Quotient.mk s_w a
  have hmkU_eq : ∀ a b, mkU a = mkU b ↔ ∃ h ∈ H_u, ∃ k ∈ ZK_u, b = h * a * k := fun a b ↦ by
    rw [@_root_.Quotient.eq _ s_u a b]
    exact DoubleCoset.rel_iff (H := H_u) (K := ZK_u)
  have hmkW_eq : ∀ a b, mkW a = mkW b ↔ ∃ h ∈ H_w, ∃ k ∈ ZK_w, b = h * a * k := fun a b ↦ by
    rw [@_root_.Quotient.eq _ s_w a b]
    exact DoubleCoset.rel_iff (H := H_w) (K := ZK_w)
  let f (q₀ : Q_u) : Q_w := mkW (ι q₀.out)
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ by
    change mkW (ι q₁.out) = mkW (ι q₂.out) at hq; rw [hmkW_eq] at hq
    obtain ⟨h', hh', k', hk', h_eq⟩ := hq
    rw [hH', Subgroup.mem_map] at hh'; obtain ⟨h, hh, rfl⟩ := hh'
    have hk_mem : q₁.out⁻¹ * h⁻¹ * q₂.out ∈ ZK_u := by
      rw [← hZK, map_mul, map_mul, map_inv, map_inv]
      rwa [show (ι q₁.out)⁻¹ * (ι h)⁻¹ * ι q₂.out = k' by rw [h_eq]; group]
    rw [← @Quotient.out_eq' _ s_u q₁, ← @Quotient.out_eq' _ s_u q₂]
    exact (hmkU_eq q₁.out q₂.out).mpr ⟨h, hh, q₁.out⁻¹ * h⁻¹ * q₂.out, hk_mem, by group⟩
  have hf_term : ∀ q₀ : Q_u, termW (f q₀).out = termU q₀.out := fun q₀ ↦ by
    have hout : mkW (ι q₀.out) = mkW (f q₀).out := (@Quotient.out_eq' _ s_w (f q₀)).symm
    rw [hmkW_eq] at hout; obtain ⟨h, hh, k, hk, heq⟩ := hout
    rw [heq, htermW_inv (ι q₀.out) h k hh hk, hterm_eq q₀.out]
  have hsupp : Function.support (fun x : Q_w ↦ termW x.out) ⊆ Set.range f := fun x hx ↦ by
    rw [Function.mem_support] at hx
    obtain ⟨x₀, h, hh, k, hk, heq⟩ := hdesc x.out (right_ne_zero_of_mul hx)
    refine ⟨mkU x₀, ?_⟩
    have h₀out : mkU x₀ = mkU (mkU x₀).out := (@Quotient.out_eq' _ s_u (mkU x₀)).symm
    rw [hmkU_eq] at h₀out; obtain ⟨h₀, hh₀, k₀, hk₀, h₀eq⟩ := h₀out
    change mkW (ι (mkU x₀).out) = x
    rw [h₀eq, map_mul, map_mul, ← @Quotient.out_eq' _ s_w x, hmkW_eq]
    refine ⟨h * (ι h₀)⁻¹, H_w.mul_mem hh (H_w.inv_mem ?_), (ι k₀)⁻¹ * k,
      ZK_w.mul_mem (ZK_w.inv_mem ((hZK k₀).mpr hk₀)) hk, by rw [heq]; dsimp only [ι]; group⟩
    rw [hH', Subgroup.mem_map]; exact ⟨h₀, hh₀, rfl⟩
  unfold localTwistedOrbitalSum localOrbitalSum
  change ∑ᶠ x : Q_w, termW x.out = ∑ᶠ q₀ : Q_u, termU q₀.out
  rw [show (∑ᶠ x : Q_w, termW x.out) =
      ∑ᶠ x : Q_w, (Set.range f).indicator (fun y : Q_w ↦ termW y.out) x by
    rw [Set.indicator_eq_self.mpr hsupp], ← finsum_mem_def,
    finsum_mem_range (f := fun y : Q_w ↦ termW y.out) hf_inj]
  exact finsum_congr hf_term

end UnramOrbitalMatch

end Lib.HilbertGalois.BaseChange
