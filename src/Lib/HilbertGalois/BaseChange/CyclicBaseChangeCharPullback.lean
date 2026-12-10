module

public import Lib.Adelic.Adeles.IdeleModulus
public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
public import Lib.HilbertGalois.BaseChange.BaseChangeQuatDefs
import Lib.HilbertGalois.BaseChange.QuatHeckeGaloisOps
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Central character pullback along `adeleNorm` and cyclic Galois action

Transfers the `QuatOrdinaryData` central character fields from `ω` on `F` to
`ω_L = ω ∘ Units.map (New.adeleNorm F L)` on `L`, plus finite-order cyclic Galois helpers:
* `omega_pullback_open`, `omega_pullback_principal`, `omega_pullback_unit_vals_O'`,
  `omega_pullback_unif_val_O'`, `omega_pullback_unif_eq_of_split`;
* `exists_iterate_comap_eq`: `<σ⁻¹>` acts transitively on finite places of `L` above a place of `F`;
* `galoisAdelic_mem_iff_of_orderOf`: forward `σ`-stability of `K_L` implies two-sided invariance.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

private lemma unit_of_v_eq_one {F : Type} [Field F] [NumberField F] {v : New.FinPlace F}
    {x : (New.LocField v)ˣ} (hx : Valued.v x.val = 1) :
    ∃ u : (New.LocInt v)ˣ, Units.map (New.LocInt v).subtype.toMonoidHom u = x := by
  have hx1 : x.val ∈ New.LocInt v := New.mem_LocInt.mpr hx.le
  have hx2 : x⁻¹.val ∈ New.LocInt v := New.mem_LocInt.mpr (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one])
  exact ⟨⟨⟨x.val, hx1⟩, ⟨x⁻¹.val, hx2⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩,
    Units.ext rfl⟩

private lemma adeleNorm_locIdele_uniformizer
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) (hw_q : w.q = u.q) :
    ∃ u₀ : (New.LocInt u)ˣ,
      Units.map (New.adeleNorm F L) (New.locIdele w (New.uniformizer w)) =
        New.locIdele u (Units.map (New.LocInt u).subtype.toMonoidHom u₀ * New.uniformizer u) := by
  subst hw
  set y : (New.LocField (w.below F))ˣ :=
    New.localNorm F w (New.uniformizer w) * (New.uniformizer (w.below F))⁻¹
  have hy_norm : Valued.v (New.localNorm F w (New.uniformizer w)).val = WithZero.exp (-1) := by
    rw [New.v_localNorm (f := 1) (by rw [pow_one, hw_q]) (New.uniformizer w), pow_one,
      New.v_uniformizer]
  have hy_val : Valued.v y.val = 1 := by
    change Valued.v ((New.localNorm F w (New.uniformizer w)).val *
      ((New.uniformizer (w.below F))⁻¹ : (New.LocField (w.below F))ˣ).val) = 1
    rw [map_mul, hy_norm, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  obtain ⟨u₀, hu₀⟩ := unit_of_v_eq_one hy_val
  refine ⟨u₀, ?_⟩
  rw [New.adeleNorm_locIdele, hu₀]
  congr 1
  simp [y]

section CharPullback

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- Pulling back a continuous finite-idele character `ω` along `New.adeleNorm F L` preserves
openness of the kernel. -/
theorem omega_pullback_open (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (hω_open : IsOpen (ω.ker : Set (New.𝔸f F)ˣ)) :
    IsOpen (((ω.comp (Units.map (New.adeleNorm F L))).ker : Subgroup (New.𝔸f L)ˣ) :
      Set (New.𝔸f L)ˣ) :=
  hω_open.preimage (New.continuous_adeleNorm F L).units_map

/-- Pulling back `ω` along `New.adeleNorm F L` preserves the principal-idele weight condition
`ω_L(principalIdele z) = (Norm_{L/ℚ} z)^{k - 2}`. -/
theorem omega_pullback_principal (k : ℕ) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (hω_prin : ∀ z : Fˣ, (ω (New.principalIdele z) : ℂ) = (Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2))
    (z : Lˣ) :
    ((ω.comp (Units.map (New.adeleNorm F L))) (New.principalIdele z) : ℂ) =
      (Algebra.norm ℚ (z : L) : ℂ) ^ (k - 2) := by
  let nz : Fˣ := Units.map (Algebra.norm F : L →* F) z
  have hnorm : Units.map (New.adeleNorm F L) (New.principalIdele z) = New.principalIdele nz := by
    ext1
    change New.adeleNorm F L (algebraMap L (New.𝔸f L) (z : L)) =
      algebraMap F (New.𝔸f F) (Algebra.norm F (z : L))
    exact New.adeleNorm_algebraMap F L (z : L)
  rw [MonoidHom.comp_apply, hnorm, hω_prin nz]
  congr 1
  change (Algebra.norm ℚ (Algebra.norm F (z : L)) : ℂ) = (Algebra.norm ℚ (z : L) : ℂ)
  rw [Algebra.norm_norm]

/-- Pulling back `ω` preserves `O'ˣ`-valuedness on local units at a place `w_v` over `v` with
`w_v.q = v.q`. -/
theorem omega_pullback_unit_vals_O' {O' : Type*} [CommRing O'] {ι : O' →+* ℂ}
    (ω : (New.𝔸f F)ˣ →* ℂˣ) {v : New.FinPlace F} {w_v : New.FinPlace L}
    (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hω_u : ∀ u : (New.LocInt v)ˣ,
      ∃ c : O'ˣ, ι (c : O') = ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u)))
    (u : (New.LocInt w_v)ˣ) :
    ∃ c : O'ˣ, ι (c : O') =
      (ω.comp (Units.map (New.adeleNorm F L)))
        (New.locIdele w_v (Units.map (New.LocInt w_v).subtype.toMonoidHom u)) := by
  subst hw_v
  set u_loc : (New.LocField w_v)ˣ := Units.map (New.LocInt w_v).subtype.toMonoidHom u
  have hu_val : Valued.v u_loc.val = 1 := by
    refine le_antisymm (New.mem_LocInt.mp (u : New.LocInt w_v).prop) ?_
    have hinv : Valued.v u_loc⁻¹.val ≤ 1 := New.mem_LocInt.mp ((u⁻¹ : (New.LocInt w_v)ˣ) : New.LocInt w_v).prop
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hinv
    exact (inv_le_one₀ (pos_iff_ne_zero.mpr (mt (Valuation.zero_iff _).mp u_loc.ne_zero))).mp hinv
  have hnorm_val : Valued.v (New.localNorm F w_v u_loc).val = 1 := by
    rw [New.v_localNorm (f := 1) (by rw [pow_one, hw_v_q]) u_loc, pow_one, hu_val]
  obtain ⟨u', hu'⟩ := unit_of_v_eq_one hnorm_val
  obtain ⟨c, hc⟩ := hω_u u'
  refine ⟨c, ?_⟩
  rw [hc, MonoidHom.comp_apply, New.adeleNorm_locIdele, hu']

/-- Pulling back `ω` preserves the uniformizer integrality condition at `w_v` over `v` with
`w_v.q = v.q`. -/
theorem omega_pullback_unif_val_O' {k : ℕ} {O' : Type*} [CommRing O'] {ι : O' →+* ℂ}
    (ω : (New.𝔸f F)ˣ →* ℂˣ) {v : New.FinPlace F} {w_v : New.FinPlace L}
    (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hω_u : ∀ u : (New.LocInt v)ˣ,
      ∃ c : O'ˣ, ι (c : O') = ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u)))
    (hω_unif : ∃ c : O'ˣ,
      (ω (New.locIdele v (New.uniformizer v)) : ℂ) = ι (c : O') * (v.q : ℂ) ^ (k - 2)) :
    ∃ c : O'ˣ,
      ((ω.comp (Units.map (New.adeleNorm F L))) (New.locIdele w_v (New.uniformizer w_v)) : ℂ) =
        ι (c : O') * (w_v.q : ℂ) ^ (k - 2) := by
  obtain ⟨u₀, hu₀⟩ := adeleNorm_locIdele_uniformizer hw_v hw_v_q
  obtain ⟨c₁, hc₁⟩ := hω_u u₀
  obtain ⟨c₂, hc₂⟩ := hω_unif
  refine ⟨c₁ * c₂, ?_⟩
  rw [MonoidHom.comp_apply, hu₀, map_mul, map_mul]
  simp only [Units.val_mul, ← hc₁, hc₂, hw_v_q, map_mul]
  ring

/-- At a place `u` where `K` is maximal compact and supports a nonzero form of central character
`ω`, `ω` is unramified at `u`, so `(ω ∘ adeleNorm)(ϖ_w) = ω(ϖ_u)` for any `w ∣ u` with
`w.q = u.q`. -/
theorem omega_pullback_unif_eq_of_split [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (k : ℕ) (K : Subgroup D.QuatAdelic) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    {f : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf_mem : f ∈ DefiniteQuatFormsChar D k K ω) (hf_ne : f ≠ 0)
    {u : New.FinPlace F}
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (hmax : IsMaximalCompactAt D K u φ_u)
    {w : New.FinPlace L} (hw : w.below F = u) (hw_q : w.q = u.q) :
    ((ω.comp (Units.map (New.adeleNorm F L))) (New.locIdele w (New.uniformizer w)) : ℂ) =
      (ω (New.locIdele u (New.uniformizer u)) : ℂ) := by
  obtain ⟨u₀, hu₀⟩ := adeleNorm_locIdele_uniformizer hw hw_q
  set a : (New.LocField u)ˣ := Units.map (New.LocInt u).subtype.toMonoidHom u₀
  have hdiag : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u₀) = TauCeti.diagGL ![a, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, TauCeti.diagGL_apply]
  have hmemK : D.scalarAdelic (New.locIdele u a) ∈ K := by
    rw [← diagAtPlace_diag_eq_scalarAdelic D u φ_u a, QuatAlg.diagAtPlace, ← hdiag]
    exact hmax.1 (Matrix.GeneralLinearGroup.scalar (Fin 2) u₀)
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hf_ne
  have hact1 : f (g * D.scalarAdelic (New.locIdele u a)) = f g := hf_mem.1.2.2 _ hmemK g
  have hact2 : f (g * D.scalarAdelic (New.locIdele u a)) =
      (ω (New.locIdele u a) : ℂ) • f g := hf_mem.2 (New.locIdele u a) g
  have hωa : (ω (New.locIdele u a) : ℂ) = 1 := by
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hg
    have heq := congrFun (hact2.symm.trans hact1) idx
    simp only [Pi.smul_apply, smul_eq_mul] at heq
    exact mul_right_cancel₀ hidx (by simpa using heq)
  rw [MonoidHom.comp_apply, hu₀, map_mul, map_mul]
  simp only [Units.val_mul, hωa, one_mul]

/-- For a cyclic Galois extension `L / F` generated by `σ` of order `p = [L : F]`, iterates of
`w ↦ w.comap σ.symm` act transitively on each fiber of `New.FinPlace.below F`. -/
theorem exists_iterate_comap_eq [IsGalois F L] {p : ℕ} (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    {w₁ w₂ : New.FinPlace L} (hbelow : w₁.below F = w₂.below F) :
    ∃ m : ℕ, (New.FinPlace.comap σ.symm.toRingHom)^[m] w₁ = w₂ := by
  obtain ⟨g, hg⟩ := New.FinPlace.exists_gal_comap_eq hbelow
  have hcard : Nat.card (L ≃ₐ[F] L) = p :=
    (IsGalois.card_aut_eq_finrank F L).trans hdeg
  have hord_symm : orderOf σ.symm = p := by
    change orderOf σ⁻¹ = p
    rw [orderOf_inv, hσ_ord]
  have hzpow : Subgroup.zpowers σ.symm = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_symm, hcard]
  have hg_mem : g ∈ Subgroup.zpowers σ.symm := hzpow ▸ Subgroup.mem_top g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
  have hp_pos : 0 < p := hdeg ▸ Module.finrank_pos
  have hk_mod : σ.symm ^ (k % (p : ℤ)).toNat = g := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity)),
      ← hord_symm, zpow_mod_orderOf, hk]
  refine ⟨(k % (p : ℤ)).toNat, ?_⟩
  have hiter : ∀ n : ℕ, (New.FinPlace.comap σ.symm.toRingHom)^[n] w₁ =
      New.FinPlace.comap (σ.symm ^ n).toRingHom w₁ := by
    intro n
    induction n with
    | zero =>
      ext x
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      ext x
      rfl
  rw [hiter, hk_mod]
  exact hg

/-- A subgroup `K_L` preserved by `galoisAdelic D σ` for a finite-order `σ` is preserved in both
directions (`g ∈ K_L ↔ galoisAdelic D σ g ∈ K_L`). -/
theorem galoisAdelic_mem_iff_of_orderOf (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    {p : ℕ} (hp : 0 < p) (hσ_ord : orderOf σ = p)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_gal : ∀ g ∈ K_L, galoisAdelic D σ g ∈ K_L) :
    ∀ g : (baseChangeQuat D L).QuatAdelic, g ∈ K_L ↔ galoisAdelic D σ g ∈ K_L := by
  intro g
  have _ := ‹NumberField F›
  refine ⟨hK_gal g, fun hσg ↦ ?_⟩
  have hiter_mem : ∀ n : ℕ, ∀ x ∈ K_L, (galoisAdelic D σ)^[n] x ∈ K_L := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [Function.iterate_succ_apply']; exact hK_gal _ (ih x hx)
  have hiter_pow : ∀ n : ℕ, ∀ x : (baseChangeQuat D L).QuatAdelic,
      (galoisAdelic D σ)^[n] x = galoisAdelic D (σ ^ n) x := by
    intro n
    induction n with
    | zero =>
      intro x
      refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
        exact (New.adeleMap_id _).symm
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, pow_succ']
      have hcomp : ((σ * σ ^ n : L ≃ₐ[F] L) : L →+* L) =
          (σ : L →+* L).comp ((σ ^ n : L ≃ₐ[F] L) : L →+* L) := RingHom.ext fun _ ↦ rfl
      refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
        exact (New.adeleMap_adeleMap (σ : L →+* L) ((σ ^ n : L ≃ₐ[F] L) : L →+* L) _).trans
          (congrArg (fun f ↦ New.adeleMap f _) hcomp.symm)
  have hp_eq : (galoisAdelic D σ)^[p - 1] (galoisAdelic D σ g) = g := by
    rw [← Function.iterate_succ_apply (galoisAdelic D σ) (p - 1) g, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp, hiter_pow p g, ← hσ_ord, pow_orderOf_eq_one]
    refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
      exact New.adeleMap_id _
  rw [← hp_eq]
  exact hiter_mem (p - 1) (galoisAdelic D σ g) hσg

end CharPullback

end Lib.HilbertGalois.BaseChange
