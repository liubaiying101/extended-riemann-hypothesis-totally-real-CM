module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs

/-!
# Generic helpers for the wild local orbital matching

Constants and level/test-function bookkeeping used by the `LocalWild*` modules:
* `locWildSplitWeight`, `locWildTwistedCount`: the two explicit constants `c_F`, `c_L` with
  `O_γ(φ) = c_F * ω(b)⁻¹` and `TO_δ(Φ) = c_L * ω(N β₂)⁻¹` (so `C_v = c_L / c_F`);
* `mem_locGamma0_iff`, `mem_locCenter_sup_iff`: entrywise descriptions of `Γ₀(v^r)` and `Z_v ⊔ K`;
* `localDoubleCosetTestFn_*`: support, bi-invariance, conjugation invariance and value of
  `localDoubleCosetTestFn` (independence of the chosen central scalar).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.BaseChange

section WildOrbitalHelpers

variable {F : Type} [Field F] [NumberField F]

/-- The split-side constant `c_F = [T₀ : T₀ ⊓ S]⁻¹ * [T₀ : S ⊓ T₀]`-weight of the diagonal torus
`T = locCentralizer (diag(x, 1))` against `S = T ⊓ (Z_v ⊔ K)` and `T₀ = locCompactModCenter`. -/
def locWildSplitWeight (v : New.FinPlace F) (x : (New.LocField v)ˣ)
    (K : Subgroup (GL (Fin 2) (New.LocField v))) : ℂ :=
  let T := locCentralizer (TauCeti.diagGL ![x, 1])
  let T₀ := locCompactModCenter (TauCeti.diagGL ![x, 1])
  let S := T ⊓ (locCenter v ⊔ K)
  ((T₀.relIndex S : ℂ)⁻¹ * (S.relIndex T₀ : ℂ))

/-- The twisted-side constant `c_L`: number of double cosets in `T_τ \ GL₂ / (Z ⊔ K)` meeting the
diagonal torus, where `T_τ = locTwistedCentralizer τ (diag(x, 1))` (junk value `0` if infinite). -/
def locWildTwistedCount {w : New.FinPlace F} (τ : New.LocField w →+* New.LocField w)
    (x : (New.LocField w)ˣ) (K : Subgroup (GL (Fin 2) (New.LocField w))) : ℂ :=
  (Nat.card {q : DoubleCoset.Quotient
      (locTwistedCentralizer τ (TauCeti.diagGL ![x, 1]) : Set (GL (Fin 2) (New.LocField w)))
      (locCenter w ⊔ K : Subgroup (GL (Fin 2) (New.LocField w))) //
    ∃ t₁ t₂ : (New.LocField w)ˣ,
      q = DoubleCoset.mk (locTwistedCentralizer τ (TauCeti.diagGL ![x, 1])) (locCenter w ⊔ K)
        (TauCeti.diagGL ![t₁, t₂])} : ℂ)

/-- Entrywise description of `Γ₀(v^r)`: integral entries, unit determinant, `(1, 0) ∈ v^r`. -/
theorem mem_locGamma0_iff {v : New.FinPlace F} {r : ℕ} {g : GL (Fin 2) (New.LocField v)} :
    g ∈ locGamma0 v r ↔ (∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 ∧
      Valued.v (g.val 1 0) ≤ WithZero.exp (-(r : ℤ)) := by
  constructor
  · rintro ⟨M, rfl, h10⟩
    refine ⟨fun i j ↦ New.mem_LocInt.mp (M.val i j).prop, ?_, h10⟩
    have h1 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) M.val.det) ≤ 1 :=
      New.mem_LocInt.mp M.val.det.prop
    have h2 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) (M⁻¹).val.det) ≤ 1 :=
      New.mem_LocInt.mp (M⁻¹).val.det.prop
    have hmul : algebraMap (New.LocInt v) (New.LocField v) M.val.det *
        algebraMap (New.LocInt v) (New.LocField v) (M⁻¹).val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one, map_one]
    rw [show (Matrix.GeneralLinearGroup.map
        (algebraMap (New.LocInt v) (New.LocField v)) M).val.det =
        algebraMap (New.LocInt v) (New.LocField v) M.val.det by simp [Matrix.det_fin_two]]
    refine le_antisymm h1 (le_of_not_gt fun hlt ↦ ?_)
    have : Valued.v (1 : New.LocField v) < 1 := by
      rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt h2
    simp at this
  · rintro ⟨hent, hdet, h10⟩
    have hdet_inv : (g.val.det)⁻¹ ∈ New.LocInt v :=
      New.mem_LocInt.mpr (by rw [map_inv₀, hdet, inv_one])
    have hinv_eq : (g⁻¹).val = (g.val.det)⁻¹ • g.val.adjugate := by
      have h1 : g.val * ((g.val.det)⁻¹ • g.val.adjugate) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
          inv_mul_cancel₀ (fun h ↦ by simp [h] at hdet), one_smul]
      calc (g⁻¹).val = ((g⁻¹).val * g.val) * ((g.val.det)⁻¹ • g.val.adjugate) := by
            rw [Matrix.mul_assoc, h1, Matrix.mul_one]
        _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hinv_ent : ∀ i j, (g⁻¹).val i j ∈ New.LocInt v := fun i j ↦ by
      rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]
      refine Subring.mul_mem _ hdet_inv ?_
      rw [Matrix.adjugate_fin_two]; fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, hent]
    refine ⟨⟨Matrix.of fun i j ↦ ⟨g.val i j, New.mem_LocInt.mpr (hent i j)⟩,
      Matrix.of fun i j ↦ ⟨(g⁻¹).val i j, hinv_ent i j⟩,
      funext fun i ↦ funext fun j ↦ Subtype.ext <| by
        by_cases hij : i = j <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hij] using
          congrFun (congrFun (show g.val * (g⁻¹).val = 1 by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) i) j,
      funext fun i ↦ funext fun j ↦ Subtype.ext <| by
        by_cases hij : i = j <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hij] using
          congrFun (congrFun (show (g⁻¹).val * g.val = 1 by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) i) j⟩,
      by ext i j; rfl, h10⟩

/-- Elements of `Z_v ⊔ K` are exactly the products `scalar z * k'` with `k' ∈ K`. -/
theorem mem_locCenter_sup_iff {v : New.FinPlace F} {K : Subgroup (GL (Fin 2) (New.LocField v))}
    {k : GL (Fin 2) (New.LocField v)} :
    k ∈ locCenter v ⊔ K ↔ ∃ (z : (New.LocField v)ˣ) (k' : GL (Fin 2) (New.LocField v)),
      k' ∈ K ∧ k = Matrix.GeneralLinearGroup.scalar (Fin 2) z * k' := by
  let P : Subgroup (GL (Fin 2) (New.LocField v)) :=
    { carrier := {x | ∃ (z : (New.LocField v)ˣ) (k' : GL (Fin 2) (New.LocField v)),
        k' ∈ K ∧ x = Matrix.GeneralLinearGroup.scalar (Fin 2) z * k'}
      one_mem' := ⟨1, 1, K.one_mem, by simp⟩
      mul_mem' := by
        rintro a b ⟨za, ka, hka, rfl⟩ ⟨zb, kb, hkb, rfl⟩
        refine ⟨za * zb, ka * kb, K.mul_mem hka hkb, ?_⟩
        rw [map_mul, mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) za),
          ← mul_assoc ka (Matrix.GeneralLinearGroup.scalar (Fin 2) zb) kb,
          ← Matrix.GeneralLinearGroup.scalar_commute zb ka, mul_assoc, mul_assoc]
      inv_mem' := by
        rintro a ⟨z, ka, hka, rfl⟩
        refine ⟨z⁻¹, ka⁻¹, K.inv_mem hka, ?_⟩
        rw [mul_inv_rev, ← map_inv, Matrix.GeneralLinearGroup.scalar_commute z⁻¹ ka⁻¹] }
  constructor
  · exact fun hk ↦ (sup_le (fun _ ⟨z, hz⟩ ↦ ⟨z, 1, K.one_mem, by simp [← hz]⟩)
      (fun x hx ↦ ⟨1, x, hx, by simp⟩) : locCenter v ⊔ K ≤ P) hk
  · rintro ⟨z, k', hk', rfl⟩
    exact mul_mem (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right hk')

/-- A nonzero value of `localDoubleCosetTestFn` forces `g ∈ Z_v · K g₀ K`. -/
theorem exists_of_localDoubleCosetTestFn_ne_zero {v : New.FinPlace F}
    {ω : (New.LocField v)ˣ →* ℂˣ} {K : Subgroup (GL (Fin 2) (New.LocField v))}
    {g₀ g : GL (Fin 2) (New.LocField v)} (h : localDoubleCosetTestFn ω K g₀ g ≠ 0) :
    ∃ z : (New.LocField v)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈
      (K : Set (GL (Fin 2) (New.LocField v))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField v))) := by
  by_contra hneg
  simp only [localDoubleCosetTestFn, hneg, ↓reduceDIte, ne_eq, not_true_eq_false] at h

/-- `localDoubleCosetTestFn ω K g₀` is bi-`K`-invariant (for arbitrary `ω`, `K`, `g₀`). -/
theorem localDoubleCosetTestFn_mul_mem {v : New.FinPlace F} (ω : (New.LocField v)ˣ →* ℂˣ)
    (K : Subgroup (GL (Fin 2) (New.LocField v))) (g₀ g : GL (Fin 2) (New.LocField v))
    {k₁ k₂ : GL (Fin 2) (New.LocField v)} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) :
    localDoubleCosetTestFn ω K g₀ (k₁ * g * k₂) = localDoubleCosetTestFn ω K g₀ g := by
  let S : Set (GL (Fin 2) (New.LocField v)) :=
    (K : Set (GL (Fin 2) (New.LocField v))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField v)))
  have hmem_iff : ∀ x : GL (Fin 2) (New.LocField v), k₁ * x * k₂ ∈ S ↔ x ∈ S := fun x ↦ by
    constructor
    · rintro ⟨_, ⟨a, ha, x₀, hx₀, rfl⟩, b, hb, hEq⟩
      rw [Set.mem_singleton_iff] at hx₀
      refine ⟨k₁⁻¹ * a * g₀, ⟨k₁⁻¹ * a, K.mul_mem (K.inv_mem hk₁) ha, g₀, rfl, rfl⟩,
        b * k₂⁻¹, K.mul_mem hb (K.inv_mem hk₂), ?_⟩
      calc (k₁⁻¹ * a * g₀) * (b * k₂⁻¹) = k₁⁻¹ * (a * x₀ * b) * k₂⁻¹ := by rw [hx₀]; group
        _ = k₁⁻¹ * (k₁ * x * k₂) * k₂⁻¹ := by dsimp only at hEq; rw [hEq]
        _ = x := by group
    · rintro ⟨_, ⟨a, ha, x₀, hx₀, rfl⟩, b, hb, rfl⟩
      rw [Set.mem_singleton_iff] at hx₀
      refine ⟨k₁ * a * g₀, ⟨k₁ * a, K.mul_mem hk₁ ha, g₀, rfl, rfl⟩,
        b * k₂, K.mul_mem hb hk₂, by rw [hx₀]; group⟩
  have hpred : (fun z : (New.LocField v)ˣ ↦
      (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (k₁ * g * k₂) ∈ S) =
      (fun z : (New.LocField v)ˣ ↦
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈ S) := by
    ext z
    rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (k₁ * g * k₂) =
        k₁ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) * k₂ by
      rw [← map_inv, ← mul_assoc _ (k₁ * g) k₂, ← mul_assoc _ k₁ g,
        Matrix.GeneralLinearGroup.scalar_commute z⁻¹ k₁, mul_assoc k₁, mul_assoc],
      hmem_iff]
  let F : ((New.LocField v)ˣ → Prop) → ℂ := fun P ↦
    open scoped Classical in if h : ∃ z, P z then (ω h.choose : ℂ)⁻¹ else 0
  exact congrArg F hpred

/-- `localDoubleCosetTestFn ω K g₀` is invariant under conjugation by `Z_v ⊔ K`. -/
theorem localDoubleCosetTestFn_conj_mem_sup {v : New.FinPlace F} (ω : (New.LocField v)ˣ →* ℂˣ)
    (K : Subgroup (GL (Fin 2) (New.LocField v))) (g₀ g : GL (Fin 2) (New.LocField v))
    {k : GL (Fin 2) (New.LocField v)} (hk : k ∈ locCenter v ⊔ K) :
    localDoubleCosetTestFn ω K g₀ (k⁻¹ * g * k) = localDoubleCosetTestFn ω K g₀ g := by
  obtain ⟨z, k', hk', rfl⟩ := mem_locCenter_sup_iff.mp hk
  have hconj : (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k')⁻¹ * g *
      (Matrix.GeneralLinearGroup.scalar (Fin 2) z * k') = k'⁻¹ * g * k' := by
    rw [mul_inv_rev, mul_assoc k'⁻¹ (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ g, ← map_inv,
      Matrix.GeneralLinearGroup.scalar_commute z⁻¹ g, ← mul_assoc k'⁻¹ g,
      mul_assoc (k'⁻¹ * g) (Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹),
      map_inv, ← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹,
      inv_mul_cancel, one_mul]
  rw [hconj]
  exact localDoubleCosetTestFn_mul_mem ω K g₀ g (K.inv_mem hk') hk'

/-- Value of `localDoubleCosetTestFn` on `scalar z * (K g₀ K)`, provided `ω` kills every central
scalar `s` stabilizing some element of `K g₀ K` (this makes the chosen scalar irrelevant). -/
theorem localDoubleCosetTestFn_eq_of_mem {v : New.FinPlace F} (ω : (New.LocField v)ˣ →* ℂˣ)
    (K : Subgroup (GL (Fin 2) (New.LocField v))) (g₀ : GL (Fin 2) (New.LocField v))
    (hω : ∀ (s : (New.LocField v)ˣ) (g : GL (Fin 2) (New.LocField v)),
      g ∈ (K : Set (GL (Fin 2) (New.LocField v))) * {g₀} *
        (K : Set (GL (Fin 2) (New.LocField v))) →
      Matrix.GeneralLinearGroup.scalar (Fin 2) s * g ∈
        (K : Set (GL (Fin 2) (New.LocField v))) * {g₀} *
          (K : Set (GL (Fin 2) (New.LocField v))) → ω s = 1)
    {g : GL (Fin 2) (New.LocField v)} {z : (New.LocField v)ˣ}
    (hz : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈
      (K : Set (GL (Fin 2) (New.LocField v))) * {g₀} * (K : Set (GL (Fin 2) (New.LocField v)))) :
    localDoubleCosetTestFn ω K g₀ g = ((ω z : ℂˣ) : ℂ)⁻¹ := by
  have hex : ∃ z' : (New.LocField v)ˣ,
      (Matrix.GeneralLinearGroup.scalar (Fin 2) z')⁻¹ * g ∈
        (K : Set (GL (Fin 2) (New.LocField v))) * {g₀} *
          (K : Set (GL (Fin 2) (New.LocField v))) := ⟨z, hz⟩
  simp only [localDoubleCosetTestFn, hex, ↓reduceDIte]
  have hmul : Matrix.GeneralLinearGroup.scalar (Fin 2) (hex.choose⁻¹ * z) *
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) hex.choose)⁻¹ * g := by
    simp only [map_mul, map_inv]; group
  have hs := hω (hex.choose⁻¹ * z) ((Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g) hz
    (hmul ▸ hex.choose_spec)
  rw [map_mul, map_inv, inv_mul_eq_one] at hs
  rw [hs]

end WildOrbitalHelpers

end Lib.HilbertGalois.BaseChange
