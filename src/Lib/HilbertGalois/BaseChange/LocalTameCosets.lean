module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Left coset representatives of `GL₂(𝓞_u) diag(ϖ_u, 1) GL₂(𝓞_u)` for any uniformizer

Purely local vocabulary for the spherical-to-`U_u` stabilization at a place `u`:
* `tameResLift`, `tameUpperRep`, `tameSphRep`: chosen lifts `b̃` of residue classes and the
  matrices `n(b̃) diag(x, 1)`, `diag(1, x)` for an ARBITRARY uniformizer `x` of `F_u`;
* `tame_val_lt_one_iff`, `val_tameResLift_le`, `tameResLift_eq_of_val_sub_lt`,
  `exists_val_sub_tameResLift_lt`: elementary facts on valuations and lifts;
* `mem_locMaxCompact_of_entries`: integral entries and unit determinant give `GL₂(𝓞_u)`;
* `locMaxCompact_tame_coset_reps`: the `q + 1` matrices `tameSphRep x` represent the left cosets
  of `GL₂(𝓞_u)` in `GL₂(𝓞_u) diag(ϖ_u, 1) GL₂(𝓞_u)` (`ϖ_u = New.uniformizer u`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TameCosets

variable {F : Type} [Field F] [NumberField F]

/-- A chosen lift to `𝓞_u ⊆ F_u` of a residue class `b ∈ k_u`. -/
def tameResLift (u : New.FinPlace F) (b : New.ResField u) : New.LocField u :=
  ((Function.surjInv (IsLocalRing.residue_surjective (R := New.LocInt u)) b : New.LocInt u) :
    New.LocField u)

/-- The upper-triangular matrix `n(b̃) * diag(x, 1) = !![x, b̃; 0, 1]`. -/
def tameUpperRep {u : New.FinPlace F} (x : (New.LocField u)ˣ) (b : New.ResField u) :
    GL (Fin 2) (New.LocField u) :=
  Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) * TauCeti.diagGL ![x, 1]

/-- The `q + 1` spherical coset representatives: `diag(1, x)` and `n(b̃) * diag(x, 1)`. -/
def tameSphRep {u : New.FinPlace F} (x : (New.LocField u)ˣ) (o : Option (New.ResField u)) :
    GL (Fin 2) (New.LocField u) :=
  o.elim (TauCeti.diagGL ![1, x]) (tameUpperRep x)

/-- In `F_u`, `v y < 1` iff `v y ≤ exp (-1)`. -/
theorem tame_val_lt_one_iff {u : New.FinPlace F} {y : New.LocField u} :
    Valued.v y < 1 ↔ Valued.v y ≤ WithZero.exp (-1) := by
  rcases eq_or_ne (Valued.v y) 0 with h0 | hne
  · simp [h0]
  · rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

/-- The chosen lifts are integral. -/
theorem val_tameResLift_le (u : New.FinPlace F) (b : New.ResField u) :
    Valued.v (tameResLift u b) ≤ 1 := by
  exact New.mem_LocInt.mp
    (Function.surjInv (IsLocalRing.residue_surjective (R := New.LocInt u)) b).prop

/-- Two chosen lifts congruent modulo the maximal ideal lift the same residue class. -/
theorem tameResLift_eq_of_val_sub_lt {u : New.FinPlace F} {b b' : New.ResField u}
    (h : Valued.v (tameResLift u b - tameResLift u b') < 1) : b = b' := by
  have e (c : New.ResField u) : IsLocalRing.residue (New.LocInt u)
      (Function.surjInv (IsLocalRing.residue_surjective (R := New.LocInt u)) c) = c :=
    Function.surjInv_eq _ c
  exact (e b).symm.trans ((New.residue_eq_iff_valuation_sub_lt_one.mpr h).trans (e b'))

/-- Every integral element of `F_u` is congruent to a chosen lift modulo the maximal ideal. -/
theorem exists_val_sub_tameResLift_lt {u : New.FinPlace F} {y : New.LocField u}
    (hy : Valued.v y ≤ 1) : ∃ b : New.ResField u, Valued.v (y - tameResLift u b) < 1 := by
  let y' : New.LocInt u := ⟨y, New.mem_LocInt.mpr hy⟩
  refine ⟨IsLocalRing.residue (New.LocInt u) y', ?_⟩
  exact New.residue_eq_iff_valuation_sub_lt_one.mp (Function.surjInv_eq
    (IsLocalRing.residue_surjective (R := New.LocInt u))
    (IsLocalRing.residue (New.LocInt u) y')).symm

/-- A matrix in `GL₂(F_u)` with integral entries and unit determinant lies in `GL₂(𝓞_u)`. -/
theorem mem_locMaxCompact_of_entries {u : New.FinPlace F} (g : GL (Fin 2) (New.LocField u))
    (hent : ∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1) (hdet : Valued.v g.val.det = 1) :
    g ∈ locMaxCompact u := by
  have hdet_inv : (g.val.det)⁻¹ ∈ New.LocInt u :=
    New.mem_LocInt.mpr (by rw [map_inv₀, hdet, inv_one])
  have hinv_eq : (g⁻¹).val = (g.val.det)⁻¹ • g.val.adjugate := by
    have h1 : g.val * ((g.val.det)⁻¹ • g.val.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
        inv_mul_cancel₀ (fun h ↦ by simp [h] at hdet), one_smul]
    calc (g⁻¹).val = ((g⁻¹).val * g.val) * ((g.val.det)⁻¹ • g.val.adjugate) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = _ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hinv_ent : ∀ i j, (g⁻¹).val i j ∈ New.LocInt u := fun i j ↦ by
    rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]
    refine Subring.mul_mem _ hdet_inv ?_
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [New.mem_LocInt, hent]
  refine ⟨⟨Matrix.of fun i j ↦ ⟨g.val i j, New.mem_LocInt.mpr (hent i j)⟩,
      Matrix.of fun i j ↦ ⟨(g⁻¹).val i j, hinv_ent i j⟩, ?_, ?_⟩, Units.ext <| Matrix.ext fun i j ↦ rfl⟩
  · funext i j; apply Subtype.ext
    have hij := congrFun (congrFun (show g.val * (g⁻¹).val = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hij
    fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hij
  · funext i j; apply Subtype.ext
    have hij := congrFun (congrFun (show (g⁻¹).val * g.val = 1 by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hij
    fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two] using hij

/-- Elements of `GL₂(𝓞_u)` have integral entries and unit determinant. -/
theorem entries_of_mem_locMaxCompact {u : New.FinPlace F} {g : GL (Fin 2) (New.LocField u)}
    (hg : g ∈ locMaxCompact u) :
    (∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  rcases hg with ⟨M, rfl⟩
  refine ⟨fun i j ↦ New.mem_LocInt.mp (M.val i j).prop, ?_⟩
  have h1 : Valued.v (algebraMap (New.LocInt u) (New.LocField u) M.val.det) ≤ 1 :=
    New.mem_LocInt.mp M.val.det.prop
  have h2 : Valued.v (algebraMap (New.LocInt u) (New.LocField u) (M⁻¹).val.det) ≤ 1 :=
    New.mem_LocInt.mp (M⁻¹).val.det.prop
  have hmul : algebraMap (New.LocInt u) (New.LocField u) M.val.det *
      algebraMap (New.LocInt u) (New.LocField u) (M⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.det_one, map_one]
  rw [show (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) M :
      GL (Fin 2) (New.LocField u)).val.det =
      algebraMap (New.LocInt u) (New.LocField u) M.val.det by simp [Matrix.det_fin_two]]
  refine le_antisymm h1 ?_
  by_contra hlt; push Not at hlt
  exact absurd (show Valued.v (1 : New.LocField u) < 1 by
    rw [← hmul, Valuation.map_mul]; exact (mul_le_of_le_one_right' h2).trans_lt hlt) (by simp)

private lemma tame_val_det_inv_mul {u : New.FinPlace F} (a b c : GL (Fin 2) (New.LocField u))
    (hb : Valued.v b.val.det = 1) (hac : Valued.v a.val.det = Valued.v c.val.det) :
    Valued.v (a⁻¹ * (b * c)).val.det = 1 := by
  have ha_inv : (a⁻¹).val.det = (a.val.det)⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
  have hc0 : c.val.det ≠ 0 := fun h ↦ by
    have := congrArg Matrix.det (show c.val * (c⁻¹).val = 1 by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this
    exact zero_ne_one this
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, ha_inv,
    Valuation.map_mul, Valuation.map_mul, map_inv₀, hb, one_mul, hac,
    inv_mul_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr hc0)]

private lemma tame_diagGL_val {u : New.FinPlace F} (a b : (New.LocField u)ˣ) :
    (TauCeti.diagGL ![a, b]).val = !![a.val, 0; 0, b.val] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

private lemma tame_diagGL_inv_val {u : New.FinPlace F} (a b : (New.LocField u)ˣ) :
    ((TauCeti.diagGL ![a, b])⁻¹).val = !![(a⁻¹ : (New.LocField u)ˣ).val, 0; 0, (b⁻¹ : (New.LocField u)ˣ).val] := by
  rw [show (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] from by
    rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp]
  exact tame_diagGL_val a⁻¹ b⁻¹

private lemma tameUpperRep_val {u : New.FinPlace F} (x : (New.LocField u)ˣ) (b : New.ResField u) :
    (tameUpperRep x b).val = !![x.val, tameResLift u b; 0, 1] :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [tameUpperRep, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma tameUpperRep_inv_val {u : New.FinPlace F} (x : (New.LocField u)ˣ) (b : New.ResField u) :
    ((tameUpperRep x b)⁻¹).val =
      !![(x⁻¹ : (New.LocField u)ˣ).val, -(x⁻¹ : (New.LocField u)ˣ).val * tameResLift u b; 0, 1] := by
  have h : !![(x⁻¹ : (New.LocField u)ˣ).val, -(x⁻¹ : (New.LocField u)ˣ).val * tameResLift u b; 0, 1] *
      (tameUpperRep x b).val = 1 :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [tameUpperRep_val, Matrix.mul_apply, Fin.sum_univ_two]
  calc ((tameUpperRep x b)⁻¹).val
      = (!![(x⁻¹ : (New.LocField u)ˣ).val, -(x⁻¹ : (New.LocField u)ˣ).val * tameResLift u b; 0, 1] *
          (tameUpperRep x b).val) * ((tameUpperRep x b)⁻¹).val := by rw [h, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- **Spherical coset representatives for an arbitrary uniformizer `x`**: with
`g₀ = diag(ϖ_u, 1)` and `K₀ = GL₂(𝓞_u)`, every `tameSphRep x o` lies in `K₀ g₀ K₀`, every left
coset `k g₀ K₀` (`k ∈ K₀`) is some `tameSphRep x o * K₀`, and distinct `o` give distinct cosets. -/
theorem locMaxCompact_tame_coset_reps (u : New.FinPlace F) {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) :
    (∀ o : Option (New.ResField u), ∃ k₁ ∈ locMaxCompact u, ∃ k₂ ∈ locMaxCompact u,
      tameSphRep x o = k₁ * TauCeti.diagGL ![New.uniformizer u, 1] * k₂) ∧
    (∀ k ∈ locMaxCompact u, ∃ o : Option (New.ResField u),
      (tameSphRep x o)⁻¹ * (k * TauCeti.diagGL ![New.uniformizer u, 1]) ∈ locMaxCompact u) ∧
    (∀ o o' : Option (New.ResField u),
      (tameSphRep x o)⁻¹ * tameSphRep x o' ∈ locMaxCompact u → o = o') := by
  let ϖ : (New.LocField u)ˣ := New.uniformizer u
  let z : (New.LocField u)ˣ := x * ϖ⁻¹
  have hz_val : Valued.v z.val = 1 := by
    simp only [z, Units.val_mul, Units.val_inv_eq_inv_val, Valuation.map_mul, map_inv₀, hx,
      ϖ, New.v_uniformizer, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  have hxz : z * ϖ = x := by simp [z, mul_assoc]
  have hϖz : ϖ * z = x := by rw [mul_comm, hxz]
  have hx_inv : Valued.v (x⁻¹ : (New.LocField u)ˣ).val = WithZero.exp 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hx, ← WithZero.exp_neg]; rfl
  have hz_le : Valued.v z.val ≤ 1 := hz_val.le
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | b)
    · let w0 : GL (Fin 2) (New.LocField u) :=
        ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
          Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
          Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
      let k₂ : GL (Fin 2) (New.LocField u) := w0 * TauCeti.diagGL ![1, z]
      have hk₂_val : k₂.val = !![0, z.val; 1, 0] :=
        Matrix.ext fun i j ↦ by
          dsimp only [k₂]; rw [Units.val_mul, tame_diagGL_val]
          fin_cases i <;> fin_cases j <;> simp [w0, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨w0, mem_locMaxCompact_of_entries w0
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [w0])
          (by simp [w0, Matrix.det_fin_two]),
        k₂, mem_locMaxCompact_of_entries k₂
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hk₂_val, hz_le])
          (by simp [hk₂_val, Matrix.det_fin_two, hz_val]),
        Units.ext <| Matrix.ext fun i j ↦ by
          rw [tameSphRep, Option.elim_none, Units.val_mul, Units.val_mul, tame_diagGL_val,
            tame_diagGL_val, hk₂_val]
          fin_cases i <;> fin_cases j <;>
            simp [w0, Matrix.mul_apply, Fin.sum_univ_two,
              show (New.uniformizer u : New.LocField u) * (z : New.LocField u) = x.val from
                congrArg Units.val hϖz]⟩
    · let k₁ : GL (Fin 2) (New.LocField u) :=
        Matrix.GeneralLinearGroup.upperRightHom (tameResLift u b) * TauCeti.diagGL ![z, 1]
      have hk₁_val : k₁.val = !![z.val, tameResLift u b; 0, 1] :=
        Matrix.ext fun i j ↦ by
          dsimp only [k₁]; rw [Units.val_mul, tame_diagGL_val]
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨k₁, mem_locMaxCompact_of_entries k₁
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hk₁_val, hz_le, val_tameResLift_le])
          (by simp [hk₁_val, Matrix.det_fin_two, hz_val]),
        1, one_mem _,
        Units.ext <| Matrix.ext fun i j ↦ by
          rw [tameSphRep, Option.elim_some, tameUpperRep_val, Units.val_mul, Units.val_mul,
            tame_diagGL_val, hk₁_val]
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two,
              show (z : New.LocField u) * (New.uniformizer u : New.LocField u) = x.val from
                congrArg Units.val hxz]⟩
  · intro k hk
    obtain ⟨hk_ent, hk_det⟩ := entries_of_mem_locMaxCompact hk
    have hdet_prod : ∀ g : GL (Fin 2) (New.LocField u),
        Valued.v g.val.det = WithZero.exp (-1) →
        Valued.v (g⁻¹ * (k * TauCeti.diagGL ![ϖ, 1])).val.det = 1 := fun g hg ↦
      tame_val_det_inv_mul g k (TauCeti.diagGL ![ϖ, 1]) hk_det (by
        rw [hg, tame_diagGL_val, Matrix.det_fin_two]
        simp [ϖ, New.v_uniformizer])
    by_cases h11 : Valued.v (k.val 1 1) = 1
    · have hy_le : Valued.v (k.val 0 1 * (k.val 1 1)⁻¹) ≤ 1 := by
        rw [Valuation.map_mul, map_inv₀, h11, inv_one, mul_one]
        exact hk_ent 0 1
      obtain ⟨b, hb⟩ := exists_val_sub_tameResLift_lt hy_le
      have hb_le : Valued.v (k.val 0 1 * (k.val 1 1)⁻¹ - tameResLift u b) ≤ WithZero.exp (-1) :=
        tame_val_lt_one_iff.mp hb
      have hdet_rep : Valued.v (tameSphRep x (some b)).val.det = WithZero.exp (-1) := by
        rw [tameSphRep, Option.elim_some, tameUpperRep_val, Matrix.det_fin_two]
        simp [hx]
      set M := (tameSphRep x (some b))⁻¹ * (k * TauCeti.diagGL ![ϖ, 1])
      have hmat : M.val =
          !![(x⁻¹ : (New.LocField u)ˣ).val * (ϖ : New.LocField u) *
              (k.val 0 0 - tameResLift u b * k.val 1 0),
            (x⁻¹ : (New.LocField u)ˣ).val * (k.val 0 1 - tameResLift u b * k.val 1 1);
            k.val 1 0 * (ϖ : New.LocField u), k.val 1 1] :=
        Matrix.ext fun r c ↦ by
          dsimp only [M]
          rw [tameSphRep, Option.elim_some, Units.val_mul, Units.val_mul, tameUpperRep_inv_val,
            tame_diagGL_val]
          fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have h00 : Valued.v (M.val 0 0) ≤ 1 := by
        rw [show M.val 0 0 = (x⁻¹ : (New.LocField u)ˣ).val * (ϖ : New.LocField u) *
            (k.val 0 0 - tameResLift u b * k.val 1 0) by rw [hmat]; rfl]
        have hxv : Valued.v ((x⁻¹ : (New.LocField u)ˣ).val * (ϖ : New.LocField u)) = 1 := by
          rw [Valuation.map_mul, hx_inv, New.v_uniformizer, ← WithZero.exp_add, add_neg_cancel,
            WithZero.exp_zero]
        rw [Valuation.map_mul, hxv, one_mul]
        exact (Valuation.map_sub _ _ _).trans (max_le (hk_ent 0 0)
          (by rw [Valuation.map_mul]; exact mul_le_one' (val_tameResLift_le u b) (hk_ent 1 0)))
      have h01 : Valued.v (M.val 0 1) ≤ 1 := by
        rw [show M.val 0 1 = (x⁻¹ : (New.LocField u)ˣ).val *
            (k.val 0 1 - tameResLift u b * k.val 1 1) by rw [hmat]; rfl]
        have hk11_ne : k.val 1 1 ≠ 0 := fun h ↦ by simp [h] at h11
        have hcalc : (x⁻¹ : (New.LocField u)ˣ).val * (k.val 0 1 - tameResLift u b * k.val 1 1) =
            (x⁻¹ : (New.LocField u)ˣ).val * k.val 1 1 *
              (k.val 0 1 * (k.val 1 1)⁻¹ - tameResLift u b) := by
          field_simp [hk11_ne]
        rw [hcalc, Valuation.map_mul, Valuation.map_mul, hx_inv, h11, mul_one]
        exact (mul_le_mul_of_nonneg_left hb_le zero_le).trans_eq
          (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
      have h10 : Valued.v (M.val 1 0) ≤ 1 := by
        rw [show M.val 1 0 = k.val 1 0 * (ϖ : New.LocField u) by rw [hmat]; rfl,
          Valuation.map_mul, New.v_uniformizer]
        exact mul_le_one' (hk_ent 1 0) (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
      have h11' : Valued.v (M.val 1 1) ≤ 1 := by
        rw [show M.val 1 1 = k.val 1 1 by rw [hmat]; rfl]
        exact hk_ent 1 1
      refine ⟨some b, mem_locMaxCompact_of_entries M
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11')
        (hdet_prod _ hdet_rep)⟩
    · have h11_le : Valued.v (k.val 1 1) ≤ WithZero.exp (-1) :=
        tame_val_lt_one_iff.mp (lt_of_le_of_ne (hk_ent 1 1) h11)
      have hdet_rep : Valued.v (tameSphRep x none).val.det = WithZero.exp (-1) := by
        rw [tameSphRep, Option.elim_none, tame_diagGL_val, Matrix.det_fin_two]
        simp [hx]
      set M := (tameSphRep x none)⁻¹ * (k * TauCeti.diagGL ![ϖ, 1])
      have hmat : M.val =
          !![k.val 0 0 * (ϖ : New.LocField u), k.val 0 1;
            (x⁻¹ : (New.LocField u)ˣ).val * (ϖ : New.LocField u) * k.val 1 0,
            (x⁻¹ : (New.LocField u)ˣ).val * k.val 1 1] :=
        Matrix.ext fun r c ↦ by
          dsimp only [M]
          rw [tameSphRep, Option.elim_none, Units.val_mul, Units.val_mul, tame_diagGL_inv_val,
            tame_diagGL_val]
          fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          ring
      have h00 : Valued.v (M.val 0 0) ≤ 1 := by
        rw [show M.val 0 0 = k.val 0 0 * (ϖ : New.LocField u) by rw [hmat]; rfl,
          Valuation.map_mul, New.v_uniformizer]
        exact mul_le_one' (hk_ent 0 0) (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
      have h01 : Valued.v (M.val 0 1) ≤ 1 := by
        rw [show M.val 0 1 = k.val 0 1 by rw [hmat]; rfl]
        exact hk_ent 0 1
      have h10 : Valued.v (M.val 1 0) ≤ 1 := by
        rw [show M.val 1 0 = (x⁻¹ : (New.LocField u)ˣ).val * (ϖ : New.LocField u) * k.val 1 0 by
            rw [hmat]; rfl,
          Valuation.map_mul, Valuation.map_mul, hx_inv, New.v_uniformizer, ← WithZero.exp_add,
          add_neg_cancel, WithZero.exp_zero, one_mul]
        exact hk_ent 1 0
      have h11' : Valued.v (M.val 1 1) ≤ 1 := by
        rw [show M.val 1 1 = (x⁻¹ : (New.LocField u)ˣ).val * k.val 1 1 by rw [hmat]; rfl,
          Valuation.map_mul, hx_inv]
        exact (mul_le_mul_of_nonneg_left h11_le zero_le).trans_eq
          (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
      refine ⟨none, mem_locMaxCompact_of_entries M
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11')
        (hdet_prod _ hdet_rep)⟩
  · rintro (_ | b) (_ | b') hmem
    · rfl
    · have h11 := (entries_of_mem_locMaxCompact hmem).1 1 1
      have h11_eq : ((tameSphRep x none)⁻¹ * tameSphRep x (some b')).val 1 1 =
          (x⁻¹ : (New.LocField u)ˣ).val := by
        simp only [tameSphRep, Option.elim_none, Option.elim_some]
        rw [Units.val_mul, tame_diagGL_inv_val, tameUpperRep_val]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h11_eq, hx_inv] at h11
      exact absurd h11 (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    · have h00 := (entries_of_mem_locMaxCompact hmem).1 0 0
      have h00_eq : ((tameSphRep x (some b))⁻¹ * tameSphRep x none).val 0 0 =
          (x⁻¹ : (New.LocField u)ˣ).val := by
        simp only [tameSphRep, Option.elim_some, Option.elim_none]
        rw [Units.val_mul, tameUpperRep_inv_val, tame_diagGL_val]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00_eq, hx_inv] at h00
      exact absurd h00 (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
    · have h01 := (entries_of_mem_locMaxCompact hmem).1 0 1
      have h01_eq : ((tameSphRep x (some b))⁻¹ * tameSphRep x (some b')).val 0 1 =
          (x⁻¹ : (New.LocField u)ˣ).val * (tameResLift u b' - tameResLift u b) := by
        simp only [tameSphRep, Option.elim_some]
        rw [Units.val_mul, tameUpperRep_inv_val, tameUpperRep_val]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      rw [h01_eq, Valuation.map_mul, hx_inv] at h01
      have hlt : Valued.v (tameResLift u b - tameResLift u b') < 1 := by
        rw [← Valuation.map_neg, neg_sub]
        refine tame_val_lt_one_iff.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left h01 (zero_le : 0 ≤ WithZero.exp (-1 : ℤ))
        simpa [← mul_assoc, ← WithZero.exp_add] using hmul
      exact congrArg some (tameResLift_eq_of_val_sub_lt hlt)

end TameCosets

end Lib.HilbertGalois.BaseChange
