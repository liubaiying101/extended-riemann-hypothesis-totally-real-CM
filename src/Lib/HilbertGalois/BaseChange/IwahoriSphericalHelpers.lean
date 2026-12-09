module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Iwahori level-lowering helpers

Two-step level lowering at `v ∣ ℓ` when `localUnitChar Q.ω v = 1`:
1. `gamma0_invariance_of_unramified_centralChar`: `K₁(v^{r_v}) → Γ₀(v^{r_v})`.
2. `level_lower_gamma0_of_heckeU`: `Γ₀(v^r) → Γ₀(v)` via `U_v f = c • f` (`c ≠ 0`).
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section BasicHelpers
variable {F : Type} [Field F] [NumberField F]

private lemma exp_neg_le_one (n : ℕ) : WithZero.exp (-(n : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
private lemma exp_neg_lt_one {n : ℕ} (hn : 1 ≤ n) : WithZero.exp (-(n : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
private lemma evalAt_singleQuatUnit_self (D : QuatAlg F) (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp) (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)
private lemma evalAt_singleQuatUnit_ne (D : QuatAlg F) {v w : New.FinPlace F} (hw : w ≠ v) (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw]) (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])
private lemma eq_of_forall_evalAt (D : QuatAlg F) {x y : D.QuatAdelic} (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext (QuaternionAlgebra.ext (by ext1 w; exact congrArg QuaternionAlgebra.re (congrArg Units.val (h w))) (by ext1 w; exact congrArg QuaternionAlgebra.imI (congrArg Units.val (h w)))
    (by ext1 w; exact congrArg QuaternionAlgebra.imJ (congrArg Units.val (h w))) (by ext1 w; exact congrArg QuaternionAlgebra.imK (congrArg Units.val (h w))))
private lemma commute_of_evalAt_eq_one (D : QuatAlg F) {v : New.FinPlace F} {k : D.QuatAdelic}
    (hk : D.evalAt v k = 1) (u : (D.atFinPlace v)ˣ) : Commute k (D.singleQuatUnit v u) :=
  eq_of_forall_evalAt D fun w ↦ by by_cases hw : w = v <;> [rw [hw]; skip] <;> simp [hk, hw, evalAt_singleQuatUnit_self, evalAt_singleQuatUnit_ne]
private lemma singleQuatUnit_scalar_eq_scalarAdelic (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (u : (New.LocField v)ˣ) :
    D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = D.scalarAdelic (New.locIdele v u) := by
  have hφ : ((Units.map φ_v.symm.toMonoidHom (Matrix.GeneralLinearGroup.scalar (Fin 2) u) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
      algebraMap (New.LocField v) (D.atFinPlace v) u.val := by
    change φ_v.symm (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) (New.LocField v)) = _
    rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) (New.LocField v)) = algebraMap _ _ u.val by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal], φ_v.symm.commutes]
  apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · ext1 w; change (1 + New.singleAdele v ((_ : D.atFinPlace v).re - 1) : New.𝔸f F) w = (New.locIdele v u : New.𝔸f F) w
    rw [hφ]; by_cases hw : w = v <;> [(subst hw; simp [New.singleAdele, New.locIdele]); simp [hw]]
  all_goals ext1 w; change (New.singleAdele v _ : New.𝔸f F) w = 0; rw [hφ]; simp [New.singleAdele]
private lemma singleQuatUnit_conj_diagAtPlace (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (M : GL (Fin 2) (New.LocField v)) :
    (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom M) * D.diagAtPlace v φ_v (New.uniformizer v) 1 =
      D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom ((TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * M *
        TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])) := by
  simp only [QuatAlg.diagAtPlace]; rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]
private lemma evalAt_conj_diagAtPlace (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (x : D.QuatAdelic) :
    Units.map φ_v.toMonoidHom (D.evalAt v ((D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x * D.diagAtPlace v φ_v (New.uniformizer v) 1)) =
      (TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * Units.map φ_v.toMonoidHom (D.evalAt v x) * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] := by
  simp only [QuatAlg.diagAtPlace, map_mul, map_inv, evalAt_singleQuatUnit_self,
    show Units.map φ_v.toMonoidHom (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])) =
      TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] from Units.ext (by simp)]
private lemma isLocalLevelAt_replaceLocalLevel (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {L₁ L₂ : Subgroup (GL (Fin 2) (New.LocField v))} (hlev : IsLocalLevelAt D K v φ_v L₁) (hL : L₁ ≤ L₂) :
    IsLocalLevelAt D (replaceLocalLevel D K v φ_v L₂) v φ_v L₂ := by
  refine ⟨fun g hg ↦ Subgroup.mem_sup_right ⟨g, hg, rfl⟩, fun k hk ↦ (sup_le (fun x hx ↦ hL (hlev.2 x hx)) ?_ :
      replaceLocalLevel D K v φ_v L₂ ≤ L₂.comap ((Units.map φ_v.toMonoidHom).comp (D.evalAt v))) hk⟩
  rintro _ ⟨g, hg, rfl⟩; change Units.map φ_v.toMonoidHom (D.evalAt v (D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom g))) ∈ L₂
  rwa [evalAt_singleQuatUnit_self, show Units.map φ_v.toMonoidHom (Units.map φ_v.symm.toMonoidHom g) = g from Units.ext (by simp)]
private lemma mem_replaceLocalLevel_decomp (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {L₁ L₂ : Subgroup (GL (Fin 2) (New.LocField v))} (hlev : IsLocalLevelAt D K v φ_v L₁) (hL : L₁ ≤ L₂) {u : D.QuatAdelic} (hu : u ∈ replaceLocalLevel D K v φ_v L₂) :
    ∃ k ∈ K, ∃ g ∈ L₂, u = k * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom g) := by
  let S : Subgroup D.QuatAdelic := L₂.map ((D.singleQuatUnit v).comp (Units.map φ_v.symm.toMonoidHom))
  have hnorm : ∀ k ∈ K, ∀ s ∈ S, k * s * k⁻¹ ∈ S := by
    rintro k hk _ ⟨g, hg, rfl⟩
    refine ⟨Units.map φ_v.toMonoidHom (D.evalAt v k) * g * (Units.map φ_v.toMonoidHom (D.evalAt v k))⁻¹,
      mul_mem (mul_mem (hL (hlev.2 k hk)) hg) (inv_mem (hL (hlev.2 k hk))), eq_of_forall_evalAt D fun w ↦ ?_⟩
    by_cases hw : w = v
    · rw [hw]; simp only [MonoidHom.comp_apply, map_mul, map_inv, evalAt_singleQuatUnit_self,
        show Units.map φ_v.symm.toMonoidHom (Units.map φ_v.toMonoidHom (D.evalAt v k)) = D.evalAt v k from Units.ext (by simp)]
    · simp [evalAt_singleQuatUnit_ne D hw]
  let P : Subgroup D.QuatAdelic :=
    { carrier := {x | ∃ k ∈ K, ∃ s ∈ S, x = k * s}, one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := fun ⟨k₁, hk₁, s₁, hs₁, h₁⟩ ⟨k₂, hk₂, s₂, hs₂, h₂⟩ ↦ ⟨k₁ * k₂, mul_mem hk₁ hk₂, (k₂⁻¹ * s₁ * k₂) * s₂, mul_mem (by simpa using hnorm k₂⁻¹ (inv_mem hk₂) s₁ hs₁) hs₂, by rw [h₁, h₂]; group⟩
      inv_mem' := fun ⟨k, hk, s, hs, h⟩ ↦ ⟨k⁻¹, inv_mem hk, k * s⁻¹ * k⁻¹, hnorm k hk s⁻¹ (inv_mem hs), by rw [h]; group⟩ }
  obtain ⟨k, hk, _, ⟨g, hg, rfl⟩, rfl⟩ := (sup_le (fun k hk ↦ ⟨k, hk, 1, one_mem _, by simp⟩) (fun s hs ↦ ⟨1, one_mem _, s, hs, by simp⟩) : replaceLocalLevel D K v φ_v L₂ ≤ P) hu
  exact ⟨k, hk, g, hg, rfl⟩
private def rightInvSubgroup {V : Type*} (D : QuatAlg F) (f : D.QuatAdelic → V) : Subgroup D.QuatAdelic where
  carrier := {u | ∀ g : D.QuatAdelic, f (g * u) = f g}; one_mem' _ := by simp
  mul_mem' ha hb g := by rw [← mul_assoc, hb, ha]
  inv_mem' ha g := by rw [← ha (g * _⁻¹), mul_assoc, inv_mul_cancel, mul_one]
private lemma decompQuotient_eq_iff {G : Type*} [Group G] {H₁ H₂ : Subgroup G} {g : G} (a b : H₁) :
    (QuotientGroup.mk a : DecompQuotient H₁ H₂ g) = QuotientGroup.mk b ↔ g⁻¹ * ((a : G)⁻¹ * b) * g ∈ H₂ := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]; rfl
private lemma locGamma0_antitone (v : New.FinPlace F) {s r : ℕ} (hsr : s ≤ r) : locGamma0 v r ≤ locGamma0 v s :=
  fun _ ⟨M, hM, hg⟩ ↦ ⟨M, hM, hg.trans (WithZero.exp_le_exp.mpr (by omega))⟩
private lemma locInt_unit_of_val_eq_one {v : New.FinPlace F} (x : New.LocInt v) (hx : Valued.v (x : New.LocField v) = 1) :
    ∃ u : (New.LocInt v)ˣ, (u : New.LocInt v) = x :=
  have hx0 : (x : New.LocField v) ≠ 0 := fun h ↦ by simp [h] at hx
  ⟨⟨x, ⟨(x : New.LocField v)⁻¹, by rw [New.mem_LocInt, map_inv₀, hx, inv_one]⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩
private lemma locInt_det_val_eq_one {v : New.FinPlace F} (M : GL (Fin 2) (New.LocInt v)) :
    Valued.v ((Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M : GL (Fin 2) (New.LocField v)).val.det) = 1 := by
  have h1 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) M.val.det) ≤ 1 := New.mem_LocInt.mp M.val.det.prop
  have h2 : Valued.v (algebraMap (New.LocInt v) (New.LocField v) (M⁻¹).val.det) ≤ 1 := New.mem_LocInt.mp (M⁻¹).val.det.prop
  have hmul : algebraMap (New.LocInt v) (New.LocField v) M.val.det * algebraMap (New.LocInt v) (New.LocField v) (M⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
  rw [show (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M : GL (Fin 2) (New.LocField v)).val.det = algebraMap (New.LocInt v) (New.LocField v) M.val.det by simp [Matrix.det_fin_two]]
  refine le_antisymm h1 ?_; by_contra hlt; push Not at hlt
  exact absurd (show Valued.v (1 : New.LocField v) < 1 by rw [← hmul, Valuation.map_mul]; exact (mul_le_of_le_one_right' h2).trans_lt hlt) (by simp)
private lemma mem_locGamma0_of_val_le_one {v : New.FinPlace F} {r : ℕ} (M : GL (Fin 2) (New.LocField v))
    (hint : ∀ i j : Fin 2, Valued.v (M.val i j) ≤ 1) (hdet : Valued.v M.val.det = 1) (h10 : Valued.v (M.val 1 0) ≤ WithZero.exp (-(r : ℤ))) : M ∈ locGamma0 v r := by
  let A : Matrix (Fin 2) (Fin 2) (New.LocInt v) := fun i j ↦ ⟨M.val i j, New.mem_LocInt.mpr (hint i j)⟩
  obtain ⟨d, hd⟩ := locInt_unit_of_val_eq_one A.det (by rw [Matrix.det_fin_two, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul]; simpa [A, Matrix.det_fin_two] using hdet)
  exact ⟨{ val := A, inv := (d⁻¹ : (New.LocInt v)ˣ).val • A.adjugate
           val_inv := by rw [Matrix.mul_smul, Matrix.mul_adjugate, ← hd, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
           inv_val := by rw [Matrix.smul_mul, Matrix.adjugate_mul, ← hd, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] }, by ext i j; rfl, h10⟩
private lemma locGamma0_diag_val_eq_one {v : New.FinPlace F} {r : ℕ} (hr : 1 ≤ r) {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ locGamma0 v r) : Valued.v (M.val 1 1) = 1 := by
  rcases hM with ⟨M₀, rfl, h10⟩; set g := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₀
  have hg : ∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1 := fun i j ↦ New.mem_LocInt.mp (M₀.val i j).prop
  have h0110 : Valued.v (g.val 0 1 * g.val 1 0) < Valued.v g.val.det := by rw [locInt_det_val_eq_one M₀, Valuation.map_mul]; exact (mul_le_of_le_one_left' (hg 0 1)).trans_lt (h10.trans_lt (exp_neg_lt_one hr))
  have hprod : Valued.v (g.val 0 0 * g.val 1 1) = 1 := by rw [show g.val 0 0 * g.val 1 1 = g.val.det + g.val 0 1 * g.val 1 0 by rw [Matrix.det_fin_two]; ring, Valuation.map_add_eq_of_lt_left Valued.v h0110, locInt_det_val_eq_one M₀]
  rw [Valuation.map_mul] at hprod; refine le_antisymm (hg 1 1) ?_; by_contra hlt11; push Not at hlt11
  have : Valued.v (g.val 0 0) * Valued.v (g.val 1 1) < 1 := (mul_le_of_le_one_left' (hg 0 0)).trans_lt hlt11; rw [hprod] at this; exact lt_irrefl 1 this
private lemma locGamma0_decomp_scalar_locK1 {v : New.FinPlace F} {r : ℕ} (hr : 1 ≤ r) {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ locGamma0 v r) :
    ∃ (u : (New.LocInt v)ˣ) (M₁ : GL (Fin 2) (New.LocField v)), M₁ ∈ locK1 v r ∧ M = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (New.LocInt v).subtype.toMonoidHom u) * M₁ := by
  have h11 := locGamma0_diag_val_eq_one hr hM; rcases hM with ⟨M₀, rfl, h10⟩; obtain ⟨u, hu⟩ := locInt_unit_of_val_eq_one (M₀.val 1 1) h11
  set zInt := Matrix.GeneralLinearGroup.scalar (Fin 2) u; set z := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (New.LocInt v).subtype.toMonoidHom u)
  have hzinv : (z⁻¹).val = Matrix.diagonal (fun _ : Fin 2 ↦ (u : New.LocField v)⁻¹) := by rw [(map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) _).symm]; ext i j; fin_cases i <;> fin_cases j <;> simp [-map_inv, Units.val_inv_eq_inv_val]
  set M₁ := z⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₀
  refine ⟨u, M₁, ⟨⟨zInt⁻¹ * M₀, by rw [map_mul, map_inv, show Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) zInt = z by ext i j; fin_cases i <;> fin_cases j <;> simp [zInt, z]], ?_⟩, ?_⟩, by dsimp only [M₁]; rw [mul_inv_cancel_left]⟩
  · change Valued.v (M₁.val 1 0) ≤ WithZero.exp (-(r : ℤ))
    rw [show M₁.val 1 0 = (u : New.LocField v)⁻¹ * (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₀).val 1 0 by simp [M₁, Units.val_mul, hzinv, Matrix.mul_apply, Fin.sum_univ_two],
      Valuation.map_mul, map_inv₀, show Valued.v (u : New.LocField v) = 1 by simpa [hu] using h11, inv_one, one_mul]; exact h10
  · change Valued.v (M₁.val 1 1 - 1) ≤ WithZero.exp (-(r : ℤ))
    rw [show M₁.val 1 1 = 1 by simp [M₁, Units.val_mul, hzinv, Matrix.mul_apply, Fin.sum_univ_two, ← hu], sub_self, map_zero]; exact zero_le
private def upperTriInt {v : New.FinPlace F} (b : New.LocInt v) : GL (Fin 2) (New.LocInt v) where
  val := !![1, b; 0, 1]; inv := !![1, -b; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private abbrev upperTri {v : New.FinPlace F} (b : New.LocInt v) : GL (Fin 2) (New.LocField v) :=
  Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) (upperTriInt b)
private lemma upperTri_mem_locK1 (v : New.FinPlace F) (r : ℕ) (b : New.LocInt v) : upperTri b ∈ locK1 v r := ⟨⟨upperTriInt b, rfl, by simp [upperTriInt]⟩, by simp [upperTriInt]⟩
private def lowerTri {v : New.FinPlace F} (y : New.LocField v) : GL (Fin 2) (New.LocField v) where
  val := !![1, 0; y, 1]; inv := !![1, 0; -y, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma diagGL_uniformizer_inv (v : New.FinPlace F) :
    (TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ = TauCeti.diagGL ![(New.uniformizer v)⁻¹, (1 : (New.LocField v)ˣ)] := by rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp
private lemma exists_upperTri_conj_mem_locGamma0 {v : New.FinPlace F} {r : ℕ} (hr : 1 ≤ r) {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ locGamma0 v r) :
    ∃ b : New.LocInt v, (TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * ((upperTri b)⁻¹ * M) * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] ∈ locGamma0 v r := by
  have h11 := locGamma0_diag_val_eq_one hr hM; rcases hM with ⟨M₀, rfl, h10⟩; obtain ⟨u, hu⟩ := locInt_unit_of_val_eq_one (M₀.val 1 1) h11
  set b : New.LocInt v := M₀.val 0 1 * (u⁻¹ : (New.LocInt v)ˣ).val; set g₀ := TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]
  set N := (upperTri b)⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₀
  have hN01 : N.val 0 1 = 0 := by
    have h_iv : ((u⁻¹ : (New.LocInt v)ˣ).val : New.LocField v) = (u : New.LocField v)⁻¹ := by
      have h := congrArg (fun x : (New.LocInt v)ˣ ↦ (x : New.LocField v)) (inv_mul_cancel u); simp only [Units.val_mul, Units.val_one, OneMemClass.coe_one] at h; exact eq_inv_of_mul_eq_one_left h
    simp [N, Units.val_mul, (map_inv (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))) (upperTriInt b)).symm,
      Matrix.mul_apply, Fin.sum_univ_two, upperTriInt, show (b : New.LocField v) = (M₀.val 0 1 : New.LocField v) * (u : New.LocField v)⁻¹ by simp [b, h_iv], ← hu]
  obtain ⟨N₀, hN₀, hN10⟩ := mul_mem (inv_mem (upperTri_mem_locK1 v r b).1) ⟨M₀, rfl, h10⟩
  have h10_varpi : Valued.v ((New.uniformizer v).val * N.val 1 0) ≤ WithZero.exp (-(r : ℤ)) := by rw [Valuation.map_mul, New.v_uniformizer]; exact (mul_le_of_le_one_left' (exp_neg_le_one 1)).trans hN10
  have hentry : ∀ i j, (g₀⁻¹ * N * g₀).val i j = if i = 0 then (if j = 0 then N.val 0 0 else 0) else (if j = 0 then (New.uniformizer v).val * N.val 1 0 else N.val 1 1) := fun i j ↦ by
    rw [diagGL_uniformizer_inv]; fin_cases i <;> fin_cases j <;> simp [g₀, Matrix.mul_apply, Fin.sum_univ_two, hN01, mul_comm]
  refine ⟨b, mem_locGamma0_of_val_le_one _ (fun i j ↦ ?_) ?_ (by rw [hentry 1 0]; exact h10_varpi)⟩
  · have hN_int : ∀ a c : Fin 2, Valued.v (N.val a c) ≤ 1 := fun a c ↦ by dsimp only [N]; rw [← hN₀]; exact New.mem_LocInt.mp (N₀.val a c).prop
    rw [hentry]; split_ifs <;> [exact hN_int 0 0; simp; exact h10_varpi.trans (exp_neg_le_one r); exact hN_int 1 1]
  · have hdet : (g₀⁻¹ * N * g₀).val.det = N.val.det := by simpa using congrArg Units.val (show (g₀⁻¹ * N * g₀).det = N.det by simp [mul_comm])
    dsimp only [N] at hdet; rw [hdet, ← hN₀]; exact locInt_det_val_eq_one N₀
private lemma conj_lowerTri_mem_locGamma0 {v : New.FinPlace F} {s : ℕ} (hs : 1 ≤ s) {y : New.LocField v} (hy : Valued.v y ≤ WithZero.exp (-(s : ℤ))) (b : New.LocInt v) :
    (upperTri b * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * lowerTri y * (upperTri b * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]) ∈ locGamma0 v (s + 1) := by
  set g₀ := TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]; set B : New.LocField v := (b : New.LocField v); set ϖ : New.LocField v := (New.uniformizer v).val
  have hB : Valued.v B ≤ 1 := New.mem_LocInt.mp b.prop; have hy1 : Valued.v y ≤ 1 := hy.trans (exp_neg_le_one s); have hϖ0 : ϖ ≠ 0 := (New.uniformizer v).ne_zero
  have hentry : ∀ i j : Fin 2, ((upperTri b * g₀)⁻¹ * lowerTri y * (upperTri b * g₀)).val i j =
      if i = 0 then (if j = 0 then 1 - B * y else -(B * B * y * ϖ⁻¹)) else (if j = 0 then ϖ * y else y * B + 1) := fun i j ↦ by
    rw [mul_inv_rev, diagGL_uniformizer_inv, (map_inv (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))) (upperTriInt b)).symm]
    fin_cases i <;> fin_cases j <;> simp only [g₀, upperTriInt, lowerTri, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply] <;>
      [ (simp [B]; field_simp [hϖ0]; ring); (simp [B, ϖ]; field_simp [hϖ0]; ring); simp [ϖ, mul_comm]; simp [B] ]
  have h10_varpi : Valued.v (ϖ * y) ≤ WithZero.exp (-((s + 1 : ℕ) : ℤ)) := by rw [Valuation.map_mul, New.v_uniformizer]; exact (mul_le_mul_of_nonneg_left hy zero_le).trans (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega))
  refine mem_locGamma0_of_val_le_one _ (fun i j ↦ ?_) ?_ (by rw [hentry 1 0]; simpa using h10_varpi)
  · rw [hentry]; split_ifs
    · exact (Valuation.map_sub _ _ _).trans (max_le (by simp) (by rw [Valuation.map_mul]; exact mul_le_one' hB hy1))
    · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_inv₀, New.v_uniformizer, mul_assoc (Valued.v B * Valued.v B),
        show (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ))⁻¹ = WithZero.exp 1 by rw [← WithZero.exp_neg]; rfl]
      exact mul_le_one' (mul_le_one' hB hB) ((mul_le_mul_of_nonneg_right hy zero_le).trans (by rw [← WithZero.exp_add]; exact (exp_neg_le_one (s - 1)).trans_eq' (by congr 2; omega)))
    · exact h10_varpi.trans (exp_neg_le_one (s + 1))
    · exact (Valuation.map_add _ _ _).trans (max_le (by rw [Valuation.map_mul]; exact mul_le_one' hy1 hB) (by simp))
  · have hdet : ((upperTri b * g₀)⁻¹ * lowerTri y * (upperTri b * g₀)).det = (lowerTri y).det := by simp only [map_mul, map_inv]; rw [mul_comm _ (lowerTri y).det, mul_assoc, inv_mul_cancel, mul_one]
    rw [show ((upperTri b * g₀)⁻¹ * lowerTri y * (upperTri b * g₀)).val.det = (lowerTri y).val.det from congrArg Units.val hdet]; simp [lowerTri]
private lemma locGamma0_mem_decomp_lowerTri {v : New.FinPlace F} {s : ℕ} (hs : 1 ≤ s) {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ locGamma0 v s) :
    ∃ (M' : GL (Fin 2) (New.LocField v)) (y : New.LocField v), M' ∈ locGamma0 v (s + 1) ∧ Valued.v y ≤ WithZero.exp (-(s : ℤ)) ∧ M = M' * lowerTri y := by
  have h11 := locGamma0_diag_val_eq_one hs hM; rcases hM with ⟨M₀, rfl, h10⟩
  set g := Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M₀; set y : New.LocField v := g.val 1 0 * (g.val 1 1)⁻¹
  have hy : Valued.v y ≤ WithZero.exp (-(s : ℤ)) := by rw [Valuation.map_mul, map_inv₀, h11, inv_one, mul_one]; exact h10
  have hM'10 : (g * (lowerTri y)⁻¹).val 1 0 = 0 := by
    simp only [Units.val_mul, show ((lowerTri y)⁻¹).val = !![1, 0; -y, 1] from rfl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_neg, y]
    rw [mul_comm (g.val 1 0), ← mul_assoc, mul_inv_cancel₀ (fun h ↦ by simp [h] at h11), one_mul, add_neg_cancel]
  refine ⟨g * (lowerTri y)⁻¹, y, mem_locGamma0_of_val_le_one (g * (lowerTri y)⁻¹) (fun i j ↦ ?_) ?_ (by simp [hM'10]), hy, by simp⟩
  · have hg : ∀ a b : Fin 2, Valued.v (g.val a b) ≤ 1 := fun a b ↦ New.mem_LocInt.mp (M₀.val a b).prop
    rw [Units.val_mul, show ((lowerTri y)⁻¹).val = !![1, 0; -y, 1] from rfl, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> first | exact hg _ _ | exact (Valuation.map_add _ _ _).trans (max_le (hg _ _) (by rw [Valuation.map_neg, Valuation.map_mul]; exact mul_le_one' (hg _ _) (hy.trans (exp_neg_le_one s))))
  · rw [Units.val_mul, Matrix.det_mul, Valuation.map_mul, locInt_det_val_eq_one M₀, one_mul]; simp [lowerTri]
private lemma localLevel_conj_mem_of_local (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {H : Subgroup D.QuatAdelic} {L : Subgroup (GL (Fin 2) (New.LocField v))} (hlev : IsLocalLevelAt D H v φ_v L) {x : D.QuatAdelic} (hx : x ∈ H)
    (hconj : (TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * Units.map φ_v.toMonoidHom (D.evalAt v x) * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] ∈ L) :
    (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x * D.diagAtPlace v φ_v (New.uniformizer v) 1 ∈ H := by
  let x_v := D.singleQuatUnit v (D.evalAt v x)
  have hx_v_eq : x_v = D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (Units.map φ_v.toMonoidHom (D.evalAt v x))) := congrArg (D.singleQuatUnit v) (Units.ext (by simp))
  have hx_v : x_v ∈ H := by rw [hx_v_eq]; exact hlev.1 _ (hlev.2 x hx)
  let x_off := x * x_v⁻¹
  have hev_off : D.evalAt v x_off = 1 := by simp [x_off, x_v, map_mul, map_inv, evalAt_singleQuatUnit_self]
  have hcomm := commute_of_evalAt_eq_one D hev_off (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]))
  have hxv_mem : (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x_v * D.diagAtPlace v φ_v (New.uniformizer v) 1 ∈ H := by rw [hx_v_eq, singleQuatUnit_conj_diagAtPlace]; exact hlev.1 _ hconj
  rw [show (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x * D.diagAtPlace v φ_v (New.uniformizer v) 1 =
      x_off * ((D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x_v * D.diagAtPlace v φ_v (New.uniformizer v) 1) by
    have hc : (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x_off = x_off * (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ := hcomm.inv_right.symm.eq
    calc _ = ((D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x_off) * x_v * D.diagAtPlace v φ_v (New.uniformizer v) 1 := by rw [show x = x_off * x_v by dsimp [x_off]; group]; group
      _ = _ := by rw [hc]; group]
  exact mul_mem (mul_mem hx (inv_mem hx_v)) hxv_mem
private lemma finite_decompQuotient_gamma0 (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (H : Subgroup D.QuatAdelic) (r : ℕ) (hr : 1 ≤ r) (hlev : IsLocalLevelAt D H v φ_v (locGamma0 v r)) :
    Finite (DecompQuotient H H (D.diagAtPlace v φ_v (New.uniformizer v) 1)) := by
  set g := D.diagAtPlace v φ_v (New.uniformizer v) 1
  let f : New.LocInt v → DecompQuotient H H g := fun b ↦ QuotientGroup.mk ⟨D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (upperTri b)), hlev.1 _ (upperTri_mem_locK1 v r b).1⟩
  have hf_desc : ∀ a b : New.LocInt v, IsLocalRing.residue (New.LocInt v) a = IsLocalRing.residue (New.LocInt v) b → f a = f b := by
    intro a b hab
    have hlt : Valued.v ((b : New.LocField v) - (a : New.LocField v)) < 1 := by rw [← Valuation.map_neg, neg_sub]; exact New.residue_eq_iff_valuation_sub_lt_one.mp hab
    have hle : Valued.v ((b : New.LocField v) - (a : New.LocField v)) ≤ WithZero.exp (-1) := by
      cases hv : Valued.v ((b : New.LocField v) - (a : New.LocField v)) using WithZero.recZeroCoe with
      | zero => exact zero_le | coe n => rw [hv, ← WithZero.exp_zero] at hlt; exact WithZero.exp_le_exp.mpr (Int.le_sub_one_of_lt (WithZero.exp_lt_exp.mp hlt))
    have hinv_int : (New.uniformizer v).val⁻¹ * ((b : New.LocField v) - (a : New.LocField v)) ∈ New.LocInt v := by
      rw [New.mem_LocInt, Valuation.map_mul, map_inv₀, New.v_uniformizer, show (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ))⁻¹ = WithZero.exp 1 by rw [← WithZero.exp_neg]; rfl]
      exact (mul_le_mul_of_nonneg_left hle zero_le).trans (by rw [← WithZero.exp_add]; simp)
    set c : New.LocInt v := ⟨(New.uniformizer v).val⁻¹ * ((b : New.LocField v) - (a : New.LocField v)), hinv_int⟩
    have hmat : (TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * ((upperTri a)⁻¹ * upperTri b) * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)] = upperTri c := by
      rw [diagGL_uniformizer_inv, (map_inv (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v))) (upperTriInt a)).symm]
      ext i j; fin_cases i <;> fin_cases j <;> (simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.map_apply, upperTriInt, c]; simp [sub_eq_add_neg])
    rw [decompQuotient_eq_iff]; change g⁻¹ * ((D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (upperTri a)))⁻¹ * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (upperTri b))) * g ∈ H
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, singleQuatUnit_conj_diagAtPlace, hmat]; exact hlev.1 _ (upperTri_mem_locK1 v r c).1
  refine Finite.of_surjective (fun x : New.ResField v ↦ f (IsLocalRing.residue_surjective x).choose) fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H u =>
  obtain ⟨b, hb⟩ := exists_upperTri_conj_mem_locGamma0 hr (hlev.2 u u.2)
  refine ⟨IsLocalRing.residue (New.LocInt v) b, (hf_desc _ b (IsLocalRing.residue_surjective _).choose_spec).trans ?_⟩
  rw [decompQuotient_eq_iff]; refine localLevel_conj_mem_of_local D v φ_v hlev (mul_mem (inv_mem (hlev.1 _ (upperTri_mem_locK1 v r b).1)) u.2) ?_
  have hev : Units.map φ_v.toMonoidHom (D.evalAt v ((D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (upperTri b)))⁻¹ * (u : D.QuatAdelic))) = (upperTri b)⁻¹ * Units.map φ_v.toMonoidHom (D.evalAt v (u : D.QuatAdelic)) := by
    rw [map_mul, map_inv, map_mul, map_inv, evalAt_singleQuatUnit_self, show Units.map φ_v.toMonoidHom (Units.map φ_v.symm.toMonoidHom (upperTri b)) = upperTri b from Units.ext (by simp)]
  rwa [hev]
private lemma quatHeckeU_eq_of_decompEquiv (D : QuatAlg F) (k : ℕ) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) {H₁ H₂ : Subgroup D.QuatAdelic} (hH : H₁ ≤ H₂)
    (hstab_inj : ∀ x ∈ H₁, (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x * D.diagAtPlace v φ_v (New.uniformizer v) 1 ∈ H₂ → (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * x * D.diagAtPlace v φ_v (New.uniformizer v) 1 ∈ H₁)
    (hstab_surj : ∀ u ∈ H₂, ∃ x ∈ H₁, (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * (x⁻¹ * u) * D.diagAtPlace v φ_v (New.uniformizer v) 1 ∈ H₂)
    (hfin₂ : Finite (DecompQuotient H₂ H₂ (D.diagAtPlace v φ_v (New.uniformizer v) 1))) (f : DefiniteQuatFn D (QuatWeight.parallel k)) (hf₂ : ∀ u ∈ H₂, ∀ z : D.QuatAdelic, f (z * u) = f z) :
    quatHeckeU D v φ_v H₂ f = quatHeckeU D v φ_v H₁ f := by
  set g := D.diagAtPlace v φ_v (New.uniformizer v) 1
  obtain ⟨e, he_mk⟩ : ∃ e : DecompQuotient H₁ H₁ g ≃ DecompQuotient H₂ H₂ g, ∀ a : H₁, e (QuotientGroup.mk a) = QuotientGroup.mk ⟨a, hH a.2⟩ := by
    let eFun : DecompQuotient H₁ H₁ g → DecompQuotient H₂ H₂ g := Quotient.lift (fun a : H₁ ↦ (QuotientGroup.mk ⟨a, hH a.2⟩ : DecompQuotient H₂ H₂ g))
      fun a b hab ↦ (decompQuotient_eq_iff _ _).mpr (hH ((decompQuotient_eq_iff a b).mp (Quotient.sound hab)))
    exact ⟨Equiv.ofBijective eFun ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using QuotientGroup.induction_on with | H a => induction q₂ using QuotientGroup.induction_on with | H b =>
      exact (decompQuotient_eq_iff a b).mpr (hstab_inj _ (mul_mem (inv_mem a.2) b.2) ((decompQuotient_eq_iff (⟨a, hH a.2⟩ : H₂) ⟨b, hH b.2⟩).mp hq)), fun q ↦ by
      induction q using QuotientGroup.induction_on with | H u => obtain ⟨x, hx₁, hx₂⟩ := hstab_surj u u.2; exact ⟨QuotientGroup.mk ⟨x, hx₁⟩, (decompQuotient_eq_iff _ _).mpr hx₂⟩⟩, fun _ ↦ rfl⟩
  let eval_f : (DefiniteQuatFn D (QuatWeight.parallel k) →ₗ[ℂ] DefiniteQuatFn D (QuatWeight.parallel k)) →ₗ[ℂ]
      DefiniteQuatFn D (QuatWeight.parallel k) := { toFun T := T f, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have h1 : quatHeckeU D v φ_v H₁ f = ∑ᶠ w : DecompQuotient H₁ H₁ g, quatRightTranslate ((w.out : D.QuatAdelic) * g) f :=
    have : Finite (DecompQuotient H₁ H₁ g) := Finite.of_equiv _ e.symm; map_finsum eval_f (Set.toFinite _)
  have h2 : quatHeckeU D v φ_v H₂ f = ∑ᶠ w : DecompQuotient H₂ H₂ g, quatRightTranslate ((w.out : D.QuatAdelic) * g) f :=
    have := hfin₂; map_finsum eval_f (Set.toFinite _)
  rw [h2, h1, ← finsum_comp_equiv e]; refine finsum_congr fun q ↦ ?_
  funext z; change f (z * ((e q).out * g)) = f (z * (q.out * g))
  have hm : g⁻¹ * ((q.out : D.QuatAdelic)⁻¹ * (e q).out) * g ∈ H₂ := (decompQuotient_eq_iff (⟨(q.out : D.QuatAdelic), hH q.out.2⟩ : H₂) (e q).out).mp (by rw [QuotientGroup.out_eq', ← he_mk q.out, QuotientGroup.out_eq'])
  rw [show ((e q).out : D.QuatAdelic) * g = ((q.out : D.QuatAdelic) * g) * (g⁻¹ * ((q.out : D.QuatAdelic)⁻¹ * (e q).out) * g) by
    simp only [mul_assoc, mul_inv_cancel_left], ← mul_assoc]; exact hf₂ _ hm (z * ((q.out : D.QuatAdelic) * g))
private lemma hstab_surj_of_gamma0 (D : QuatAlg F) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {K₁ : Subgroup D.QuatAdelic} {L₁ : Subgroup (GL (Fin 2) (New.LocField v))} (hlev₁ : IsLocalLevelAt D K₁ v φ_v L₁) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) (hL : L₁ ≤ locGamma0 v r₂)
    (h_up : ∀ b : New.LocInt v, upperTri b ∈ L₁) (u : D.QuatAdelic) (hu : u ∈ replaceLocalLevel D K₁ v φ_v (locGamma0 v r₂)) :
    ∃ x ∈ K₁, (D.diagAtPlace v φ_v (New.uniformizer v) 1)⁻¹ * (x⁻¹ * u) * D.diagAtPlace v φ_v (New.uniformizer v) 1 ∈ replaceLocalLevel D K₁ v φ_v (locGamma0 v r₂) := by
  have hlev₂ := isLocalLevelAt_replaceLocalLevel D K₁ v φ_v hlev₁ hL; obtain ⟨k, hk, M, hM, rfl⟩ := mem_replaceLocalLevel_decomp D K₁ v φ_v hlev₁ hL hu
  obtain ⟨b, hb⟩ := exists_upperTri_conj_mem_locGamma0 hr₂ hM; refine ⟨k * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (upperTri b)), mul_mem hk (hlev₁.1 _ (h_up b)), ?_⟩
  rw [show (k * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (upperTri b)))⁻¹ * (k * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom M)) =
      D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom ((upperTri b)⁻¹ * M)) by rw [mul_inv_rev, mul_assoc, ← mul_assoc k⁻¹, inv_mul_cancel, one_mul]; simp only [← map_inv, ← map_mul],
    singleQuatUnit_conj_diagAtPlace]; exact hlev₂.1 _ hb
private lemma level_lower_gamma0_step (D : QuatAlg F) (k : ℕ) (v : New.FinPlace F) (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K_next : Subgroup D.QuatAdelic) (s : ℕ) (hs : 1 ≤ s) (hlev : IsLocalLevelAt D K_next v φ_v (locGamma0 v (s + 1)))
    (f : DefiniteQuatFn D (QuatWeight.parallel k)) (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K_next) (c : ℂ) (hc : c ≠ 0) (hU : quatHeckeU D v φ_v K_next f = c • f) :
    let K_s := replaceLocalLevel D K_next v φ_v (locGamma0 v s)
    IsLocalLevelAt D K_s v φ_v (locGamma0 v s) ∧ f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K_s ∧ quatHeckeU D v φ_v K_s f = c • f := by
  intro K_s; have hL := locGamma0_antitone v (Nat.le_succ s); have hlev_s := isLocalLevelAt_replaceLocalLevel D K_next v φ_v hlev hL; set g := D.diagAtPlace v φ_v (New.uniformizer v) 1
  have hf_lower : ∀ (y : New.LocField v), Valued.v y ≤ WithZero.exp (-(s : ℤ)) → ∀ z : D.QuatAdelic, f (z * D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (lowerTri y))) = f z := by
    intro y hy z; let h := D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (lowerTri y))
    have hsum_eq : (quatHeckeU D v φ_v K_next f) (z * h) = (quatHeckeU D v φ_v K_next f) z := by
      let ev (w : D.QuatAdelic) : (DefiniteQuatFn D (QuatWeight.parallel k) →ₗ[ℂ] DefiniteQuatFn D (QuatWeight.parallel k)) →ₗ[ℂ] _ :=
        { toFun T := T f w, map_add' _ _ := rfl, map_smul' _ _ := rfl }
      have := finite_decompQuotient_gamma0 D v φ_v K_next (s + 1) (by omega) hlev
      refine (map_finsum (ev (z * h)) (Set.toFinite _)).trans ((finsum_congr fun u ↦ ?_).trans (map_finsum (ev z) (Set.toFinite _)).symm)
      change f (z * h * ((u.out : D.QuatAdelic) * g)) = f (z * ((u.out : D.QuatAdelic) * g))
      let u_v := D.singleQuatUnit v (D.evalAt v (u.out : D.QuatAdelic)); let u_off := (u.out : D.QuatAdelic) * u_v⁻¹
      have hev_off : D.evalAt v u_off = 1 := by simp [u_off, u_v, map_mul, map_inv, evalAt_singleQuatUnit_self]
      have hcomm_h := (commute_of_evalAt_eq_one D hev_off (Units.map φ_v.symm.toMonoidHom (lowerTri y))).symm
      obtain ⟨b, hb_conj⟩ := exists_upperTri_conj_mem_locGamma0 (by omega : 1 ≤ s + 1) (hlev.2 u.out u.out.2)
      let u_b := D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (upperTri b)); let m_v := u_b⁻¹ * u_v
      have hm_v_conj : g⁻¹ * m_v * g ∈ K_next := by
        have h_mv : m_v = D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom ((upperTri b)⁻¹ * Units.map φ_v.toMonoidHom (D.evalAt v (u.out : D.QuatAdelic)))) := by
          dsimp only [m_v, u_b, u_v]; rw [← map_inv (D.singleQuatUnit v), ← map_mul (D.singleQuatUnit v), map_mul (Units.map φ_v.symm.toMonoidHom), map_inv (Units.map φ_v.symm.toMonoidHom)]
          exact congrArg (D.singleQuatUnit v) (congrArg ((Units.map φ_v.symm.toMonoidHom (upperTri b)⁻¹) * ·) (Units.ext (by simp)))
        rw [h_mv, singleQuatUnit_conj_diagAtPlace]; exact hlev.1 _ hb_conj
      have hm_b : (u_b * g)⁻¹ * h * (u_b * g) ∈ K_next := by
        rw [show (u_b * g)⁻¹ * h * (u_b * g) = D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom ((upperTri b * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * lowerTri y * (upperTri b * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]))) by
          dsimp only [h, u_b, g, QuatAlg.diagAtPlace]; rw [← map_mul, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]]; exact hlev.1 _ (conj_lowerTri_mem_locGamma0 hs hy b)
      have hu_eq : (u.out : D.QuatAdelic) = u_off * (u_b * m_v) := by simp [u_off, m_v]
      rw [show z * h * ((u.out : D.QuatAdelic) * g) = (z * (u_off * (u_b * g))) * ((u_b * g)⁻¹ * h * (u_b * g)) * (g⁻¹ * m_v * g) by
          rw [hu_eq, show z * h * (u_off * (u_b * m_v) * g) = z * (h * u_off) * (u_b * m_v * g) by simp only [mul_assoc]]
          dsimp only [h]; rw [hcomm_h.eq]; simp only [mul_assoc, mul_inv_cancel_left],
        show z * ((u.out : D.QuatAdelic) * g) = (z * (u_off * (u_b * g))) * (g⁻¹ * m_v * g) by rw [hu_eq]; simp only [mul_assoc, mul_inv_cancel_left],
        hf.2.2 _ hm_v_conj, hf.2.2 _ hm_b, hf.2.2 _ hm_v_conj]
    ext i; exact mul_left_cancel₀ hc (congrArg (fun v ↦ v i) ((congrArg (fun F : DefiniteQuatFn D (QuatWeight.parallel k) ↦ F (z * h)) hU).symm.trans (hsum_eq.trans (congrArg (fun F : DefiniteQuatFn D (QuatWeight.parallel k) ↦ F z) hU))))
  have hf_inv_s : ∀ u ∈ K_s, ∀ z : D.QuatAdelic, f (z * u) = f z := fun u hu z ↦ (sup_le (fun u hu z ↦ hf.2.2 u hu z) (by
    rintro _ ⟨M, hM, rfl⟩ z; obtain ⟨M', y, hM', hy, rfl⟩ := locGamma0_mem_decomp_lowerTri hs hM
    simp only [MonoidHom.comp_apply]; rw [map_mul, map_mul, ← mul_assoc, hf_lower y hy, hf.2.2 _ (hlev.1 M' hM')]) : K_s ≤ rightInvSubgroup D f) hu z
  have hU_s : quatHeckeU D v φ_v K_s f = quatHeckeU D v φ_v K_next f := by
    refine quatHeckeU_eq_of_decompEquiv D k v φ_v le_sup_left ?_ (hstab_surj_of_gamma0 D v φ_v hlev hs hL (fun b ↦ (upperTri_mem_locK1 v (s + 1) b).1)) (finite_decompQuotient_gamma0 D v φ_v K_s s hs hlev_s) f hf_inv_s
    intro x hx_next hx_conj; refine localLevel_conj_mem_of_local D v φ_v hlev hx_next ?_
    have hloc_s := hlev_s.2 _ hx_conj; rw [evalAt_conj_diagAtPlace] at hloc_s; refine ⟨hloc_s.choose, hloc_s.choose_spec.1, ?_⟩
    rw [show ((TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * Units.map φ_v.toMonoidHom (D.evalAt v x) * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]).val 1 0 =
        (New.uniformizer v).val * (Units.map φ_v.toMonoidHom (D.evalAt v x)).val 1 0 by rw [diagGL_uniformizer_inv]; simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm], Valuation.map_mul, New.v_uniformizer]
    exact (mul_le_of_le_one_left' (exp_neg_le_one 1)).trans (hlev.2 x hx_next).choose_spec.2
  exact ⟨hlev_s, ⟨hf.1, hf.2.1, hf_inv_s⟩, hU_s.trans hU⟩
end BasicHelpers
section IwahoriHelpers
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- If `ω_v|_{𝓞_vˣ} = 1`, then `Q.f_D` is invariant under `Γ₀(v^{r_v})` at `v` (since
`Γ₀(v^r) = Z(𝓞_v) · K₁(v^r)`), preserving `U_v`-eigenvalue `ι Q.α_v`. -/
theorem gamma0_invariance_of_unramified_centralChar {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    (hω_unram : localUnitChar Q.ω v = 1) :
    let K₀ := replaceLocalLevel Q.D Q.K v (Q.φ v) (locGamma0 v Q.r_v)
    IsLocalLevelAt Q.D K₀ v (Q.φ v) (locGamma0 v Q.r_v) ∧
    Q.f_D ∈ DefiniteQuatFormsChar Q.D k K₀ Q.ω ∧
    quatHeckeU Q.D v (Q.φ v) K₀ Q.f_D = ι Q.α_v • Q.f_D := by
  intro K₀; have hlev₀ := isLocalLevelAt_replaceLocalLevel Q.D Q.K v (Q.φ v) Q.level_at_v (fun _ h ↦ h.1)
  have hf_inv₀ : ∀ u ∈ K₀, ∀ g : Q.D.QuatAdelic, Q.f_D (g * u) = Q.f_D g := fun u hu g ↦ (sup_le (fun u hu g ↦ Q.f_D_mem.1.2.2 u hu g) (by
    rintro _ ⟨M, hM, rfl⟩ g; obtain ⟨u, M₁, hM₁, rfl⟩ := locGamma0_decomp_scalar_locK1 Q.r_v_pos hM; simp only [MonoidHom.comp_apply]
    rw [map_mul, map_mul, singleQuatUnit_scalar_eq_scalarAdelic, ← mul_assoc, Q.f_D_mem.1.2.2 _ (Q.level_at_v.1 M₁ hM₁), Q.f_D_mem.2,
      show (Q.ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u)) : ℂ) = 1 by simpa [localUnitChar] using congrArg (fun χ : (New.LocInt v)ˣ →* ℂˣ ↦ (χ u : ℂ)) hω_unram, one_smul]) : K₀ ≤ rightInvSubgroup Q.D Q.f_D) hu g
  have hU₀ : quatHeckeU Q.D v (Q.φ v) K₀ Q.f_D = quatHeckeU Q.D v (Q.φ v) Q.K Q.f_D := by
    refine quatHeckeU_eq_of_decompEquiv Q.D k v (Q.φ v) le_sup_left ?_ (hstab_surj_of_gamma0 Q.D v (Q.φ v) Q.level_at_v Q.r_v_pos (fun _ h ↦ h.1) (upperTri_mem_locK1 v Q.r_v))
      (finite_decompQuotient_gamma0 Q.D v (Q.φ v) K₀ Q.r_v Q.r_v_pos hlev₀) Q.f_D hf_inv₀
    intro x hxK hx_conj; refine localLevel_conj_mem_of_local Q.D v (Q.φ v) Q.level_at_v hxK ⟨?_, ?_⟩
    · have hloc₀ := hlev₀.2 _ hx_conj; rwa [evalAt_conj_diagAtPlace] at hloc₀
    · rw [show ((TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)])⁻¹ * Units.map (Q.φ v).toMonoidHom (Q.D.evalAt v x) * TauCeti.diagGL ![New.uniformizer v, (1 : (New.LocField v)ˣ)]).val 1 1 =
        (Units.map (Q.φ v).toMonoidHom (Q.D.evalAt v x)).val 1 1 by rw [diagGL_uniformizer_inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]]; exact (Q.level_at_v.2 x hxK).2
  exact ⟨hlev₀, ⟨⟨Q.f_D_mem.1.1, Q.f_D_mem.1.2.1, hf_inv₀⟩, Q.f_D_mem.2⟩, hU₀.trans Q.heckeU_v⟩

/-- Pure 2×2 matrix level lowering: if `f` is `Γ₀(v^r)`-invariant (`r ≥ 1`) and satisfies
`U_v f = c • f` with `c ≠ 0`, then `f` is already `Γ₀(v)`-invariant with the same `U_v`-eigenvalue
(by induction `r → r - 1` using `[[1, 0], [ϖ^{r-1} x, 1]] * [[ϖ, b], [0, 1]] ∈ [[ϖ, b], [0, 1]] Γ₀(v^r)`). -/
theorem level_lower_gamma0_of_heckeU (D : QuatAlg F) (k : ℕ) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K_r : Subgroup D.QuatAdelic) (r : ℕ) (hr : 1 ≤ r)
    (hlev : IsLocalLevelAt D K_r v φ_v (locGamma0 v r))
    (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hf : f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K_r)
    (c : ℂ) (hc : c ≠ 0) (hU : quatHeckeU D v φ_v K_r f = c • f) :
    let K₁ := replaceLocalLevel D K_r v φ_v (locGamma0 v 1)
    IsLocalLevelAt D K₁ v φ_v (locGamma0 v 1) ∧
    f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₁ ∧
    quatHeckeU D v φ_v K₁ f = c • f := by
  have _ := ‹NumberField.IsTotallyReal F›
  have h_ind : ∀ n : ℕ, ∀ K : Subgroup D.QuatAdelic, IsLocalLevelAt D K v φ_v (locGamma0 v (n + 1)) → f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K → quatHeckeU D v φ_v K f = c • f →
      let K₁ := replaceLocalLevel D K v φ_v (locGamma0 v 1)
      IsLocalLevelAt D K₁ v φ_v (locGamma0 v 1) ∧ f ∈ DefiniteQuatForms D (QuatWeight.parallel k) K₁ ∧ quatHeckeU D v φ_v K₁ f = c • f := by
    intro n; induction n with
    | zero => intro K hlevK hfK hUK; have hK₁ : replaceLocalLevel D K v φ_v (locGamma0 v 1) = K := sup_eq_left.mpr (by rintro _ ⟨M, hM, rfl⟩; exact hlevK.1 M (by simpa using hM)); simpa [hK₁] using ⟨hlevK, hfK, hUK⟩
    | succ m ih =>
      intro K hlevK hfK hUK; obtain ⟨hlev_m, hf_m, hU_m⟩ := level_lower_gamma0_step D k v φ_v K (m + 1) (by omega) hlevK f hfK c hc hUK
      have hK₁_eq : replaceLocalLevel D (replaceLocalLevel D K v φ_v (locGamma0 v (m + 1))) v φ_v (locGamma0 v 1) = replaceLocalLevel D K v φ_v (locGamma0 v 1) := by
        dsimp only [replaceLocalLevel]; rw [sup_assoc]; congr 1; exact sup_eq_right.mpr (Subgroup.map_mono (locGamma0_antitone v (by omega)))
      simpa [hK₁_eq] using ih (replaceLocalLevel D K v φ_v (locGamma0 v (m + 1))) hlev_m hf_m hU_m
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hr; exact h_ind n K_r (hn ▸ hlev) hf hU
end IwahoriHelpers
end Lib.HilbertGalois.BaseChange
