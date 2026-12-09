module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP19
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma mem_K_tree_iff {v₀ : New.FinPlace F} (g : GL (Fin 2) (New.LocField v₀)) :
    g ∈ K_tree v₀ ↔ ∃ (c : (New.LocField v₀)ˣ) (k : GL (Fin 2) (New.LocField v₀)),
      k ∈ New.localIntGL (Fin 2) v₀ ∧ g = Matrix.GeneralLinearGroup.scalar (Fin 2) c * k := by
  let Z := Subgroup.center (GL (Fin 2) (New.LocField v₀))
  let K_int := New.localIntGL (Fin 2) v₀
  let S_prod : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
    { carrier := {g | ∃ z ∈ Z, ∃ k ∈ K_int, g = z * k}
      one_mem' := ⟨1, Z.one_mem, 1, K_int.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro a b ⟨z₁, hz₁, k₁, hk₁, rfl⟩ ⟨z₂, hz₂, k₂, hk₂, rfl⟩
        refine ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, k₁ * k₂, K_int.mul_mem hk₁ hk₂, ?_⟩
        have hcomm : k₁ * z₂ = z₂ * k₁ := Subgroup.mem_center_iff.mp hz₂ k₁
        calc (z₁ * k₁) * (z₂ * k₂) = z₁ * (k₁ * z₂) * k₂ := by group
          _ = z₁ * (z₂ * k₁) * k₂ := by rw [hcomm]
          _ = (z₁ * z₂) * (k₁ * k₂) := by group
      inv_mem' := by
        rintro a ⟨z, hz, k, hk, rfl⟩
        refine ⟨z⁻¹, Z.inv_mem hz, k⁻¹, K_int.inv_mem hk, ?_⟩
        have hcomm : k⁻¹ * z⁻¹ = z⁻¹ * k⁻¹ := Subgroup.mem_center_iff.mp (Z.inv_mem hz) k⁻¹
        rw [_root_.mul_inv_rev, hcomm] }
  have hsup_eq : K_tree v₀ = S_prod := by
    apply le_antisymm
    · rw [K_tree, sup_le_iff]
      constructor
      · intro z hz; exact ⟨z, hz, 1, K_int.one_mem, (mul_one z).symm⟩
      · intro k hk; exact ⟨1, Z.one_mem, k, hk, (one_mul k).symm⟩
    · rintro g ⟨z, hz, k, hk, rfl⟩
      exact (K_tree v₀).mul_mem ((le_sup_left : Z ≤ K_tree v₀) hz) ((le_sup_right : K_int ≤ K_tree v₀) hk)
  rw [hsup_eq]
  change (∃ z ∈ Z, ∃ k ∈ K_int, g = z * k) ↔ _
  constructor
  · rintro ⟨z, hz, k, hk, rfl⟩
    obtain ⟨c, rfl⟩ := (mem_center_gl2_iff z).mp hz
    exact ⟨c, k, hk, rfl⟩
  · rintro ⟨c, k, hk, rfl⟩
    exact ⟨_, (mem_center_gl2_iff _).mpr ⟨c, rfl⟩, k, hk, rfl⟩

omit [NumberField.IsTotallyReal F] in
lemma localGL2Depth0TestFn_conj_K_tree (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ) {k : GL (Fin 2) (New.LocField v₀)} (hk : k ∈ K_tree v₀)
    (g : GL (Fin 2) (New.LocField v₀)) :
    localGL2Depth0TestFn v₀ K₂ θ (k⁻¹ * g * k) = localGL2Depth0TestFn v₀ K₂ θ g := by
  obtain ⟨c, k₀, hk₀, rfl⟩ := (mem_K_tree_iff k).mp hk
  have hz : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ Subgroup.center (GL (Fin 2) (New.LocField v₀)) :=
    (mem_center_gl2_iff _).mpr ⟨c, rfl⟩
  have heq : (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀)⁻¹ * g *
      (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀) = k₀⁻¹ * g * k₀ := by
    have hcomm : g * Matrix.GeneralLinearGroup.scalar (Fin 2) c =
        Matrix.GeneralLinearGroup.scalar (Fin 2) c * g :=
      Subgroup.mem_center_iff.mp hz g
    calc (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀)⁻¹ * g *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₀)
        = k₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ *
            (g * Matrix.GeneralLinearGroup.scalar (Fin 2) c)) * k₀ := by group
      _ = k₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) c)⁻¹ *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g)) * k₀ := by rw [hcomm]
      _ = k₀⁻¹ * g * k₀ := by group
  rw [heq]
  exact localGL2Depth0TestFn_conj v₀ hdeg θ k₀ hk₀ g

omit [NumberField.IsTotallyReal F] in
def upperMat (K : Type*) [Field K] (a d : Kˣ) (x : K) : GL (Fin 2) K where
  val := !![a.1, x; 0, d.1]
  inv := !![a.inv, -(a.inv * x * d.inv); 0, d.inv]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

omit [NumberField.IsTotallyReal F] in
lemma upperMat_mul {K : Type*} [Field K] (a₁ d₁ a₂ d₂ : Kˣ) (x₁ x₂ : K) :
    upperMat K a₁ d₁ x₁ * upperMat K a₂ d₂ x₂ =
      upperMat K (a₁ * a₂) (d₁ * d₂) (a₁.1 * x₂ + x₁ * d₂.1) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]

omit [NumberField.IsTotallyReal F] in
lemma upperMat_inv {K : Type*} [Field K] (a d : Kˣ) (x : K) :
    (upperMat K a d x)⁻¹ = upperMat K a⁻¹ d⁻¹ (-(a.inv * x * d.inv)) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

omit [NumberField.IsTotallyReal F] in
def upperMatRing (R : Type*) [CommRing R] (a d : Rˣ) (x : R) : GL (Fin 2) R where
  val := !![a.1, x; 0, d.1]
  inv := !![a.inv, -(a.inv * x * d.inv); 0, d.inv]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

omit [NumberField.IsTotallyReal F] in
lemma val_mul_max (a b c : WithZero (Multiplicative ℤ)) :
    max (a * b) (a * c) = a * max b c := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]

omit [NumberField.IsTotallyReal F] in
def aMat (v₀ : New.FinPlace F) (m : ℤ) (y : New.LocField v₀) : GL (Fin 2) (New.LocField v₀) :=
  let ϖ : New.LocField v₀ := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  upperMat (New.LocField v₀) (Units.mk0 (ϖ ^ m) (zpow_ne_zero m hϖ_ne)) 1 y

omit [NumberField.IsTotallyReal F] in
lemma iwasawa_decomp (v₀ : New.FinPlace F) (g : GL (Fin 2) (New.LocField v₀)) :
    ∃ (a d : (New.LocField v₀)ˣ) (x : New.LocField v₀) (k : GL (Fin 2) (New.LocField v₀)),
      k ∈ New.localIntGL (Fin 2) v₀ ∧ g = upperMat (New.LocField v₀) a d x * k := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  have hmem_int (M N : Matrix (Fin 2) (Fin 2) K) (hMN : M * N = 1) (hNM : N * M = 1)
      (hM : ∀ i j, Valued.v (M i j) ≤ 1) (hN : ∀ i j, Valued.v (N i j) ≤ 1) :
      (⟨M, N, hMN, hNM⟩ : GL (Fin 2) K) ∈ New.localIntGL (Fin 2) v₀ := by
    rw [New.mem_intGL]
    exact ⟨hM, hN⟩
  have hupper_from_zero (b : GL (Fin 2) K) (hb10 : b.1 1 0 = 0) :
      ∃ a d : Kˣ, ∃ x : K, b = upperMat K a d x := by
    have hdet : b.1 0 0 * b.1 1 1 ≠ 0 := by
      have hd : (b.det : K) = b.1 0 0 * b.1 1 1 := by
        change b.1.det = _; rw [Matrix.det_fin_two, hb10]; ring
      rw [← hd]; exact b.det.ne_zero
    refine ⟨Units.mk0 (b.1 0 0) (left_ne_zero_of_mul hdet),
      Units.mk0 (b.1 1 1) (right_ne_zero_of_mul hdet), b.1 0 1, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperMat, hb10]
  by_cases hle : Valued.v (g.1 1 0) ≤ Valued.v (g.1 1 1)
  · have hg11 : g.1 1 1 ≠ 0 := by
      intro h0
      rw [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hle
      have hdet : (g.det : K) = 0 := by
        change g.1.det = 0; rw [Matrix.det_fin_two, h0, hle]; ring
      exact g.det.ne_zero hdet
    let t : K := -(g.1 1 0) / g.1 1 1
    have ht : Valued.v t ≤ 1 := by
      rw [map_div₀, Valuation.map_neg, div_le_one₀ (Valued.v.pos_iff.mpr hg11)]
      exact hle
    let k₁ : GL (Fin 2) K :=
      ⟨!![1, 0; t, 1], !![1, 0; -t, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hk₁ : k₁ ∈ New.localIntGL (Fin 2) v₀ := by
      apply hmem_int
      · intro i j; fin_cases i <;> fin_cases j <;> simp [ht]
      · intro i j; fin_cases i <;> fin_cases j <;> simp [ht]
    have hb10 : (g * k₁).1 1 0 = 0 := by
      simp [k₁, Matrix.mul_apply, Fin.sum_univ_two, t]
      field_simp [hg11]; ring
    obtain ⟨a, d, x, hbx⟩ := hupper_from_zero (g * k₁) hb10
    refine ⟨a, d, x, k₁⁻¹, (New.localIntGL (Fin 2) v₀).inv_mem hk₁, ?_⟩
    rw [← hbx]; group
  · have hlt : Valued.v (g.1 1 1) < Valued.v (g.1 1 0) := lt_of_not_ge hle
    have hg10 : g.1 1 0 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt_of_ge zero_le)
    let t : K := -(g.1 1 1) / g.1 1 0
    have ht : Valued.v t ≤ 1 := by
      rw [map_div₀, Valuation.map_neg, div_le_one₀ (Valued.v.pos_iff.mpr hg10)]
      exact hlt.le
    let k₁ : GL (Fin 2) K :=
      ⟨!![t, 1; 1, 0], !![0, 1; 1, -t],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hk₁ : k₁ ∈ New.localIntGL (Fin 2) v₀ := by
      apply hmem_int
      · intro i j; fin_cases i <;> fin_cases j <;> simp [ht]
      · intro i j; fin_cases i <;> fin_cases j <;> simp [ht]
    have hb10 : (g * k₁).1 1 0 = 0 := by
      simp [k₁, Matrix.mul_apply, Fin.sum_univ_two, t]
      field_simp [hg10]; ring
    obtain ⟨a, d, x, hbx⟩ := hupper_from_zero (g * k₁) hb10
    refine ⟨a, d, x, k₁⁻¹, (New.localIntGL (Fin 2) v₀).inv_mem hk₁, ?_⟩
    rw [← hbx]; group

omit [NumberField.IsTotallyReal F] in
lemma finite_K_tree_inter_conj (v₀ : New.FinPlace F) (g : GL (Fin 2) (New.LocField v₀)) :
    Finite (K_tree v₀ ⧸
      (K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom).subgroupOf (K_tree v₀)) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let K_int := New.localIntGL (Fin 2) v₀
  let v_nat (x : K) : ℕ :=
    if hx : x = 0 then 0
    else Int.natAbs (Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr hx)))
  have hv_nat (x : K) : Valued.v x ≤ WithZero.exp (v_nat x : ℤ) := by
    by_cases hx : x = 0
    · simp [hx]
    · simp only [v_nat, hx, ↓reduceDIte]
      have hne : Valued.v x ≠ 0 := Valued.v.ne_zero_iff.mpr hx
      have hcoe : WithZero.exp (Multiplicative.toAdd (WithZero.unzero hne)) = Valued.v x :=
        WithZero.coe_unzero hne
      nth_rw 1 [← hcoe]
      exact WithZero.exp_le_exp.mpr (by omega)
  let M₀ : ℕ :=
    v_nat (g.1 0 0) + v_nat (g.1 0 1) + v_nat (g.1 1 0) + v_nat (g.1 1 1) +
    v_nat (g⁻¹.1 0 0) + v_nat (g⁻¹.1 0 1) + v_nat (g⁻¹.1 1 0) + v_nat (g⁻¹.1 1 1)
  have hg_bd (i j : Fin 2) : Valued.v (g.1 i j) ≤ WithZero.exp (M₀ : ℤ) := by
    refine (hv_nat _).trans (WithZero.exp_le_exp.mpr ?_)
    fin_cases i <;> fin_cases j <;> dsimp [M₀] <;> omega
  have hginv_bd (i j : Fin 2) : Valued.v (g⁻¹.1 i j) ≤ WithZero.exp (M₀ : ℤ) := by
    refine (hv_nat _).trans (WithZero.exp_le_exp.mpr ?_)
    fin_cases i <;> fin_cases j <;> dsimp [M₀] <;> omega
  let N : ℕ := 2 * M₀
  let U := New.localCongruence (Fin 2) v₀ N
  have hU_int : U ≤ K_int := fun u hu => (New.mem_localCongruence.mp hu).1
  have hU_conj : U ≤ (K_tree v₀).map (MulAut.conj g).toMonoidHom := by
    intro u hu
    rw [Subgroup.mem_map]
    refine ⟨g⁻¹ * u * g, (le_sup_right : K_int ≤ K_tree v₀) ?_, by change g * (g⁻¹ * u * g) * g⁻¹ = u; group⟩
    have hconj_sub (w : GL (Fin 2) K) (hw : w ∈ U) (i j : Fin 2) :
        Valued.v ((g⁻¹ * w * g).1 i j) ≤ 1 := by
      have hw' := (New.mem_localCongruence.mp hw).2
      have hmat : (g⁻¹ * w * g).1 = 1 + g⁻¹.1 * (w.1 - 1) * g.1 := by
        simp [mul_sub, sub_mul]
      have hentry : (g⁻¹ * w * g).1 i j = (1 : Matrix (Fin 2) (Fin 2) K) i j +
          ∑ a : Fin 2, ∑ b : Fin 2, g⁻¹.1 i a * (w.1 - 1) a b * g.1 b j := by
        rw [hmat, Matrix.add_apply]
        congr 1
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [hentry]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · fin_cases i <;> fin_cases j <;> simp
      · have hterm (a b : Fin 2) : Valued.v (g⁻¹.1 i a * (w.1 - 1) a b * g.1 b j) ≤ 1 := by
          rw [map_mul, map_mul]
          have h123 : Valued.v (g⁻¹.1 i a) * Valued.v ((w.1 - 1) a b) * Valued.v (g.1 b j) ≤
              WithZero.exp (M₀ : ℤ) * WithZero.exp (-((N + 1 : ℕ) : ℤ)) * WithZero.exp (M₀ : ℤ) :=
            mul_le_mul' (mul_le_mul' (hginv_bd i a) (hw' a b)) (hg_bd b j)
          refine h123.trans ?_
          rw [← WithZero.exp_add, ← WithZero.exp_add]
          exact WithZero.exp_le_exp.mpr (by dsimp [N]; omega)
        rw [Fin.sum_univ_two]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;>
          · rw [Fin.sum_univ_two]; exact (Valuation.map_add _ _ _).trans (max_le (hterm _ _) (hterm _ _))
    rw [New.mem_intGL]
    refine ⟨hconj_sub u hu, ?_⟩
    have hinv_eq : (g⁻¹ * u * g)⁻¹ = g⁻¹ * u⁻¹ * g := by group
    rw [hinv_eq]
    exact hconj_sub u⁻¹ (U.inv_mem hu)
  let I := locIntPowIdeal v₀ (N + 1)
  have hfin_I : Finite (R ⧸ I) := (card_fin_locInt_mod_pi_pow v₀ (N + 1)).1
  let Q_int := K_int ⧸ U.subgroupOf K_int
  let emb : Q_int → (Fin 2 → Fin 2 → R ⧸ I) := fun q =>
    Quotient.liftOn' q (fun k i j =>
      QuotientAddGroup.mk ⟨k.1.1 i j, New.mem_LocInt.mpr ((New.mem_intGL.mp k.2).1 i j)⟩)
      fun k₁ k₂ hk => by
        have hrel : k₁⁻¹ * k₂ ∈ U.subgroupOf K_int := (QuotientGroup.leftRel_apply).mp hk
        have hdiff_mem := (New.mem_localCongruence.mp hrel).2
        funext i j
        apply QuotientAddGroup.eq.mpr
        change Valued.v (-k₁.1.1 i j + k₂.1.1 i j) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ))
        have hmat : k₂.1.1 - k₁.1.1 = k₁.1.1 * ((k₁⁻¹ * k₂).1.1 - 1) := by
          simp [mul_sub]
        have hentry : -k₁.1.1 i j + k₂.1.1 i j =
            ∑ a : Fin 2, k₁.1.1 i a * ((k₁⁻¹ * k₂).1.1 - 1) a j := by
          rw [show -k₁.1.1 i j + k₂.1.1 i j = (k₂.1.1 - k₁.1.1) i j by
            rw [Matrix.sub_apply]; ring, hmat, Matrix.mul_apply]
        rw [hentry, Fin.sum_univ_two]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;>
          · rw [map_mul]
            exact (mul_le_mul' ((New.mem_intGL.mp k₁.2).1 i _) (hdiff_mem _ j)).trans_eq (one_mul _)
  have hemb_inj : Function.Injective emb := by
    intro q₁ q₂ heq
    induction q₁ using Quotient.inductionOn' with | h k₁ =>
    induction q₂ using Quotient.inductionOn' with | h k₂ =>
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, New.mem_localCongruence]
    refine ⟨(K_int.mul_mem (K_int.inv_mem k₁.2) k₂.2), fun i j => ?_⟩
    have hmat : (k₁⁻¹ * k₂).1.1 - 1 = k₁.1⁻¹.1 * (k₂.1.1 - k₁.1.1) := by
      simp [mul_sub]
    have hentry : ((k₁⁻¹ * k₂).1.1 - 1) i j =
        ∑ a : Fin 2, k₁.1⁻¹.1 i a * (k₂.1.1 a j - k₁.1.1 a j) := by
      rw [hmat, Matrix.mul_apply]; rfl
    rw [hentry, Fin.sum_univ_two]
    have hterm (a : Fin 2) : Valued.v (k₁.1⁻¹.1 i a * (k₂.1.1 a j - k₁.1.1 a j)) ≤
        WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by
      rw [map_mul]
      have hdiff_a : (-⟨k₁.1.1 a j, New.mem_LocInt.mpr ((New.mem_intGL.mp k₁.2).1 a j)⟩ +
          ⟨k₂.1.1 a j, New.mem_LocInt.mpr ((New.mem_intGL.mp k₂.2).1 a j)⟩ : R) ∈ I := by
        rw [← QuotientAddGroup.eq]
        exact congrFun (congrFun heq a) j
      have hdiff_v : Valued.v (k₂.1.1 a j - k₁.1.1 a j) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by
        change Valued.v (-(k₁.1.1 a j) + k₂.1.1 a j) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ)) at hdiff_a
        rw [show k₂.1.1 a j - k₁.1.1 a j = -(k₁.1.1 a j) + k₂.1.1 a j by ring]
        exact hdiff_a
      exact (mul_le_mul' ((New.mem_intGL.mp k₁.2).2 i a) hdiff_v).trans_eq (one_mul _)
    exact (Valuation.map_add _ _ _).trans (max_le (hterm 0) (hterm 1))
  have _ : Finite Q_int := Finite.of_injective emb hemb_inj
  let H_g := (K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom).subgroupOf (K_tree v₀)
  let surj_fn : Q_int → (K_tree v₀ ⧸ H_g) := fun q =>
    Quotient.liftOn' q (fun k => ((⟨k.1, (le_sup_right : K_int ≤ K_tree v₀) k.2⟩ : K_tree v₀) : K_tree v₀ ⧸ H_g))
      fun k₁ k₂ hk => by
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply] at hk
        have hk' : (k₁⁻¹ * k₂ : K_int).1 ∈ U := hk
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
        have hsub : ((⟨k₁.1, (le_sup_right : K_int ≤ K_tree v₀) k₁.2⟩ : K_tree v₀)⁻¹ *
            ⟨k₂.1, (le_sup_right : K_int ≤ K_tree v₀) k₂.2⟩ : K_tree v₀).1 = (k₁⁻¹ * k₂ : K_int).1 := rfl
        rw [hsub]
        exact ⟨(le_sup_right : K_int ≤ K_tree v₀) (hU_int hk'), hU_conj hk'⟩
  have hsurj : Function.Surjective surj_fn := by
    intro q
    induction q using Quotient.inductionOn' with | h x =>
    obtain ⟨c, k, hk, hxk⟩ := (mem_K_tree_iff x.1).mp x.2
    refine ⟨((⟨k, hk⟩ : K_int) : Q_int), ?_⟩
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    have hc_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈
        K_tree v₀ ⊓ (K_tree v₀).map (MulAut.conj g).toMonoidHom := by
      have hzc : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ Subgroup.center (GL (Fin 2) K) :=
        (mem_center_gl2_iff _).mpr ⟨c, rfl⟩
      refine ⟨(le_sup_left : Subgroup.center (GL (Fin 2) K) ≤ K_tree v₀) hzc, ?_⟩
      change _ ∈ (K_tree v₀).map (MulAut.conj g).toMonoidHom
      rw [Subgroup.mem_map]
      refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c,
        (le_sup_left : Subgroup.center (GL (Fin 2) K) ≤ K_tree v₀) hzc, ?_⟩
      change g * Matrix.GeneralLinearGroup.scalar (Fin 2) c * g⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) c
      rw [Subgroup.mem_center_iff.mp hzc g]
      group
    have hprod : (⟨k, hk⟩ : K_int).1⁻¹ * x.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
      have hcomm : k * Matrix.GeneralLinearGroup.scalar (Fin 2) c =
          Matrix.GeneralLinearGroup.scalar (Fin 2) c * k :=
        Subgroup.mem_center_iff.mp ((mem_center_gl2_iff _).mpr ⟨c, rfl⟩) k
      calc k⁻¹ * x.1 = k⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k) := by rw [hxk]
        _ = k⁻¹ * (k * Matrix.GeneralLinearGroup.scalar (Fin 2) c) := by rw [← hcomm]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by group
    change (⟨k, hk⟩ : K_int).1⁻¹ * x.1 ∈ _
    rw [hprod]
    exact hc_mem
  exact Finite.of_surjective surj_fn hsurj

end SplitVanish

end Lib.HilbertGalois.LCO
