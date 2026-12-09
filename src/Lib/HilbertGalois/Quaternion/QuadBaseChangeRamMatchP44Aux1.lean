module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP39
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP41
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP42
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP43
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

abbrev twSplitW {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (μ₁ μ₂ : New.LocField w) (ε₀ ε₁ : Fin 2) : Type :=
  let L := twSplitL w hwσ μ₁ μ₂
  (locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val)) ⧸
    (locIntBallSubgroup w (ε₀.val : ℤ)).addSubgroupOf
      ((locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val)))

@[instance_reducible]
def twSplitMulAction {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (μ₁ μ₂ : New.LocField w) (ε₀ ε₁ : Fin 2) :
    MulAction (↥(twistedCentralizer w hwσ γ ⊓ New.localIntGL (Fin 2) w))
      (twSplitW w hwσ μ₁ μ₂ ε₀ ε₁) :=
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let L := twSplitL w hwσ μ₁ μ₂
  let M_γ : Subgroup (GL (Fin 2) (New.LocField w)) := twistedCentralizer w hwσ γ ⊓ New.localIntGL (Fin 2) w
  let actRatioγ (m : M_γ) : New.LocField w := m.1.1 0 0 * (m.1.1 1 1)⁻¹
  have hL_ι (s : ℤ) (c : New.LocField v) (x : New.LocField w) : L s (ι c * x) = ι c * L s x := by
    change μ₁ * New.locMap (quadExtGalAut F d).toRingHom hwσ (ι c * x) -
        (s : New.LocField w) * μ₂ * (ι c * x) =
      ι c * (μ₁ * New.locMap (quadExtGalAut F d).toRingHom hwσ x - (s : New.LocField w) * μ₂ * x)
    rw [map_mul, locMap_gal_comp_incl]; ring
  have hactRatioγ_v (m : M_γ) : Valued.v (actRatioγ m) = 1 := by
    obtain ⟨d₀, d₁, hm, hd₀, hd₁⟩ := twSplit_Mγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm m
    simp only [actRatioγ, hm, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_mul, map_inv₀, v_locMap_ram_eq_sq w hram, v_locMap_ram_eq_sq w hram, hd₀, hd₁]; simp
  have hactRatioγ_ι (m : M_γ) : ∃ u : (New.LocField v)ˣ, Valued.v u.1 = 1 ∧ actRatioγ m = ι u.1 := by
    obtain ⟨d₀, d₁, hm, hd₀, hd₁⟩ := twSplit_Mγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm m
    refine ⟨d₀ * d₁⁻¹, by rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hd₀, hd₁]; simp, ?_⟩
    have h00 : m.1.1 0 0 = ι d₀.1 := by rw [hm]; rfl
    have h11 : m.1.1 1 1 = ι d₁.1 := by rw [hm]; rfl
    dsimp only [actRatioγ]
    rw [h00, h11, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
  have hactRatioγ_one : actRatioγ 1 = 1 := by simp [actRatioγ]
  have hactRatioγ_mul (m₁ m₂ : M_γ) : actRatioγ (m₁ * m₂) = actRatioγ m₁ * actRatioγ m₂ := by
    obtain ⟨d₁₀, d₁₁, hm₁, _, _⟩ := twSplit_Mγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm m₁
    obtain ⟨d₂₀, d₂₁, hm₂, _, _⟩ := twSplit_Mγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm m₂
    have h00 : (m₁ * m₂).1.1 0 0 = m₁.1.1 0 0 * m₂.1.1 0 0 := by
      change (m₁.1.1 * m₂.1.1) 0 0 = _; rw [hm₁, hm₂]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (m₁ * m₂).1.1 1 1 = m₁.1.1 1 1 * m₂.1.1 1 1 := by
      change (m₁.1.1 * m₂.1.1) 1 1 = _; rw [hm₁, hm₂]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [actRatioγ, h00, h11, mul_inv]; ring
  { smul := fun m x ↦ QuotientAddGroup.map
      ((locIntBallSubgroup w (ε₀.val : ℤ)).addSubgroupOf
        ((locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val))))
      ((locIntBallSubgroup w (ε₀.val : ℤ)).addSubgroupOf
        ((locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val))))
      { toFun := fun c ↦ ⟨actRatioγ m * c.1, by
          obtain ⟨u, _, hu⟩ := hactRatioγ_ι m
          rw [AddSubgroup.mem_comap, mem_locIntBallSubgroup]
          change Valued.v (L ((-1 : ℤ) ^ ε₁.val) (actRatioγ m * c.1)) ≤ WithZero.exp (-(ε₀.val : ℤ))
          rw [hu, hL_ι, map_mul, ← hu, hactRatioγ_v m, one_mul]; exact c.2⟩
        map_zero' := Subtype.ext (mul_zero _)
        map_add' := fun a b ↦ Subtype.ext (mul_add _ a.1 b.1) }
      (fun c hc ↦ by
        rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
        rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at hc
        change Valued.v (actRatioγ m * c.1) ≤ WithZero.exp (-(ε₀.val : ℤ))
        rw [map_mul, hactRatioγ_v m, one_mul]; exact hc) x
    one_smul := Quotient.ind fun x ↦ congrArg QuotientAddGroup.mk (Subtype.ext (by
      change actRatioγ 1 * x.1 = x.1; rw [hactRatioγ_one, one_mul]))
    mul_smul := fun m₁ m₂ ↦ Quotient.ind fun x ↦ congrArg QuotientAddGroup.mk (Subtype.ext (by
      change actRatioγ (m₁ * m₂) * x.1 = actRatioγ m₁ * (actRatioγ m₂ * x.1)
      rw [hactRatioγ_mul, mul_assoc])) }

lemma twSplit_cover {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    {μ₁ μ₂ : New.LocField w}
    (hγ : γ.1 = Matrix.diagonal ![μ₁, μ₂])
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hμ₁_v : Valued.v μ₁ ≤ 1) (hμ₂_v : Valued.v μ₂ ≤ 1)
    (hdet_w : Valued.v (γ.det : New.LocField w) = WithZero.exp (-(k : ℤ)))
    (hZγ_eq : twistedCentralizer w hwσ γ =
      (Subgroup.centralizer {δ}).map
        (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)))
    {π : (New.LocField w)ˣ}
    (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    (q : DoubleCoset.Quotient (twistedCentralizer w hwσ γ : Set _) (New.localIntGL (Fin 2) w : Set _))
    (hq : matBallFn w k (q.out⁻¹ * γ *
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out) ≠ 0) :
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ
    let M_γ := Z_γ ⊓ K_w
    let _ (ε₀ ε₁ : Fin 2) : MulAction M_γ (twSplitW w hwσ μ₁ μ₂ ε₀ ε₁) :=
      twSplitMulAction hd hd8 hσ w hwσ hram γ δ hne hδ hnorm μ₁ μ₂ ε₀ ε₁
    let Idx := Σ p : Fin 2 × Fin 2, Quotient (MulAction.orbitRel M_γ (twSplitW w hwσ μ₁ μ₂ p.1 p.2))
    let toDCγ : Idx → DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) := fun idx ↦
      DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ idx.1.1.val) (π ^ idx.1.2.val)
        (Quotient.out (Quotient.out idx.2 : twSplitW w hwσ μ₁ μ₂ idx.1.1 idx.1.2)).1)
    q ∈ Set.range toDCγ := by
  intro K_w Z_γ M_γ _ Idx toDCγ
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let ϖ_v : (New.LocField v)ˣ := New.uniformizer v
  let L := twSplitL w hwσ μ₁ μ₂
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  have hZ_rep_same {ε₀ ε₀' ε₁ ε₁' : Fin 2}
      {x₁ : (locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val))}
      {x₂ : (locIntBallSubgroup w (ε₀'.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁'.val))} :
      DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x₁.1) =
          DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀'.val) (π ^ ε₁'.val) x₂.1) ↔
        ∃ h0 : ε₀ = ε₀', ∃ h1 : ε₁ = ε₁',
          (Quotient.mk'' (QuotientAddGroup.mk x₁ : twSplitW w hwσ μ₁ μ₂ ε₀ ε₁) :
            Quotient (MulAction.orbitRel M_γ (twSplitW w hwσ μ₁ μ₂ ε₀ ε₁))) =
          Quotient.mk'' (QuotientAddGroup.mk ⟨x₂.1, by cases h0; cases h1; exact x₂.2⟩ :
            twSplitW w hwσ μ₁ μ₂ ε₀ ε₁) := by
    rw [twSplit_Z_rep_same_raw hd hd8 hσ w hwσ hram γ δ hne hδ hnorm hπv ε₀ ε₀' ε₁ ε₁' x₁.1 x₂.1]
    constructor
    · rintro ⟨rfl, rfl, m, hm⟩
      refine ⟨rfl, rfl, (Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨m, QuotientAddGroup.eq.mpr ?_⟩)).symm⟩
      exact hm
    · rintro ⟨rfl, rfl, h⟩
      obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h.symm)
      exact ⟨rfl, rfl, m, QuotientAddGroup.eq.mp hm⟩
  obtain ⟨b, k_r, hb10, hk_r, hq_eq⟩ := exists_upperTri_mul_K w q.out
  have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  have val_even_odd (y : (New.LocField w)ˣ) :
      ∃ (m : ℤ) (ε : ℕ) (u : (New.LocField w)ˣ), (ε = 0 ∨ ε = 1) ∧
        Valued.v (u : New.LocField w) = 1 ∧
        y = Units.map ι.toMonoidHom (ϖ_v ^ m) * π ^ ε * u := by
    obtain ⟨r, hr⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr y.ne_zero)
    let neg_r : ℤ := -Multiplicative.toAdd r
    have hpar : ∃ (m : ℤ) (ε : ℕ), (ε = 0 ∨ ε = 1) ∧ 2 * m + (ε : ℤ) = neg_r := by
      have hnat : ∀ n : ℕ, ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := fun n ↦ by
        refine ⟨n / 2, ?_⟩; have := Nat.div_add_mod n 2; omega
      by_cases hn : 0 ≤ neg_r
      · obtain ⟨k, hk | hk⟩ := hnat neg_r.toNat
        · exact ⟨k, 0, Or.inl rfl, by omega⟩
        · exact ⟨k, 1, Or.inr rfl, by omega⟩
      · obtain ⟨k, hk | hk⟩ := hnat (-neg_r).toNat
        · exact ⟨-k, 0, Or.inl rfl, by omega⟩
        · exact ⟨-k - 1, 1, Or.inr rfl, by omega⟩
    obtain ⟨m, ε, hε_cases, hmε_eq⟩ := hpar
    let z_u : (New.LocField w)ˣ := Units.map ι.toMonoidHom (ϖ_v ^ m) * π ^ ε
    refine ⟨m, ε, z_u⁻¹ * y, hε_cases, ?_, by dsimp only [z_u]; group⟩
    have hz_v : Valued.v (z_u : New.LocField w) = WithZero.exp (-neg_r) := by
      dsimp only [z_u]
      rw [Units.val_mul, Units.coe_map]
      change Valued.v (ι ((ϖ_v ^ m : (New.LocField v)ˣ) : New.LocField v) *
          ((π ^ ε : (New.LocField w)ˣ) : New.LocField w)) = _
      rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, map_zpow₀,
        map_pow, v_locMap_ram_eq_sq w hram, New.v_uniformizer v, hπv, ← WithZero.exp_nsmul,
        ← WithZero.exp_zsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
      congr 1; simp only [zsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination -hmε_eq
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hz_v, ← hr, WithZero.exp,
      ← WithZero.coe_inv, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
    exact Multiplicative.toAdd.injective (by simp [neg_r])
  obtain ⟨m₀, ε₀_nat, u₀, hε₀_c, hu₀_v, hy₀_eq⟩ := val_even_odd (Units.mk0 (b.1 0 0) hb00_ne)
  obtain ⟨m₁, ε₁_nat, u₁, hε₁_c, hu₁_v, hy₁_eq⟩ := val_even_odd (Units.mk0 (b.1 1 1) hb11_ne)
  let ε₀ : Fin 2 := ⟨ε₀_nat, by rcases hε₀_c with rfl | rfl <;> decide⟩
  let ε₁ : Fin 2 := ⟨ε₁_nat, by rcases hε₁_c with rfl | rfl <;> decide⟩
  have hε₀_val : ε₀.val = ε₀_nat := rfl
  have hε₁_val : ε₁.val = ε₁_nat := rfl
  let z₀ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(ϖ_v ^ m₀ : (New.LocField v)ˣ).1,
      (ϖ_v ^ m₁ : (New.LocField v)ˣ).1]) (by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact isUnit_iff_ne_zero.mpr
        (mul_ne_zero (ϖ_v ^ m₀).ne_zero (ϖ_v ^ m₁).ne_zero))
  have hz₀_Z : z₀ ∈ Subgroup.centralizer {δ} := (mem_centralizer_diag_iff hne hδ z₀).mpr ⟨rfl, rfl⟩
  let z : GL (Fin 2) (New.LocField w) := ι_loc z₀
  have hz_Z : z ∈ Z_γ := by dsimp only [Z_γ]; rw [hZγ_eq]; exact ⟨z₀, hz₀_Z, rfl⟩
  let k_u : GL (Fin 2) (New.LocField w) := glDiagUnit w u₀ u₁
  have hk_u : k_u ∈ K_w := glDiagUnit_mem w hu₀_v hu₁_v
  let x := ι ((ϖ_v ^ (-m₀) : (New.LocField v)ˣ).1) * b.1 0 1 * u₁.1⁻¹
  have hb_decomp : b = z * glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x * k_u := by
    have h00_val : b.1 0 0 = ι ((ϖ_v ^ m₀ : (New.LocField v)ˣ).1) * (π ^ ε₀.val : (New.LocField w)ˣ).1 * u₀.1 := by
      simpa [hε₀_val, Units.coe_map] using congrArg Units.val hy₀_eq
    have h11_val : b.1 1 1 = ι ((ϖ_v ^ m₁ : (New.LocField v)ˣ).1) * (π ^ ε₁.val : (New.LocField w)ˣ).1 * u₁.1 := by
      simpa [hε₁_val, Units.coe_map] using congrArg Units.val hy₁_eq
    apply Units.ext
    rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    rw [Units.val_mul, Units.val_mul]
    refine ⟨⟨by simp [z, ι_loc, z₀, glUpperBot, k_u, glDiagUnit, Matrix.GeneralLinearGroup.map,
        Matrix.mul_apply, Fin.sum_univ_two, h00_val],
      ?_⟩,
      ⟨by simp [z, ι_loc, z₀, glUpperBot, k_u, glDiagUnit, Matrix.GeneralLinearGroup.map,
        Matrix.mul_apply, Fin.sum_univ_two, hb10],
      by simp [z, ι_loc, z₀, glUpperBot, k_u, glDiagUnit, Matrix.GeneralLinearGroup.map,
        Matrix.mul_apply, Fin.sum_univ_two, h11_val]⟩⟩
    have hz_mat : z.1 = !![ι ((ϖ_v ^ m₀ : (New.LocField v)ˣ).1), 0;
        0, ι ((ϖ_v ^ m₁ : (New.LocField v)ˣ).1)] :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z, ι_loc, z₀, Matrix.GeneralLinearGroup.map]
    have hup_mat : (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x).1 =
        !![(π ^ ε₀.val : (New.LocField w)ˣ).1, x; 0, (π ^ ε₁.val : (New.LocField w)ˣ).1] := rfl
    have hku_mat : k_u.1 = !![u₀.1, 0; 0, u₁.1] := rfl
    rw [hz_mat, hup_mat, hku_mat]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      mul_zero, zero_mul, add_zero, zero_add, x]
    have hϖ_inv : ι ((ϖ_v ^ m₀ : (New.LocField v)ˣ).1) *
        ι ((ϖ_v ^ (-m₀) : (New.LocField v)ˣ).1) = 1 := by
      rw [← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one]
    rw [← mul_assoc (ι _), ← mul_assoc (ι _), hϖ_inv, one_mul, mul_assoc (b.1 0 1),
      inv_mul_cancel₀ u₁.ne_zero, mul_one]
  have hσ_Kw (k' : GL (Fin 2) (New.LocField w)) (hk' : k' ∈ K_w) : σ_loc k' ∈ K_w := by
    change k' ∈ New.localIntGL (Fin 2) w at hk'
    rw [mem_localIntGL_iff_det w] at hk' ⊢
    refine ⟨fun i j ↦ ?_, ?_⟩
    · change Valued.v (σ (k'.1 i j)) ≤ 1; rw [hσv]; exact hk'.1 i j
    · change Valued.v (σ_loc k').1.det = 1
      have hd' : (σ_loc k').1.det = σ k'.1.det := by
        dsimp only [σ_loc, σ]
        simp [Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
      rw [hd', hσv]; exact hk'.2
  have hball_x : matBallFn w k ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * γ *
      σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)) ≠ 0 := by
    have hzt : z⁻¹ * γ * σ_loc z = γ := by
      have hcm : z * γ * (σ_loc z)⁻¹ = γ := hz_Z
      calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [hcm]
        _ = γ := by group
    let k_tot := k_u * k_r
    have hktot : k_tot ∈ K_w := K_w.mul_mem hk_u hk_r
    have hconj_eq : q.out⁻¹ * γ * σ_loc q.out =
        k_tot⁻¹ * ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * γ *
          σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)) * σ_loc k_tot := by
      have hq_rep : q.out = z * glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x * k_tot := by
        rw [hq_eq, hb_decomp]; dsimp only [k_tot]; group
      rw [hq_rep, map_mul, map_mul]
      calc (z * glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x * k_tot)⁻¹ * γ *
            (σ_loc z * σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x) * σ_loc k_tot)
          = k_tot⁻¹ * ((glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)⁻¹ * (z⁻¹ * γ * σ_loc z) *
              σ_loc (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x)) * σ_loc k_tot := by group
        _ = _ := by rw [hzt]
    rwa [hconj_eq, matBallFn_biinv w k _ _ _ (K_w.inv_mem hktot) (hσ_Kw k_tot hktot)] at hq
  have hx_mem : x ∈ (locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val)) := by
    rw [twSplit_conj_ball_iff w hwσ k γ hγ hμ₁_v hμ₂_v hdet_w hπv hπσ ε₀ ε₁ x] at hball_x
    by_contra hnot
    exact hball_x (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
  let orb : Quotient (MulAction.orbitRel M_γ (twSplitW w hwσ μ₁ μ₂ ε₀ ε₁)) :=
    Quotient.mk'' (QuotientAddGroup.mk ⟨x, hx_mem⟩ : twSplitW w hwσ μ₁ μ₂ ε₀ ε₁)
  refine ⟨⟨(ε₀, ε₁), orb⟩, ?_⟩
  have h1 : DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x) = q := by
    rw [← DoubleCoset.out_eq' q, hq_eq, hb_decomp]
    exact DoubleCoset.eq.mpr ⟨z, hz_Z, k_u * k_r, K_w.mul_mem hk_u hk_r, by rw [mul_assoc]⟩
  have h2 : toDCγ ⟨(ε₀, ε₁), orb⟩ =
      DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) x) := by
    change DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val) orb.out.out.1) =
      DoubleCoset.mk Z_γ K_w (glUpperBot w (π ^ ε₀.val) (π ^ ε₁.val)
        (⟨x, hx_mem⟩ : (locIntBallSubgroup w (ε₀.val : ℤ)).comap (L ((-1 : ℤ) ^ ε₁.val))).1)
    rw [hZ_rep_same]
    refine ⟨rfl, rfl, ?_⟩
    have hq1 : (QuotientAddGroup.mk orb.out.out : twSplitW w hwσ μ₁ μ₂ ε₀ ε₁) = orb.out :=
      Quotient.out_eq' orb.out
    rw [hq1, Quotient.out_eq' orb]
  exact h2.trans h1

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
