module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.Tactic.Lemma

/-!
# Cyclic `𝓞_K`-Generator of `A_K[p^n]`

Shows that the period lattice `D.L` of an ordinary CM torus `A_K` embeds `𝓞_K`-linearly onto a
nonzero ideal `I ⊆ 𝓞_K`, and uses the Dedekind approximation `p^n I + (a) = I` to construct a
cyclic `𝓞_K`-generator `g₀` of the `p^n`-torsion `A_K[p^n]` with annihilator `(p^n) ⊆ 𝓞_K`.
-/

@[expose] public section

noncomputable section

open NumberField Ideal IsDedekindDomain NNReal
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}
variable {P : OrdinaryCMParams F p r m n a u} {v : Valuation ℂ NNReal} {hv : v p < 1}
  {cl : NarrowClassGroup F}

private lemma exists_ideal_equiv_L (D : CMPolarizationData P hv cl) :
    ∃ (I : Ideal (𝓞 P.CMField)) (a : I) (e : D.L ≃+ I),
      I ≠ ⊥ ∧
      Ideal.span {(p : 𝓞 P.CMField) ^ n} * I ⊔ Ideal.span {(a : 𝓞 P.CMField)} = I ∧
      ∀ (x : 𝓞 P.CMField) (l : D.L),
        (e ⟨cmAction P hv x l.1, D.isHermitian.map_mem x l.1 l.2⟩ : 𝓞 P.CMField) =
          x * (e l : 𝓞 P.CMField) := by
  let _ : Module (𝓞 P.CMField) D.L :=
    { smul := fun x l ↦ ⟨cmAction P hv x l.1, D.isHermitian.map_mem x l.1 l.2⟩
      one_smul := fun l ↦ Subtype.ext (by change cmAction P hv 1 l.1 = l.1; simp)
      mul_smul := fun x y l ↦ Subtype.ext (by
        change cmAction P hv (x * y) l.1 = cmAction P hv x (cmAction P hv y l.1); simp)
      smul_zero := fun x ↦ Subtype.ext (map_zero _)
      smul_add := fun x l₁ l₂ ↦ Subtype.ext (map_add _ _ _)
      add_smul := fun x y l ↦ Subtype.ext (by
        change cmAction P hv (x + y) l.1 = cmAction P hv x l.1 + cmAction P hv y l.1; simp)
      zero_smul := fun l ↦ Subtype.ext (by change cmAction P hv 0 l.1 = 0; simp) }
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    have hsum := @NumberField.InfinitePlace.sum_mult_eq F _ _
    simpa [NumberField.IsTotallyReal.mult_eq] using hsum
  have hdeg : P.weilPoly.natDegree = 2 := by unfold OrdinaryCMParams.weilPoly; compute_degree!
  have hfin_K : Module.finrank ℤ (𝓞 P.CMField) = 2 * Module.finrank ℚ F := by
    rw [NumberField.RingOfIntegers.rank, ← Module.finrank_mul_finrank ℚ F P.CMField,
      (AdjoinRoot.powerBasis P.irreducible_weilPoly.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      hdeg, mul_comm]
  have hfin_L : Module.finrank ℤ D.L = 2 * Module.finrank ℚ F := by
    rw [ZLattice.rank ℝ D.L, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, hcard, mul_comm]
  have hpos_L : 0 < Module.finrank ℤ D.L := by rw [hfin_L]; exact mul_pos two_pos Module.finrank_pos
  have _ : Nontrivial D.L := Module.nontrivial_of_finrank_pos (R := ℤ) (M := D.L) hpos_L
  obtain ⟨l₀, hl₀⟩ := exists_ne (0 : D.L)
  have htors : ∀ (x : 𝓞 P.CMField) (l : D.L), x • l = 0 → x = 0 ∨ l = 0 := by
    intro x l h; by_contra! ⟨hx, hl⟩
    obtain ⟨w, hw⟩ : ∃ w, l.1 w ≠ 0 := by_contra fun h' ↦ hl (Subtype.ext (funext (by simpa using h')))
    have h0 : ordinaryCMType P hv w (x : P.CMField) * l.1 w = 0 := congrFun (congrArg Subtype.val h) w
    exact absurd ((mul_eq_zero.mp h0).resolve_right hw)
      ((map_ne_zero_iff _ (RingHom.injective _)).mpr (Subtype.coe_ne_coe.mpr hx))
  let φ : 𝓞 P.CMField →ₗ[𝓞 P.CMField] D.L :=
    { toFun := (· • l₀), map_add' := fun x y ↦ add_smul x y l₀, map_smul' := fun c x ↦ mul_smul c x l₀ }
  have φ_inj : Function.Injective φ := fun x y hxy ↦
    sub_eq_zero.mp ((htors (x - y) l₀ (by rw [sub_smul, sub_eq_zero]; exact hxy)).resolve_right hl₀)
  let φ_ℤ := φ.restrictScalars ℤ
  have h_rank_eq : Module.finrank ℤ (LinearMap.range φ_ℤ) = Module.finrank ℤ D.L := by
    rw [(LinearEquiv.ofInjective φ_ℤ φ_inj).symm.finrank_eq, hfin_K, hfin_L]
  let b := Module.Free.chooseBasis ℤ D.L
  obtain ⟨b', a, ab', hab'⟩ := Submodule.exists_smith_normal_form_of_rank_eq b h_rank_eq
  let N : ℤ := ∏ i, a i
  have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦
    Module.Basis.ne_zero ab' i (Subtype.ext (by simp [hab' i, h0]))
  have hN_mem : ∀ z : D.L, N • z ∈ LinearMap.range φ_ℤ := by
    intro z
    have hbi : ∀ i, N • b' i ∈ LinearMap.range φ_ℤ := fun i ↦ by
      have hprod : (∏ j ∈ Finset.univ.erase i, a j) * a i = N :=
        Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
      rw [← hprod, mul_smul, ← hab' i]
      exact Submodule.smul_mem _ _ (ab' i).2
    rw [← b'.sum_repr z, Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by rw [smul_comm]; exact Submodule.smul_mem _ _ (hbi i)
  have hspec : ∀ z : D.L, φ (hN_mem z).choose = N • z := fun z ↦ (hN_mem z).choose_spec
  let ψ : D.L →ₗ[𝓞 P.CMField] 𝓞 P.CMField :=
    { toFun := fun z ↦ (hN_mem z).choose
      map_add' := fun z₁ z₂ ↦ φ_inj (by rw [map_add, hspec, hspec, hspec, smul_add])
      map_smul' := fun c z ↦ φ_inj (by
        rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul c, map_smul, hspec, hspec, smul_comm]) }
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ hz ↦ by
    have h0 : N • (z₁ - z₂) = 0 := by
      rw [← hspec (z₁ - z₂)]
      change φ (ψ (z₁ - z₂)) = 0
      rw [map_sub, hz, sub_self, map_zero]
    exact sub_eq_zero.mp (Subtype.ext (by
      have h1 : (N : ℂ) • (z₁ - z₂).1 = 0 := by
        simpa [← Int.cast_smul_eq_zsmul ℂ] using congrArg Subtype.val h0
      exact (smul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hN_ne)))
  let I : Ideal (𝓞 P.CMField) := LinearMap.range ψ
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hmem : ψ l₀ ∈ (⊥ : Ideal (𝓞 P.CMField)) := by
      rw [← hbot]; exact LinearMap.mem_range.mpr ⟨l₀, rfl⟩
    exact hl₀ (hψ_inj (hmem.trans (map_zero ψ).symm))
  have hp_ne : (p : 𝓞 P.CMField) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr P.hp.ne_zero)
  have hJI_ne : Ideal.span {(p : 𝓞 P.CMField) ^ n} * I ≠ ⊥ :=
    mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp hp_ne) hI_ne
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_right hJI_ne
  have ha_mem : a ∈ I := (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans_eq ha)
  exact ⟨I, ⟨a, ha_mem⟩, (LinearEquiv.ofInjective ψ hψ_inj).toAddEquiv, hI_ne, ha,
    fun x l ↦ by change ψ (x • l) = x * ψ l; rw [map_smul, smul_eq_mul]⟩

/-- Existence of a cyclic `𝓞 K`-generator of `A_K[p^n]` with annihilator `(p^n) ⊆ 𝓞 K`. -/
lemma exists_torsion_gen (D : CMPolarizationData P hv cl) :
    ∃ g₀ : D.torsionSubgroup (p ^ n),
      (∀ x : D.torsionSubgroup (p ^ n), ∃ y : 𝓞 P.CMField, D.torusAction y g₀.1 = x.1) ∧
      (∀ y : 𝓞 P.CMField, D.torusAction y g₀.1 = 0 ↔ y ∈ Ideal.span {(p : 𝓞 P.CMField) ^ n}) := by
  obtain ⟨I, a, e, hI_ne, ha, he_act⟩ := exists_ideal_equiv_L D
  set J : Ideal (𝓞 P.CMField) := Ideal.span {(p : 𝓞 P.CMField) ^ n}
  set l₁ : D.L := e.symm a
  have hp_nz : (p ^ n : ℂ) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr P.hp.ne_zero)
  let g₀ : D.torsionSubgroup (p ^ n) :=
    ⟨(QuotientAddGroup.mk ((1 / (p ^ n : ℂ)) • (l₁ : CMVec F)) : D.Torus), by
      change (p ^ n) • (QuotientAddGroup.mk ((1 / (p ^ n : ℂ)) • (l₁ : CMVec F)) : D.Torus) = 0
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      have h1 : (p ^ n : ℕ) • ((1 / (p ^ n : ℂ)) • (l₁ : CMVec F)) = (l₁ : CMVec F) := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, mul_one_div_cancel hp_nz, one_smul]
      rw [h1]; exact l₁.2⟩
  refine ⟨g₀, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    induction t using QuotientAddGroup.induction_on with
    | H z =>
      have hzL : (p ^ n : ℕ) • z ∈ D.L := (QuotientAddGroup.eq_zero_iff _).mp ht
      let l : D.L := ⟨(p ^ n : ℕ) • z, hzL⟩
      have hl_mem : (e l : 𝓞 P.CMField) ∈ J * I ⊔ Ideal.span {(a : 𝓞 P.CMField)} := by
        rw [ha]; exact (e l).2
      obtain ⟨j, hj, k, hk, hjk⟩ := Submodule.mem_sup.mp hl_mem
      rw [Ideal.mem_span_singleton] at hk; obtain ⟨x, rfl⟩ := hk
      obtain ⟨i, hi, rfl⟩ := Ideal.mem_span_singleton_mul.mp hj
      let l' : D.L := e.symm ⟨i, hi⟩
      have hl_eq : l = (p ^ n : ℕ) • l' + ⟨cmAction P hv x l₁.1, D.isHermitian.map_mem x l₁.1 l₁.2⟩ := by
        apply e.injective
        apply Subtype.ext
        rw [map_add, map_nsmul]
        change (e l : 𝓞 P.CMField) = (p ^ n : ℕ) • (e l' : 𝓞 P.CMField) +
          (e ⟨cmAction P hv x l₁.1, D.isHermitian.map_mem x l₁.1 l₁.2⟩ : 𝓞 P.CMField)
        rw [he_act, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, nsmul_eq_mul, Nat.cast_pow]
        simpa [mul_comm (a : 𝓞 P.CMField) x] using hjk.symm
      refine ⟨x, ?_⟩
      change QuotientAddGroup.mk (cmAction P hv x ((1 / (p ^ n : ℂ)) • (l₁ : CMVec F))) =
        QuotientAddGroup.mk z
      rw [map_smul, QuotientAddGroup.eq]
      have hz_eq : z = (1 / (p ^ n : ℂ)) • (l : CMVec F) := by
        have hlz : (l : CMVec F) = (p ^ n : ℂ) • z := by
          change (p ^ n : ℕ) • z = (p ^ n : ℂ) • z
          rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
        rw [hlz, smul_smul, one_div_mul_cancel hp_nz, one_smul]
      rw [hz_eq, congrArg Subtype.val hl_eq, Submodule.coe_add, AddSubmonoidClass.coe_nsmul,
        smul_add, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, one_div_mul_cancel hp_nz,
        one_smul]
      simp [add_comm, add_assoc]
  · intro y
    have hact : D.torusAction y g₀.1 = 0 ↔
        ∃ l' : D.L, ⟨cmAction P hv y l₁.1, D.isHermitian.map_mem y l₁.1 l₁.2⟩ = (p ^ n : ℕ) • l' := by
      change QuotientAddGroup.mk (cmAction P hv y ((1 / (p ^ n : ℂ)) • (l₁ : CMVec F))) = 0 ↔ _
      rw [map_smul, QuotientAddGroup.eq_zero_iff]
      refine ⟨fun h ↦ ⟨⟨_, h⟩, Subtype.ext ?_⟩, fun ⟨l', hl'⟩ ↦ ?_⟩
      · change cmAction P hv y l₁.1 = (p ^ n : ℕ) • ((1 / (p ^ n : ℂ)) • cmAction P hv y l₁.1)
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, mul_one_div_cancel hp_nz, one_smul]
      · have h1 : (p ^ n : ℂ) • ((1 / (p ^ n : ℂ)) • cmAction P hv y l₁.1) = (p ^ n : ℂ) • l'.1 := by
          rw [smul_smul, mul_one_div_cancel hp_nz, one_smul]
          have hval : cmAction P hv y l₁.1 = (p ^ n : ℕ) • l'.1 := congrArg Subtype.val hl'
          rw [hval, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow]
        rw [smul_right_injective (CMVec F) hp_nz h1]; exact l'.2
    rw [hact]
    refine ⟨fun ⟨l', hl'⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hya : y * (a : 𝓞 P.CMField) ∈ J * I := by
        have := congrArg (fun z ↦ (e z : 𝓞 P.CMField)) hl'
        rw [he_act, AddEquiv.apply_symm_apply, map_nsmul, AddSubgroupClass.coe_nsmul] at this
        rw [this, nsmul_eq_mul, Nat.cast_pow]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (e l').2
      have hspan : I * Ideal.span {y} ≤ I * J := by
        calc I * Ideal.span {y} = (J * I ⊔ Ideal.span {(a : 𝓞 P.CMField)}) * Ideal.span {y} := by
              rw [ha]
          _ = J * (I * Ideal.span {y}) ⊔ Ideal.span {y * (a : 𝓞 P.CMField)} := by
              rw [Ideal.sup_mul, mul_assoc, mul_comm (Ideal.span {(a : 𝓞 P.CMField)}),
                Ideal.span_singleton_mul_span_singleton]
          _ ≤ J * I ⊔ J * I := sup_le_sup (mul_mono_right Ideal.mul_le_left)
              ((Ideal.span_singleton_le_iff_mem _).mpr hya)
          _ = I * J := by rw [sup_idem, mul_comm]
      exact (Ideal.span_singleton_le_iff_mem _).mp
        ((mul_le_mul_iff_of_pos_left (bot_lt_iff_ne_bot.mpr hI_ne)).mp hspan)
    · have hya : y * (a : 𝓞 P.CMField) ∈ J * I := Ideal.mul_mem_mul hy a.2
      obtain ⟨i, hi, hia⟩ := Ideal.mem_span_singleton_mul.mp hya
      refine ⟨e.symm ⟨i, hi⟩, e.injective (Subtype.ext ?_)⟩
      rw [he_act, AddEquiv.apply_symm_apply, map_nsmul, AddSubgroupClass.coe_nsmul,
        AddEquiv.apply_symm_apply, nsmul_eq_mul, Nat.cast_pow]
      exact hia.symm

end Lib.HilbertModularForms.Geometry.Igusa
