module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

lemma carayol_finrank_tensor_complex_eq_card {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀]
    [Module.Finite ℂ R₀]
    (h_tan : ∀ ψ : R₀ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ, ∀ x : R₀, (ψ x).snd = 0) :
    Module.finrank ℂ R₀ = Nat.card (R₀ →ₐ[ℂ] ℂ) := by
  have _ : IsArtinianRing R₀ := isArtinian_of_tower ℂ inferInstance
  have h_red : IsReduced R₀ := by
    rw [← nilradical_eq_bot_iff]
    by_contra hne
    obtain ⟨n, hn_pos, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧ nilradical R₀ ^ n = ⊥ := by
      obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical R₀
      rw [Ideal.zero_eq_bot] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨1, le_rfl, by rw [pow_zero, Ideal.one_eq_top] at hn; rw [pow_one, eq_bot_iff, ← hn]; exact le_top⟩
      · exact ⟨n, hpos, hn⟩
    have h_ex : ∃ I : MaximalSpectrum R₀, I.asIdeal ≠ I.asIdeal ^ 2 := by
      by_contra h_all
      push Not at h_all
      have h_pow (I : MaximalSpectrum R₀) : ∀ k ≥ 1, I.asIdeal ^ k = I.asIdeal := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m _ ih => rw [pow_succ, ih, ← pow_two, ← h_all I]
      have h_eq : nilradical R₀ = ⊥ := by
        rw [IsArtinianRing.nilradical_eq_iInf]
        have h2 := IsArtinianRing.nilradical_pow_eq_iInf R₀ n
        rw [hn] at h2
        rw [iInf_congr fun I ↦ (h_pow I n hn_pos).symm]
        exact h2.symm
      exact hne h_eq
    obtain ⟨I, hI_ne⟩ := h_ex
    let L := R₀ ⧸ I.asIdeal ^ 2
    let π_q : R₀ →ₐ[ℂ] L := Ideal.Quotient.mkₐ ℂ (I.asIdeal ^ 2)
    let m : Ideal L := Ideal.map π_q.toRingHom I.asIdeal
    have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      apply hI_ne
      apply le_antisymm _ (Ideal.pow_le_self (by norm_num))
      intro x hx
      have h0 : π_q x ∈ (⊥ : Ideal L) := hbot ▸ Ideal.mem_map_of_mem _ hx
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hm_sq : m ^ 2 = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      have h_map : m ^ 2 = Ideal.map π_q.toRingHom (I.asIdeal ^ 2) := (Ideal.map_pow _ _ _).symm
      rw [h_map] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      | zero => rfl
      | add y₁ y₂ _ _ h₁ h₂ => exact Submodule.add_mem ⊥ h₁ h₂
      | smul r y _ hy => exact Submodule.smul_mem ⊥ r hy
    let π_L0 : L →ₐ[ℂ] R₀ ⧸ I.asIdeal :=
      Ideal.Quotient.liftₐ (I.asIdeal ^ 2) (Ideal.Quotient.mkₐ ℂ I.asIdeal)
        (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by norm_num) ha))
    have _ : I.asIdeal.IsMaximal := I.isMaximal
    let _ : Field (R₀ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have _ : Module.Finite ℂ (R₀ ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    let eI_L : (R₀ ⧸ I.asIdeal) ≃ₐ[ℂ] ℂ :=
      AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId ℂ (R₀ ⧸ I.asIdeal))
        IsAlgClosed.algebraMap_bijective_of_isIntegral
    let π_L : L →ₐ[ℂ] ℂ := eI_L.toAlgHom.comp π_L0
    have hm_eq_ker : m = RingHom.ker π_L.toRingHom := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        change eI_L (Ideal.Quotient.mk I.asIdeal x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      · intro z hz
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change eI_L (Ideal.Quotient.mk I.asIdeal x) = 0 at hz
        rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at hz
        exact Ideal.mem_map_of_mem _ hz
    have hm_max : m.IsMaximal := by
      rw [hm_eq_ker]
      exact RingHom.ker_isMaximal_of_surjective π_L.toRingHom
        fun c ↦ ⟨algebraMap ℂ L c, AlgHom.commutes π_L c⟩
    have h_ker_πL : ∀ x : L, π_L x = 0 ↔ x ∈ m := fun x ↦ by
      rw [hm_eq_ker]; rfl
    have h_sub_mem : ∀ x : L, x - π_L x • 1 ∈ m := fun x ↦ (h_ker_πL _).mp (by
      rw [map_sub, AlgHom.map_smul_of_tower, map_one, smul_eq_mul, mul_one, sub_self])
    let mSub : Submodule ℂ L := m.restrictScalars ℂ
    have hmSub_ne_bot : mSub ≠ ⊥ := fun h ↦ hm_ne_bot (Ideal.ext fun x ↦ (congrArg (x ∈ ·) h).to_iff)
    obtain ⟨⟨x₀, hx₀⟩, hx₀_ne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hmSub_ne_bot)
    let _ : Module.Finite ℂ L :=
      Module.Finite.of_surjective π_q.toLinearMap Ideal.Quotient.mk_surjective
    let b_m := Module.finBasis ℂ mSub
    have hb_pos : 0 < Module.finrank ℂ mSub :=
      Module.finrank_pos_iff.mpr ⟨⟨⟨x₀, hx₀⟩, 0, hx₀_ne⟩⟩
    let i₀ : Fin (Module.finrank ℂ mSub) := ⟨0, hb_pos⟩
    let f : mSub →ₗ[ℂ] ℂ := b_m.coord i₀
    let δ : L →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ f ⟨x - π_L x • 1, h_sub_mem x⟩
        map_add' := fun x y ↦ by
          have : (⟨x + y - π_L (x + y) • 1, h_sub_mem _⟩ : mSub) =
              ⟨x - π_L x • 1, h_sub_mem x⟩ + ⟨y - π_L y • 1, h_sub_mem y⟩ := Subtype.ext <| by
            simp only [map_add, add_smul, Submodule.coe_add]; abel
          rw [this, map_add]
        map_smul' := fun c x ↦ by
          have : (⟨c • x - π_L (c • x) • 1, h_sub_mem _⟩ : mSub) =
              c • ⟨x - π_L x • 1, h_sub_mem x⟩ := Subtype.ext <| by
            simp only [AlgHom.map_smul_of_tower, Submodule.coe_smul, smul_sub, smul_smul, smul_eq_mul]
          rw [this, map_smul]; rfl }
    let ψ_L : L →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
      { toFun := fun x ↦ TrivSqZeroExt.inl (π_L x) + TrivSqZeroExt.inr (δ x)
        map_one' := by
          apply TrivSqZeroExt.ext (by simp)
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_one]
          change f ⟨1 - π_L 1 • 1, h_sub_mem 1⟩ = 0
          have h0 : (⟨1 - π_L 1 • 1, h_sub_mem 1⟩ : mSub) = 0 := Subtype.ext (by simp)
          rw [h0, map_zero]
        map_mul' := fun x y ↦ by
          apply TrivSqZeroExt.ext (by simp)
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul]
          have hx_m : x - π_L x • 1 ∈ m := h_sub_mem x
          have hy_m : y - π_L y • 1 ∈ m := h_sub_mem y
          have hmul0 : (x - π_L x • 1) * (y - π_L y • 1) = 0 := by
            have hmem : (x - π_L x • 1) * (y - π_L y • 1) ∈ m * m := Ideal.mul_mem_mul hx_m hy_m
            rw [← pow_two m, hm_sq] at hmem
            exact hmem
          have hid : x * y - π_L (x * y) • 1 =
              π_L x • (y - π_L y • 1) + π_L y • (x - π_L x • 1) := by
            simp only [Algebra.smul_def, mul_one] at hmul0
            simp only [map_mul, Algebra.smul_def, mul_one]
            linear_combination hmul0
          have hsub : (⟨x * y - π_L (x * y) • 1, h_sub_mem _⟩ : mSub) =
              π_L x • ⟨y - π_L y • 1, hy_m⟩ + π_L y • ⟨x - π_L x • 1, hx_m⟩ :=
            Subtype.ext hid
          change f ⟨x * y - π_L (x * y) • 1, h_sub_mem _⟩ = _
          rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, op_smul_eq_smul, smul_eq_mul]
          have hx_d : f ⟨x - π_L x • 1, hx_m⟩ = δ x := rfl
          have hy_d : f ⟨y - π_L y • 1, hy_m⟩ = δ y := rfl
          rw [hx_d, hy_d]
        map_zero' := by
          apply TrivSqZeroExt.ext (by simp)
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.snd_zero]
          change f ⟨0 - π_L 0 • 1, h_sub_mem 0⟩ = 0
          have h0 : (⟨0 - π_L 0 • 1, h_sub_mem 0⟩ : mSub) = 0 := Subtype.ext (by simp)
          rw [h0, map_zero]
        map_add' := fun x y ↦ by
          apply TrivSqZeroExt.ext (by simp)
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr]
          exact δ.map_add x y
        commutes' := fun c ↦ by
          apply TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl])
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.algebraMap_eq_inl]
          change f ⟨algebraMap ℂ L c - π_L (algebraMap ℂ L c) • 1, h_sub_mem _⟩ = 0
          have h0 : (⟨algebraMap ℂ L c - π_L (algebraMap ℂ L c) • 1, h_sub_mem _⟩ : mSub) = 0 :=
            Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
          rw [h0, map_zero] }
    have h_nz : (ψ_L (b_m i₀).1).snd ≠ 0 := by
      have hb_m : (b_m i₀).1 ∈ m := (b_m i₀).2
      have hπ0 : π_L (b_m i₀).1 = 0 := (h_ker_πL _).mpr hb_m
      change (TrivSqZeroExt.inl (π_L (b_m i₀).1) + TrivSqZeroExt.inr (δ (b_m i₀).1)).snd ≠ 0
      rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr]
      change f ⟨(b_m i₀).1 - π_L (b_m i₀).1 • 1, h_sub_mem _⟩ ≠ 0
      have h_eq : (⟨(b_m i₀).1 - π_L (b_m i₀).1 • 1, h_sub_mem _⟩ : mSub) = b_m i₀ :=
        Subtype.ext (by simp [hπ0])
      rw [h_eq, b_m.coord_apply, b_m.repr_self, Finsupp.single_eq_same]
      exact one_ne_zero
    obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (b_m i₀).1
    change (ψ_L (b_m i₀).1).snd ≠ 0 at h_nz
    rw [← hr₀] at h_nz
    exact h_nz (h_tan (ψ_L.comp π_q) r₀)
  let _ : IsArtinianRing R₀ := isArtinian_of_tower ℂ inferInstance
  let e_pi := IsArtinianRing.equivPi R₀
  let e_pts : (R₀ →ₐ[ℂ] ℂ) ≃ MaximalSpectrum R₀ :=
    { toFun := fun φ ↦ ⟨RingHom.ker φ.toRingHom, RingHom.ker_isMaximal_of_surjective φ.toRingHom
        fun c ↦ ⟨algebraMap ℂ R₀ c, AlgHom.commutes φ c⟩⟩
      invFun := fun I ↦ by
        have _ : I.asIdeal.IsMaximal := I.isMaximal
        let _ : Field (R₀ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
        have _ : Module.Finite ℂ (R₀ ⧸ I.asIdeal) :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ I.asIdeal).toLinearMap
            Ideal.Quotient.mk_surjective
        let eI : (R₀ ⧸ I.asIdeal) ≃ₐ[ℂ] ℂ :=
          AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId ℂ (R₀ ⧸ I.asIdeal))
            IsAlgClosed.algebraMap_bijective_of_isIntegral
        exact eI.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I.asIdeal)
      left_inv := fun φ ↦ by
        ext x
        let I : MaximalSpectrum R₀ := ⟨RingHom.ker φ.toRingHom, RingHom.ker_isMaximal_of_surjective φ.toRingHom
          fun c ↦ ⟨algebraMap ℂ R₀ c, AlgHom.commutes φ c⟩⟩
        have _ : I.asIdeal.IsMaximal := I.isMaximal
        let _ : Field (R₀ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
        have _ : Module.Finite ℂ (R₀ ⧸ I.asIdeal) :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ I.asIdeal).toLinearMap
            Ideal.Quotient.mk_surjective
        let eI : (R₀ ⧸ I.asIdeal) ≃ₐ[ℂ] ℂ :=
          AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId ℂ (R₀ ⧸ I.asIdeal))
            IsAlgClosed.algebraMap_bijective_of_isIntegral
        have h_ker_eq : ∀ y : R₀, (eI (Ideal.Quotient.mkₐ ℂ I.asIdeal y)) = φ y := by
          intro y
          have hy_eq : Ideal.Quotient.mkₐ ℂ I.asIdeal y = algebraMap ℂ (R₀ ⧸ I.asIdeal) (φ y) := by
            rw [← AlgHom.commutes (Ideal.Quotient.mkₐ ℂ I.asIdeal) (φ y)]
            simp only [Ideal.Quotient.mkₐ_eq_mk]
            apply Ideal.Quotient.eq.mpr
            change y - algebraMap ℂ R₀ (φ y) ∈ RingHom.ker φ.toRingHom
            simp
          rw [hy_eq]
          exact AlgHom.commutes eI.toAlgHom (φ y)
        exact h_ker_eq x
      right_inv := fun I ↦ by
        ext x
        have _ : I.asIdeal.IsMaximal := I.isMaximal
        let _ : Field (R₀ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
        have _ : Module.Finite ℂ (R₀ ⧸ I.asIdeal) :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ I.asIdeal).toLinearMap
            Ideal.Quotient.mk_surjective
        let eI : (R₀ ⧸ I.asIdeal) ≃ₐ[ℂ] ℂ :=
          AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId ℂ (R₀ ⧸ I.asIdeal))
            IsAlgClosed.algebraMap_bijective_of_isIntegral
        change eI (Ideal.Quotient.mkₐ ℂ I.asIdeal x) = 0 ↔ x ∈ I.asIdeal
        rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] }
  let e_C : R₀ ≃ₐ[ℂ] (MaximalSpectrum R₀ → ℂ) :=
    (AlgEquiv.ofRingEquiv (f := e_pi.toRingEquiv) fun c ↦ by ext I; rfl).trans
      (AlgEquiv.piCongrRight fun I ↦ by
        have _ : I.asIdeal.IsMaximal := I.isMaximal
        let _ : Field (R₀ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
        have _ : Module.Finite ℂ (R₀ ⧸ I.asIdeal) :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ I.asIdeal).toLinearMap
            Ideal.Quotient.mk_surjective
        exact AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId ℂ (R₀ ⧸ I.asIdeal))
          IsAlgClosed.algebraMap_bijective_of_isIntegral)
  have _ : Fintype (MaximalSpectrum R₀) := Fintype.ofFinite (MaximalSpectrum R₀)
  rw [e_C.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Nat.card_congr e_pts, Nat.card_eq_fintype_card]


end Lib.HilbertGalois.Carayol
