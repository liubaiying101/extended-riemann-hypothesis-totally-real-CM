module

public import Lib.HilbertModularForms.Geometry.Igusa.OrdinaryCMTorusBase

/-!
# Ordinary `𝒫`-Polarized CM Tori with Level-`m` Structure

Re-exports the ordinary CM type, Hermitian action, and `𝒫`-polarization data constructed in
`OrdinaryCMTorusEmbeddings`–`OrdinaryCMTorusPolarization`, and proves that multiplication by
`π` and `star π` fixes all `m`-torsion (`frobAction_eq_id_on_mTorsion`) and yields a Frobenius-fixed
level-`m` structure with any prescribed symplectic determinant `ζ` (`exists_levelMStructure`).
-/

@[expose] public section

noncomputable section

open NumberField Complex NNReal Ideal Submodule
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- Multiplication by both `π` and `star π` acts as the identity on the `m`-torsion `A_K[m]`
(since `(π - 1) / m ∈ 𝓞 K`). -/
theorem CMPolarizationData.frobAction_eq_id_on_mTorsion {P : OrdinaryCMParams F p r m n a u}
    {v : Valuation ℂ ℝ≥0} {hv : v p < 1} {cl : NarrowClassGroup F}
    (D : CMPolarizationData P hv cl) (x : D.Torus) (hx : m • x = 0) :
    D.torusAction P.frobRootInt x = x ∧ D.torusAction (star P.frobRootInt) x = x := by
  let γ : 𝓞 P.CMField := ⟨(P.frobRoot - 1) / (m : P.CMField), P.isIntegral_frobRoot_sub_one_div_m⟩
  have hmul : (m : 𝓞 P.CMField) * γ = P.frobRootInt - 1 := Subtype.ext <|
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr P.hm.ne')
  have hmul_star : (m : 𝓞 P.CMField) * star γ = star P.frobRootInt - 1 := by
    have h := congrArg star hmul
    simpa [star_mul'] using h
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective D.L x
  have hact (a : 𝓞 P.CMField) :
      D.torusAction ((m : 𝓞 P.CMField) * a) (Submodule.Quotient.mk z) = 0 := by
    have hz : cmAction P hv ((m : 𝓞 P.CMField) * a) z = m • cmAction P hv a z := by
      ext w; simp [cmAction, nsmul_eq_mul]; ring
    have h_eq : D.torusAction ((m : 𝓞 P.CMField) * a) (Submodule.Quotient.mk z) =
        D.torusAction a (m • Submodule.Quotient.mk z) := by
      change D.L.mkQ (cmAction P hv ((m : 𝓞 P.CMField) * a) z) = D.torusAction a (m • D.L.mkQ z)
      rw [hz, map_nsmul (D.L.mkQ), map_nsmul (D.torusAction a)]
      rfl
    rw [h_eq, hx, map_zero]
  have hsub (b : 𝓞 P.CMField) : D.torusAction (b - 1) (Submodule.Quotient.mk z) =
      D.torusAction b (Submodule.Quotient.mk z) - Submodule.Quotient.mk z := by
    have hz : cmAction P hv (b - 1) z = cmAction P hv b z - z := by ext w; simp [cmAction, sub_mul]
    change D.L.mkQ (cmAction P hv (b - 1) z) = D.L.mkQ (cmAction P hv b z) - D.L.mkQ z
    rw [hz, map_sub]
  exact ⟨sub_eq_zero.mp (by rw [← hsub, ← hmul]; exact hact γ),
    sub_eq_zero.mp (by rw [← hsub, ← hmul_star]; exact hact (star γ))⟩

/-- Every ordinary CM torus `A_K` admits a Frobenius-fixed level-`m` structure with any prescribed
symplectic determinant `ζ ∈ (𝓞 F / m 𝓞 F)ˣ`. -/
theorem exists_levelMStructure {P : OrdinaryCMParams F p r m n a u}
    {v : Valuation ℂ ℝ≥0} {hv : v p < 1} {cl : NarrowClassGroup F}
    (D : CMPolarizationData P hv cl) (ζ : (𝓞 F ⧸ levelIdeal F m)ˣ) :
    Nonempty (LevelMStructure D ζ) := by
  have := D.fullRank
  have hrank : Module.finrank ℤ D.L = Module.finrank ℤ (Fin 2 → 𝓞 F) := by
    have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
    rw [ZLattice.rank ℝ D.L, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Complex.finrank_real_complex, hcard, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      NumberField.RingOfIntegers.rank, mul_comm]
  let eL : D.L ≃+ (Fin 2 → 𝓞 F) :=
    ((Module.finBasis ℤ D.L).equiv (Module.finBasis ℤ (Fin 2 → 𝓞 F)) (finCongr hrank)).toAddEquiv
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hm.ne'
  let f : D.L →+ D.torsionSubgroup m :=
    { toFun := fun l ↦ ⟨D.L.mkQ ((m : ℝ)⁻¹ • (l : CMVec F)), by
        change m • D.L.mkQ ((m : ℝ)⁻¹ • (l : CMVec F)) = 0
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm0, one_smul]
        exact (Submodule.Quotient.mk_eq_zero D.L).mpr l.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp [smul_add, map_add]) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D.L q
    have hx : m • x ∈ D.L := by
      rw [← Submodule.Quotient.mk_eq_zero D.L]
      change D.L.mkQ (m • x) = 0
      rw [map_nsmul]
      exact hq
    refine ⟨⟨m • x, hx⟩, Subtype.ext ?_⟩
    simp [f, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm0]
  let g : D.L →+ (Fin 2 → (𝓞 F ⧸ levelIdeal F m)) :=
    { toFun := fun l i ↦ Ideal.Quotient.mk (levelIdeal F m) (eL l i)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  have hg_surj : Function.Surjective g := fun y ↦ by
    choose s hs using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    refine ⟨eL.symm s, funext fun i ↦ ?_⟩
    simp [g, hs]
  have hker : f.ker = g.ker := by
    ext l
    have hfk : l ∈ f.ker ↔ ∃ l' : D.L, m • l' = l := by
      rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
      change (D.L.mkQ ((m : ℝ)⁻¹ • (l : CMVec F)) = 0) ↔ _
      rw [D.L.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hl
        refine ⟨⟨(m : ℝ)⁻¹ • (l : CMVec F), hl⟩, Subtype.ext ?_⟩
        change (m : ℕ) • ((m : ℝ)⁻¹ • (l : CMVec F)) = (l : CMVec F)
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hm0, one_smul]
      · rintro ⟨l', rfl⟩
        change (m : ℝ)⁻¹ • ((m : ℕ) • (l' : CMVec F)) ∈ D.L
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        exact l'.2
    have hgk : l ∈ g.ker ↔ ∃ l' : D.L, m • l' = l := by
      simp only [AddMonoidHom.mem_ker, g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff,
        Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      constructor
      · intro hl
        choose c hc using hl
        refine ⟨eL.symm c, eL.injective ?_⟩
        ext i
        rw [map_nsmul, Pi.smul_apply, eL.apply_symm_apply, nsmul_eq_mul, ← hc i]
      · rintro ⟨l', rfl⟩ i
        refine ⟨eL l' i, ?_⟩
        rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, mul_comm]
    exact hfk.trans hgk.symm
  let hquot : (D.L ⧸ g.ker) ≃+ (D.L ⧸ f.ker) := hker ▸ AddEquiv.refl _
  let basis : (Fin 2 → (𝓞 F ⧸ levelIdeal F m)) ≃+ D.torsionSubgroup m :=
    (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj).symm.trans
      (hquot.trans (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj))
  exact ⟨⟨basis, fun x ↦ (D.frobAction_eq_id_on_mTorsion x.1 x.2).1⟩⟩

end Lib.HilbertModularForms.Geometry.Igusa
