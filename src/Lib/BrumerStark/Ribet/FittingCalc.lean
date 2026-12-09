module

public import Lib.BrumerStark.Ribet.CocycleDefs
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.Ribet.CocycleFinite
import Lib.BrumerStark.Ribet.GlueEigensystems
import Lib.BrumerStark.Ribet.LocalCoboundary
import Lib.BrumerStark.Ribet.Surjection
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Fitting-Ideal Calculation over `R_Ψ` (DK §9.5: Lemma 9.9, Thm 9.10, Cor. 9.11)

Proves the `R_Ψ`-level Fitting-ideal inclusion `Fitt_{R_Ψ}(Sel_Σ^T(H)_{R_Ψ}) ⊆ (Θ^#)`:

* `exists_unit_generators_B0` (DK Lemma 9.9, `dk.txt L4114–4135`): `B₀` is generated over `R_Ψ`
  by finitely many elements that are units (non-zerodivisors) in `K = TotalFrac G` (using
  `G.irreducible` for both CM and non-CM forms);
* `exists_unit_generators_B`: adjoining `{A_v / C_v : v ∈ Sram}` yields finite unit generators
  of `B` over `R_Ψ`;
* `fittingIdeal_Bp_le_span_theta` (DK Thm 9.10, `dk.txt L4137–4218`): using the auxiliary
  generators `c_v` (`v ∈ P'`), column scaling in `K`, and `E.U_detects`, proves
  `Fitt_{R_Ψ}(B^p) ⊆ (Θ^#)` whenever `ℓ^m ∈ (Θ^#)`;
* `fittingIdeal_Sel_RΨ_le_span_theta` (DK Cor. 9.11, `dk.txt L4225–4250`): combines
  `exists_surj_nabla_to_Bp`, `fittingIdeal_Bp_le_span_theta`, and `RW.transposeEquiv` to deduce
  `Fitt_{R_Ψ}(Sel_Σ^T(H)_{R_Ψ}) ⊆ (Θ^#)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct Matrix IsMulCommutative

namespace Lib.BrumerStark.Ribet

section FittingCalculation

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m}
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : OrdinaryHilbertGaloisRepDatum E}

private lemma infinite_O {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Infinite O := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine Infinite.of_injective (fun n : ℕ ↦ ϖ ^ n) fun a b hab ↦ ?_
  by_contra hne; wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have h1 : (1 : O) = ϖ ^ (k + 1) := mul_left_cancel₀ (pow_ne_zero a hϖ.ne_zero) (by simpa [pow_add, mul_assoc] using hab)
  exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨ϖ ^ k, by rw [pow_succ'] at h1; exact h1.symm⟩)

omit [Module.Finite ℤ_[ℓ] O] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in private lemma exists_avoid_zero_O (G : OrdinaryHilbertGaloisRepDatum E)
    (u w : TotalFrac G) (S : Finset G.Mbar) (hS : ∀ f ∈ S, u.val f ≠ 0 ∨ w.val f ≠ 0) :
    ∃ c : O, ∀ f ∈ S, (u + (algebraMap O (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) c) • w).val f ≠ 0 := by
  classical
  have : Infinite O := infinite_O
  have hinj : ∀ a b : O, algebraMap G.O' (FractionRing G.O') (algebraMap O G.O' a) =
      algebraMap G.O' (FractionRing G.O') (algebraMap O G.O' b) → a = b :=
    fun _ _ h ↦ G.algebraMap_injective (IsFractionRing.injective G.O' (FractionRing G.O') h)
  have hsmul : ∀ (c : O) (x : TotalFrac G) (f : G.Mbar),
      ((algebraMap O (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) c) • x).val f =
        algebraMap G.O' (FractionRing G.O') (algebraMap O G.O' c) * x.val f := fun c x f ↦ by
    rw [Algebra.smul_def, TotalFrac.val_mul]; congr 1
    change algebraMap G.O' (FractionRing G.O') (G.eig f (algebraMap _ E.Ttilde (algebraMap O _ c))) = _
    rw [← IsScalarTower.algebraMap_apply O _ E.Ttilde, AlgHom.commutes]
  let P (f : G.Mbar) : Prop := ∃ c : O, (u + (algebraMap O (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) c) • w).val f = 0
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image fun f ↦ if h : P f then h.choose else 0)
  refine ⟨c, fun f hf hzero ↦ hc (Finset.mem_image.mpr ⟨f, hf, ?_⟩)⟩
  split_ifs with h'
  · have hc0 : (u + (algebraMap O (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) h'.choose) • w).val f = 0 := h'.choose_spec
    rw [TotalFrac.val_add, hsmul] at hzero hc0
    have hw0 : w.val f ≠ 0 := fun hw ↦ (hS f hf).elim (fun hu ↦ hu (by simpa [hw] using hzero)) (fun hw' ↦ hw' hw)
    have heq : algebraMap G.O' (FractionRing G.O') (algebraMap O G.O' h'.choose) * w.val f =
        algebraMap G.O' (FractionRing G.O') (algebraMap O G.O' c) * w.val f := by rw [← add_right_inj (u.val f)]; exact hc0.trans hzero.symm
    exact hinj h'.choose c (mul_right_cancel₀ hw0 heq)
  · exact absurd ⟨c, hzero⟩ h'

omit [Module.Finite ℤ_[ℓ] O] in private lemma exists_unit_mem_B0 (W : WrenchData E G) : ∃ u : TotalFrac G, u ∈ B0 W ∧ IsUnit u := by
  have hb_ne : ∀ f : G.Mbar, ∃ σ : Gal(New.Ω/F), (W.b σ).val f ≠ 0 := fun f ↦ by
    let Qf : GL (Fin 2) (FractionRing G.O') := TotalFrac.evalGL f W.Q
    let v : Fin 2 → FractionRing G.O' := (Qf : Matrix (Fin 2) (Fin 2) _) *ᵥ (![0, 1] : Fin 2 → FractionRing G.O')
    have hv0 : v ≠ 0 := fun hv ↦ by
      have h1 : ((Qf⁻¹ : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) _) *ᵥ v = ![0, 1] := by
        dsimp [v]; rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      rw [hv, Matrix.mulVec_zero] at h1; exact one_ne_zero (congrFun h1.symm 1)
    obtain ⟨σ, hσ⟩ := G.irreducible f v hv0
    refine ⟨σ, fun hb0 ↦ hσ ((W.d σ).val f) ?_⟩
    have hdiag : (TotalFrac.evalGL f (W.ρDiag σ) : Matrix (Fin 2) (Fin 2) _) *ᵥ (![0, 1] : Fin 2 → FractionRing G.O') =
        (W.d σ).val f • (![0, 1] : Fin 2 → FractionRing G.O') := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TotalFrac.evalGL, TotalFrac.evalHom, WrenchData.d]; exact hb0
    have hconj : (Qf : Matrix (Fin 2) (Fin 2) _) * (TotalFrac.evalGL f (W.ρDiag σ) : Matrix (Fin 2) (Fin 2) _) =
        repMatrixK (G.ρ f) σ * (Qf : Matrix (Fin 2) (Fin 2) _) := by
      ext i j
      have h1 : (W.Q : Matrix (Fin 2) (Fin 2) (TotalFrac G)) * (W.ρDiag σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) =
          (ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)) * (W.Q : Matrix (Fin 2) (Fin 2) (TotalFrac G)) := by
        rw [W.ρDiag_apply, ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      simpa [Qf, TotalFrac.evalGL, TotalFrac.evalHom, Matrix.mul_apply, Fin.sum_univ_two, ρProd, repMatrixK, TotalFrac.mkGL]
        using congrArg (fun M : Matrix (Fin 2) (Fin 2) (TotalFrac G) ↦ (M i j).val f) h1
    have hmul := congrArg ((Qf : Matrix (Fin 2) (Fin 2) _) *ᵥ ·) hdiag
    rwa [Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hmul
  suffices h : ∀ S : Finset G.Mbar, ∃ u : TotalFrac G, u ∈ B0 W ∧ ∀ f ∈ S, u.val f ≠ 0 by
    obtain ⟨u, hu, huv⟩ := h Finset.univ; exact ⟨u, hu, (TotalFrac.isUnit_iff u).mpr fun f ↦ huv f (Finset.mem_univ f)⟩
  intro S; classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, (B0 W).zero_mem, fun _ hf ↦ absurd hf (Finset.notMem_empty _)⟩
  | insert f S hfS ih =>
    obtain ⟨u, huB, huS⟩ := ih; obtain ⟨σ, hσ⟩ := hb_ne f
    obtain ⟨c, hc⟩ := exists_avoid_zero_O G u (W.b σ) (insert f S) fun g hg ↦
      (Finset.mem_insert.mp hg).elim (fun heq ↦ Or.inr (heq ▸ hσ)) (fun hgS ↦ Or.inl (huS g hgS))
    exact ⟨u + (algebraMap O (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) c) • W.b σ,
      (B0 W).add_mem huB ((B0_RΨ W).smul_mem _ (b_mem_B0 W σ)), hc⟩

omit [Module.Finite ℤ_[ℓ] O] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in private lemma exists_unit_generators_of_finite
    (M : Submodule (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G))
    [Module.Finite (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) M] (hunit : ∃ u ∈ M, IsUnit u) :
    ∃ (n : ℕ) (b : Fin n → TotalFrac G), (∀ i, b i ∈ M ∧ IsUnit (b i)) ∧
      Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (Set.range b) = M := by
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  obtain ⟨u, huM, hu_unit⟩ := hunit; obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RΨ) (M := M)
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp ⟨s, hs⟩
  choose c hc using fun j : Fin k ↦ exists_avoid_zero_O G (g j).1 u Finset.univ fun f _ ↦ Or.inr ((TotalFrac.isUnit_iff u).mp hu_unit f)
  let y : Fin k → TotalFrac G := fun j ↦ (g j).1 + (algebraMap O RΨ (c j)) • u
  refine ⟨k + 1, Fin.cons u y, Fin.cases ⟨huM, hu_unit⟩ (fun j ↦
      ⟨M.add_mem (g j).2 (M.smul_mem _ huM), (TotalFrac.isUnit_iff _).mpr fun f ↦ hc j f (Finset.mem_univ f)⟩),
    le_antisymm (Submodule.span_le.mpr ?_) fun x hxM ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩; exact Fin.cases huM (fun j ↦ M.add_mem (g j).2 (M.smul_mem _ huM)) i
  · have hxmap : x ∈ Submodule.span RΨ (Set.range fun j ↦ (g j).1) := by
      have := Submodule.mem_map_of_mem (f := M.subtype) (show (⟨x, hxM⟩ : M) ∈ Submodule.span RΨ (Set.range g) by rw [hg]; exact Submodule.mem_top)
      rwa [Submodule.map_span, ← Set.range_comp] at this
    refine Submodule.span_le.mpr ?_ hxmap; rintro _ ⟨j, rfl⟩; dsimp only
    rw [show (g j).1 = y j - (algebraMap O RΨ (c j)) • u by simp [y]]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j.succ, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

/-- **Dasgupta–Kakde Lemma 9.9** (`dk.txt L4114–4135`): `B₀` can be generated over `R_Ψ` by
finitely many elements that are units (non-zerodivisors) in `K = TotalFrac G`.
Uses `G.irreducible` on each eigenform factor `f ∈ Mbar` and infinitude of `O`. -/
theorem exists_unit_generators_B0
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) :
    ∃ (n : ℕ) (b : Fin n → TotalFrac G),
      (∀ i, b i ∈ B0 W ∧ IsUnit (b i)) ∧
      Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (Set.range b) =
        (B0 W).restrictScalars (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) := by
  have _ := hΘ_not_unit; have _ : Module.Finite ℤ_[ℓ] O := inferInstance; have := finite_B0 W
  exact exists_unit_generators_of_finite (B0_RΨ W) (exists_unit_mem_B0 W)

/-- Adjoining `{A_v / C_v : v ∈ Sram}` to the generators of `exists_unit_generators_B0` yields a
finite set of unit generators of `B` over `R_Ψ` (DK `dk.txt L4151–4153`). -/
theorem exists_unit_generators_B
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    ∃ (n : ℕ) (b : Fin n → TotalFrac G),
      (∀ i, b i ∈ B W hSram ∧ IsUnit (b i)) ∧
      Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (Set.range b) =
        (B W hSram).restrictScalars (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) := by
  have _ := hΘ_not_unit; have _ : Module.Finite ℤ_[ℓ] O := inferInstance; have := finite_B W hSram; obtain ⟨u, hu0, hu_unit⟩ := exists_unit_mem_B0 W
  exact exists_unit_generators_of_finite (B_RΨ W hSram) ⟨u, B0_le_B W hSram hu0, hu_unit⟩

private lemma mem_BrelK_decomposition
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1) (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) {n : ℕ} {b : Fin n → TotalFrac G}
    (hb_span : Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (Set.range b) = B_RΨ W hSram)
    {x : TotalFrac G} (hx : x ∈ BrelK W hSram) :
    ∃ (zP : E.Pprime → E.Tsub) (zI : Fin n → E.Tsub) (r : Fin n → trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ),
      (∀ v, zP v ∈ I_sub E) ∧ (∀ k, zI k ∈ I_sub E) ∧
      x = (∑ v : E.Pprime, W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1 * TotalFrac.ofTsubHom G (zP v)) +
          ∑ k : Fin n, (TotalFrac.ofTsubHom G (zI k) + algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G)
            ((ℓ : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ m * r k)) * b k := by
  classical
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  let S_decomp : Submodule RΨ (TotalFrac G) :=
    { carrier := {x | ∃ (zP : E.Pprime → E.Tsub) (zI : Fin n → E.Tsub) (r : Fin n → RΨ),
        (∀ v, zP v ∈ I_sub E) ∧ (∀ k, zI k ∈ I_sub E) ∧
        x = (∑ v : E.Pprime, W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1 * TotalFrac.ofTsubHom G (zP v)) +
            ∑ k : Fin n, (TotalFrac.ofTsubHom G (zI k) + algebraMap RΨ (TotalFrac G) ((ℓ : RΨ) ^ m * r k)) * b k}
      zero_mem' := ⟨0, 0, 0, fun _ ↦ (I_sub E).zero_mem, fun _ ↦ (I_sub E).zero_mem, by simp⟩
      add_mem' := by rintro _ _ ⟨zP₁, zI₁, r₁, hP₁, hI₁, rfl⟩ ⟨zP₂, zI₂, r₂, hP₂, hI₂, rfl⟩; exact ⟨zP₁ + zP₂, zI₁ + zI₂, r₁ + r₂,
        fun v ↦ (I_sub E).add_mem (hP₁ v) (hP₂ v), fun k ↦ (I_sub E).add_mem (hI₁ k) (hI₂ k), by simp only [Pi.add_apply, RingHom.map_add, mul_add, add_mul, Finset.sum_add_distrib]; ring⟩
      smul_mem' := by
        rintro s _ ⟨zP, zI, r, hP, hI, rfl⟩; let sT : E.Tsub := algebraMap RΨ E.Tsub s
        refine ⟨fun v ↦ sT * zP v, fun k ↦ sT * zI k, fun k ↦ s * r k, fun v ↦ (I_sub E).mul_mem_left sT (hP v), fun k ↦ (I_sub E).mul_mem_left sT (hI k), ?_⟩
        have hsT : TotalFrac.ofTsubHom G sT = algebraMap RΨ (TotalFrac G) s := rfl
        rw [Algebra.smul_def, mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun v _ ↦ by dsimp only; rw [RingHom.map_mul, hsT]; ring
        · exact Finset.sum_congr rfl fun k _ ↦ by dsimp only; rw [show (ℓ : RΨ) ^ m * (s * r k) = s * ((ℓ : RΨ) ^ m * r k) by ring]; simp only [RingHom.map_mul, hsT]; ring }
  refine (sup_le (sup_le ?_ ?_) ?_ : BrelK W hSram ≤ S_decomp) hx
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨r, hr, y, hyB, rfl⟩
    have hyB' : y ∈ B_RΨ W hSram := hyB; rw [← hb_span] at hyB'; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun RΨ).mp hyB'
    refine ⟨0, fun k ↦ r * algebraMap RΨ E.Tsub (c k), 0, fun _ ↦ (I_sub E).zero_mem, fun k ↦ (I_sub E).mul_mem_right _ hr, ?_⟩
    simp only [Pi.zero_apply, RingHom.map_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero]; rw [← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [RingHom.map_mul, Algebra.smul_def, show algebraMap RΨ (TotalFrac G) (c k) = TotalFrac.ofTsubHom G (algebraMap RΨ E.Tsub (c k)) from rfl, mul_assoc]
  · have hBp : Bprime W ≤
        { carrier := {x | ∃ zP : E.Pprime → E.Tsub, (∀ v, zP v ∈ I_sub E) ∧ x = ∑ v : E.Pprime, W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1 * TotalFrac.ofTsubHom G (zP v)}
          zero_mem' := ⟨0, fun _ ↦ (I_sub E).zero_mem, by simp⟩
          add_mem' := by rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩; exact ⟨z₁ + z₂, fun v ↦ (I_sub E).add_mem (hz₁ v) (hz₂ v), by simp only [Pi.add_apply, RingHom.map_add, mul_add, Finset.sum_add_distrib]⟩
          smul_mem' := by rintro t _ ⟨z, hz, rfl⟩; refine ⟨fun v ↦ t * z v, fun v ↦ (I_sub E).mul_mem_left t (hz v), ?_⟩; change TotalFrac.ofTsubHom G t * _ = _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by dsimp only; rw [RingHom.map_mul]; ring } := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨v, hv, σ, hσ, rfl⟩
      obtain ⟨z, hzI, hzb⟩ := b_inertia_Pprime_mem_I hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hv hσ
      refine ⟨Pi.single ⟨v, hv⟩ z, fun w ↦ by by_cases hw : w = ⟨v, hv⟩ <;> simp [hw, hzI, (I_sub E).zero_mem], ?_⟩
      rw [Finset.sum_eq_single ⟨v, hv⟩ (fun w _ hw ↦ by simp [Pi.single_eq_of_ne hw]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]; simp [hzb]
    intro y hy; obtain ⟨zP, hzP, rfl⟩ := hBp hy; exact ⟨zP, 0, 0, hzP, fun _ ↦ (I_sub E).zero_mem, by simp⟩
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨y, hyB, rfl⟩
    have hyB' : y ∈ B_RΨ W hSram := hyB; rw [← hb_span] at hyB'; obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun RΨ).mp hyB'
    refine ⟨0, 0, c, fun _ ↦ (I_sub E).zero_mem, fun _ ↦ (I_sub E).zero_mem, ?_⟩
    simp only [Pi.zero_apply, RingHom.map_zero, mul_zero, Finset.sum_const_zero, zero_add]; rw [← hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, RingHom.map_mul, RingHom.map_pow, map_natCast, mul_assoc]

/-- **Dasgupta–Kakde Theorem 9.10** (`dk.txt L4137–4218`): if `ℓ^m ∈ (Θ^#)` in `R_Ψ`, then
`Fitt_{R_Ψ}(B^p) ⊆ (Θ^#)`.
Proof sketch: take the generating tuple `(c_v)_{v ∈ P'} ⊕ (b_i)_{i : Fin n}` for `B^p`, rewrite
any relation matrix `M = (W | Z)` using `exists_c_Pprime`, `b_inertia_Pprime_mem_I`, and
`Brel`, cancel column units `A_v/C_v` and `b_i` in `K = TotalFrac G` to get `det M'' = 0` in
`𝕋̃_𝔐`, apply `E.φ`, conclude `det M + ℓ^m r ∈ (Θ^#)` via `E.U_detects`, and use `hm`. -/
theorem fittingIdeal_Bp_le_span_theta
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (hm : (ℓ : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ m ∈
      Ideal.span {trivialZeroFreeTheta θ}) :
    ∀ x : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ,
      MemFittingIdealZero (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (Bp W hSram) x →
      x ∈ Ideal.span {trivialZeroFreeTheta θ} := by
  classical
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  have : Nontrivial RΨ := by
    by_contra hns; rw [not_nontrivial_iff_subsingleton] at hns
    exact hΘ_not_unit ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  have := finite_B W hSram; have : Module.Finite RΨ (Bp W hSram) := Module.Finite.of_surjective _ (Brel W hSram).mkQ_surjective
  obtain ⟨n, b, hb, hb_span⟩ := exists_unit_generators_B hΘ_not_unit W hSram
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by
    subst hn; obtain ⟨f₀⟩ := nonempty_Mbar_of_not_isUnit G hΘ_not_unit; obtain ⟨u, hu0, hu_unit⟩ := exists_unit_mem_B0 W
    have huB : u ∈ B_RΨ W hSram := B0_le_B W hSram hu0; unfold B_RΨ at huB; rw [← hb_span] at huB
    have hu0' : u = 0 := by simpa [Submodule.mem_span_range_iff_exists_fun] using huB
    exact (TotalFrac.isUnit_iff u).mp hu_unit f₀ (by simp [hu0'])
  let k₀ : Fin n := ⟨0, hn_pos⟩
  choose c hc_mem z_c hz_c hc_eq using fun v : E.Pprime ↦ exists_c_Pprime hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram v.2
  let ι := E.Pprime ⊕ Fin n; let g₀ : ι → B_RΨ W hSram := Sum.elim (fun v ↦ ⟨c v, hc_mem v⟩) (fun k ↦ ⟨b k, (hb k).1⟩)
  let φ : (ι → RΨ) →ₗ[RΨ] Bp W hSram := (Brel W hSram).mkQ.comp (Fintype.linearCombination RΨ g₀)
  have hφ : Function.Surjective φ := fun y ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := (Brel W hSram).mkQ_surjective y; have hx' : x ∈ B_RΨ W hSram := hx; unfold B_RΨ at hx'; rw [← hb_span] at hx'
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun RΨ).mp hx'
    refine ⟨Sum.elim (0 : E.Pprime → RΨ) w, congrArg (Brel W hSram).mkQ (Subtype.ext ?_)⟩
    change (B_RΨ W hSram).subtype (Fintype.linearCombination RΨ g₀ (Sum.elim (0 : E.Pprime → RΨ) w)) = x
    rw [Fintype.linearCombination_apply, map_sum, Fintype.sum_sum_type]; simp [g₀, hw]
  intro x hx
  rw [memFittingIdealZero_iff, TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ 0, Module.finrank_fintype_fun_eq_card, Nat.sub_zero] at hx
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm; let bas := (Pi.basisFun RΨ ι).reindex (Fintype.equivFin ι)
  rw [Submodule.minorsIdeal_eq_span_det bas] at hx; refine Ideal.span_le.mpr ?_ hx; rintro _ ⟨w, hw, rfl⟩
  let M : Matrix ι ι RΨ := Matrix.of fun i j ↦ w (e.symm i) j
  have hdet_eq : bas.det w = M.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    have ht : (bas.toMatrix w)ᵀ = M.submatrix e e := by ext i j; simp [bas, e, M, Module.Basis.toMatrix_apply]
    rw [ht, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  have hker : ∀ i : ι, ∑ j : ι, algebraMap RΨ (TotalFrac G) (M i j) * (g₀ j).1 ∈ BrelK W hSram := fun i ↦ by
    have hi := hw (e.symm i); rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hi
    change ((Fintype.linearCombination RΨ g₀ (w (e.symm i)) : B_RΨ W hSram) : TotalFrac G) ∈ BrelK W hSram at hi
    simpa [Fintype.linearCombination_apply, M, Algebra.smul_def] using hi
  choose zP zI r hzP hzI hdecomp using fun i ↦ mem_BrelK_decomposition hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hb_span (hker i)
  let M'' : Matrix ι ι E.Ttilde := Matrix.of fun i ↦ Sum.elim
    (fun v ↦ algebraMap RΨ E.Ttilde (M i (Sum.inl v)) * (E.U v.1 - algebraMap RΨ E.Ttilde (diamondChar F H RΨ v.1) + (z_c v : E.Ttilde)) - (zP i v : E.Ttilde))
    (fun k ↦ algebraMap RΨ E.Ttilde (M i (Sum.inr k) - (ℓ : RΨ) ^ m * r i k) - (zI i k : E.Ttilde))
  let colScale : ι → TotalFrac G := Sum.elim (fun v ↦ W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1) b
  have hmulVec : (M''.map (algebraMap E.Ttilde (TotalFrac G))) *ᵥ colScale = 0 := by
    refine funext fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]; rw [Fintype.sum_sum_type]
    have hmapR : ∀ t : RΨ, algebraMap E.Ttilde (TotalFrac G) (algebraMap RΨ E.Ttilde t) = algebraMap RΨ (TotalFrac G) t := fun _ ↦ rfl
    have hmapT : ∀ t : E.Tsub, algebraMap E.Ttilde (TotalFrac G) (t : E.Ttilde) = TotalFrac.ofTsubHom G t := fun _ ↦ rfl
    simp only [M'', colScale, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, RingHom.map_sub, RingHom.map_mul, hmapR, hmapT, sub_mul, Finset.sum_sub_distrib]
    have hi := hdecomp i; rw [Fintype.sum_sum_type] at hi
    have hL : (∑ v : E.Pprime, algebraMap RΨ (TotalFrac G) (M i (Sum.inl v)) * (g₀ (Sum.inl v)).1) =
        ∑ v : E.Pprime, algebraMap RΨ (TotalFrac G) (M i (Sum.inl v)) *
          algebraMap E.Ttilde (TotalFrac G) (E.U v.1 - algebraMap RΨ E.Ttilde (diamondChar F H RΨ v.1) + (z_c v : E.Ttilde)) *
          W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1 := Finset.sum_congr rfl fun v _ ↦ by
      change _ * c v = _; rw [hc_eq v, RingHom.map_add]; dsimp only [RΨ]
      rw [show TotalFrac.ofTsubHom G (z_c v) = algebraMap E.Ttilde (TotalFrac G) (z_c v : E.Ttilde) from rfl]; ring
    have hZ : ∑ v : E.Pprime, TotalFrac.ofTsubHom G (zP i v) * W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1 =
        ∑ v : E.Pprime, W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1 * TotalFrac.ofTsubHom G (zP i v) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hR : ∑ k : Fin n, (algebraMap RΨ (TotalFrac G) (M i (Sum.inr k)) - algebraMap RΨ (TotalFrac G) ((ℓ : RΨ) ^ m * r i k)) * b k -
        ∑ k : Fin n, TotalFrac.ofTsubHom G (zI i k) * b k = (∑ k : Fin n, algebraMap RΨ (TotalFrac G) (M i (Sum.inr k)) * b k) -
        ∑ k : Fin n, (TotalFrac.ofTsubHom G (zI i k) + algebraMap RΨ (TotalFrac G) ((ℓ : RΨ) ^ m * r i k)) * b k := by
      simp only [RingHom.map_mul, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    have hhi : ∑ v : E.Pprime, algebraMap RΨ (TotalFrac G) (M i (Sum.inl v)) * (g₀ (Sum.inl v)).1 + ∑ k : Fin n, algebraMap RΨ (TotalFrac G) (M i (Sum.inr k)) * b k =
        ∑ v : E.Pprime, W.A_over_C v.1 ((E.mem_Pprime v.1).mp v.2).1 * TotalFrac.ofTsubHom G (zP i v) +
        ∑ k : Fin n, (TotalFrac.ofTsubHom G (zI i k) + algebraMap RΨ (TotalFrac G) ((ℓ : RΨ) ^ m * r i k)) * b k := hi
    simp only [RingHom.map_mul, sub_mul, Finset.sum_sub_distrib] at hhi hR ⊢; linear_combination hhi - hL - hZ + hR
  have hdet0_K : (M''.map (algebraMap E.Ttilde (TotalFrac G))).det = 0 := by
    have hadj := congrArg ((M''.map (algebraMap E.Ttilde (TotalFrac G))).adjugate *ᵥ ·) hmulVec
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    exact (hb k₀).2.mul_left_eq_zero.mp (congrFun hadj (Sum.inr k₀))
  have hdet0 : M''.det = 0 := TotalFrac.algebraMap_Ttilde_injective G (by simpa [RingHom.map_det] using hdet0_K)
  let N : Matrix ι ι RΨ := Matrix.of fun i ↦ Sum.elim (fun v ↦ M i (Sum.inl v)) (fun k ↦ M i (Sum.inr k) - (ℓ : RΨ) ^ m * r i k)
  let s : ι → E.W := Sum.elim (fun v ↦ E.φ (E.U v.1 - algebraMap RΨ E.Ttilde (diamondChar F H RΨ v.1))) (fun _ ↦ 1)
  have hφM'' : M''.map E.φ = N.map (algebraMap RΨ E.W) * Matrix.diagonal s := by
    refine Matrix.ext fun i j ↦ ?_; have hz0 : ∀ t ∈ I_sub E, E.φ (t : E.Ttilde) = 0 := fun t ht ↦ ht
    rcases j with v | k
    · simp only [M'', N, s, Matrix.of_apply, Matrix.mul_diagonal, Matrix.map_apply, Sum.elim_inl]
      rw [map_sub E.φ, map_mul E.φ, map_add E.φ, hz0 _ (hz_c v), hz0 _ (hzP i v), add_zero, sub_zero, E.φ.commutes]
    · simp only [M'', N, s, Matrix.of_apply, Matrix.mul_diagonal, Matrix.map_apply, Sum.elim_inr]
      rw [map_sub E.φ, hz0 _ (hzI i k), mul_one, sub_zero, E.φ.commutes]
  have hdetW : algebraMap RΨ E.W N.det * E.φ (∏ v ∈ E.Pprime, (E.U v - algebraMap RΨ E.Ttilde (diamondChar F H RΨ v))) = 0 := by
    have h0 : E.φ.toRingHom M''.det = 0 := by rw [hdet0, RingHom.map_zero]
    rw [RingHom.map_det E.φ.toRingHom] at h0; change (M''.map E.φ).det = 0 at h0; rw [hφM'', Matrix.det_mul, Matrix.det_diagonal] at h0
    change ((algebraMap RΨ E.W).mapMatrix N).det * ∏ i, s i = 0 at h0; rw [← RingHom.map_det] at h0
    have hprod : (∏ j : ι, s j) = E.φ (∏ v ∈ E.Pprime, (E.U v - algebraMap RΨ E.Ttilde (diamondChar F H RΨ v))) := by
      dsimp only [ι]; rw [Fintype.prod_sum_type, map_prod]; simp only [s, Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one]
      exact Finset.prod_coe_sort E.Pprime (fun v ↦ E.φ (E.U v - algebraMap RΨ E.Ttilde (diamondChar F H RΨ v)))
    rwa [hprod] at h0
  let q := Ideal.Quotient.mk (Ideal.span {(ℓ : RΨ) ^ m})
  have hqNM : N.map q = M.map q := Matrix.ext fun i j ↦ by
    rcases j with v | k
    · rfl
    · simp only [Matrix.map_apply, N, Matrix.of_apply, Sum.elim_inr, RingHom.map_sub, RingHom.map_mul]; rw [show q ((ℓ : RΨ) ^ m) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul, sub_zero]
  have hsub : M.det - N.det ∈ Ideal.span {(ℓ : RΨ) ^ m} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub]; change q M.det - q N.det = 0; rw [RingHom.map_det q M, RingHom.map_det q N]; change (M.map q).det - (N.map q).det = 0; rw [hqNM, sub_self]
  rw [show M.det = N.det + (M.det - N.det) by ring]
  exact (Ideal.span {trivialZeroFreeTheta θ}).add_mem (E.U_detects N.det (by rw [mul_comm] at hdetW; exact hdetW)) ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)) hsub)

private lemma det_nabla_mem_span_theta
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1) (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) (RW : RitterWeissDatum ℓ F H D Sram)
    (hm : (ℓ : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ m ∈ Ideal.span {trivialZeroFreeTheta θ}) :
    minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ RW.presentation.rel.det ∈ Ideal.span {trivialZeroFreeTheta θ} := by
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ; let Rm := ellMinusGroupRing F H ℓ; let ZG := MonoidAlgebra ℤ (H ≃ₐ[F] H)
  let : Algebra Rm RΨ := (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ).toAlgebra
  obtain ⟨β, hβ⟩ := exists_surj_nabla_to_Bp hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram RW
  have : Module.Finite Rm (Rm ⊗[ZG] RW.Nabla) := RW.presentation.finite
  have hmem : minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ RW.presentation.rel.det ∈ TauCeti.fittingIdeal RΨ (RΨ ⊗[Rm] (Rm ⊗[ZG] RW.Nabla)) 0 := by
    rw [TauCeti.fittingIdeal_baseChange, RW.presentation.fittingIdeal_eq, Ideal.map_span, Set.image_singleton]; exact Ideal.subset_span rfl
  exact fittingIdeal_Bp_le_span_theta hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hm _
    (memFittingIdealZero_of_surjective hβ (memFittingIdealZero_of_mem_fittingIdeal hmem))

/-- **Dasgupta–Kakde Corollary 9.11** (`dk.txt L4225–4250`): combining the surjection
`R_Ψ^# ⊗_{ℤ_ℓ[G]⁻} ∇_ℓ⁻ ↠ B^p` (`exists_surj_nabla_to_Bp`), `fittingIdeal_Bp_le_span_theta`,
and the transpose duality `RW.transposeEquiv` yields `Fitt_{R_Ψ}(Sel_Σ^T(H)_{R_Ψ}) ⊆ (Θ^#)`. -/
theorem fittingIdeal_Sel_RΨ_le_span_theta
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (RW : RitterWeissDatum ℓ F H D Sram)
    (hm : (ℓ : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ m ∈
      Ideal.span {trivialZeroFreeTheta θ}) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
    ∀ x : RΨ,
      MemFittingIdealZero RΨ
        (RΨ ⊗[R] (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T)) x →
      x ∈ Ideal.span {trivialZeroFreeTheta θ} := by
  intro R RΨ x hx
  let Rm := ellMinusGroupRing F H ℓ; let ZG := MonoidAlgebra ℤ (H ≃ₐ[F] H)
  let σ := minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)
  have hσ_inv : ∀ y : Rm, σ.symm y = σ y := fun y ↦ by
    apply σ.injective; rw [RingEquiv.apply_symm_apply]; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction a using MonoidAlgebra.induction_linear with
    | zero => change Ideal.Quotient.mk _ 0 = σ (σ (Ideal.Quotient.mk _ 0)); rw [RingHom.map_zero, map_zero, map_zero]
    | add u v hu hv => rw [RingHom.map_add, σ.map_add, σ.map_add, ← hu, ← hv]
    | single g r =>
      have hmk : ∀ z, σ (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (groupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) z) := fun _ ↦ rfl
      rw [hmk, hmk, groupRingInvolution_single, groupRingInvolution_single, inv_inv]
  let : Algebra Rm R := (minusToChi D.hℓ_odd hG'_index χ hχ_odd).toAlgebra
  let : IsScalarTower ZG Rm R := IsScalarTower.of_algebraMap_eq fun a ↦ (minusToChi_algebraMap D.hℓ_odd hG'_index χ hχ_odd a).symm
  have : Module.Finite Rm (Rm ⊗[ZG] RW.Nabla) := RW.presentation.finite
  have : Module.Finite Rm (TauCeti.PresentationTranspose σ (Matrix.toLin' RW.presentation.rel)) :=
    (TauCeti.PresentationTranspose.quadraticPresentation σ RW.presentation).finite
  have : Module.Finite Rm (Rm ⊗[ZG] SelmerModule F H Sram D.T) := Module.Finite.equiv RW.transposeEquiv
  let e : R ⊗[Rm] (Rm ⊗[ZG] SelmerModule F H Sram D.T) ≃ₗ[R] R ⊗[ZG] SelmerModule F H Sram D.T :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange ZG Rm R R (SelmerModule F H Sram D.T)
  have : Module.Finite R (R ⊗[ZG] SelmerModule F H Sram D.T) := Module.Finite.equiv e
  have hFitt : TauCeti.fittingIdeal RΨ (RΨ ⊗[R] (R ⊗[ZG] SelmerModule F H Sram D.T)) 0 =
      Ideal.span {minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ RW.presentation.rel.det} := by
    rw [TauCeti.fittingIdeal_baseChange, ← TauCeti.fittingIdeal_congr e 0,
      TauCeti.fittingIdeal_baseChange, ← TauCeti.fittingIdeal_congr RW.transposeEquiv 0,
      TauCeti.PresentationTranspose.fittingIdeal_eq_of_quadraticPresentation σ RW.presentation,
      RW.presentation.fittingIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, Ideal.map_span, Set.image_singleton, hσ_inv]; rfl
  have hx' := mem_fittingIdeal_of_memFittingIdealZero hx; rw [hFitt] at hx'
  exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (det_nabla_mem_span_theta hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram RW hm))) hx'

end FittingCalculation

end Lib.BrumerStark.Ribet
