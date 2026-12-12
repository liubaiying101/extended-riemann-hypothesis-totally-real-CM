module

public import Lib.HilbertGalois.Carayol.CarayolCMOrder
public import Lib.HilbertGalois.Carayol.CarayolRiemannBase
public import Lib.HilbertGalois.Carayol.CarayolThetaClosure
public import Lib.Shimura.GoodReduction.TorsionSizes
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Complex fibre cut-outness at the trivial valuation

Applies `carayol_theta_isCutOut_reduction` at the trivial valuation `(1 : Valuation ℂ NNReal)` to
prove `New.Variety.ThetaNull.IsCutOutAt r i_cut σ P (η n) (Set.range (C.fiberCoords n))` for every
complex point `η n` of the Carayol base closure.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ComplexCutOut

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma thetaNorm_one_eq_one {V : Type} [New.FinComplexSpace V] {L : Submodule ℤ V}
    [New.IsFullRankLattice L] (B : New.ThetaTori.LatticeForm L) {f : V → ℂ}
    (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) : B.thetaNorm 1 f = 1 := by
  by_contra h_nm
  have h_not_greatest : ¬IsGreatest (Set.range (B.sizeAt 1 f)) 1 := mt IsGreatest.csSup_eq h_nm
  have h_torsion_zero : ∀ w : New.ThetaTori.torsionPoints L, f w = 0 := fun w ↦ by
    by_contra hw
    exact h_not_greatest
      ⟨⟨w, by
          simp only [New.ThetaTori.LatticeForm.sizeAt, New.thetaShift_apply, zero_add]
          exact Valuation.one_apply_of_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hw)⟩,
        by
          rintro _ ⟨x, rfl⟩
          simp only [New.ThetaTori.LatticeForm.sizeAt, New.thetaShift_apply]
          exact Valuation.one_apply_le_one _⟩
  exact hf_ne (New.ThetaTori.eq_zero_of_torsionPoints hf.continuous h_torsion_zero)

/-- Every `IsHermitianAction` on a full-rank lattice has `HasGoodReduction` at the trivial
valuation `(1 : Valuation ℂ NNReal)` for every `r > 1`. -/
theorem carayol_hasGoodReduction_one {V R : Type} [New.FinComplexSpace V] [CommRing R]
    [StarRing R] [IsDomain R] [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L} {Fm : R →+* V →L[ℂ] V} {β : R}
    (h : New.ThetaTori.IsHermitianAction L B Fm β) {r : ℕ} (hr : 1 < r) :
    New.ThetaTori.HasGoodReduction B h.multiplier (1 : Valuation ℂ NNReal) r := by
  have h_ample : New.ThetaTori.IsAmpleType B h.multiplier := h.isAmpleType
  have := h_ample.isPosRiemann
  have h_dual : ∃ N : ℕ, (1 : Valuation ℂ NNReal) (N : ℂ) = 1 ∧
      ∀ a ∈ B.dualLattice, N • a ∈ L := by
    obtain ⟨N, hN, hN_kills⟩ := h.isAppellHumbert.exists_nsmul_mem_of_mem_dualLattice
    exact ⟨N, by simp [hN], hN_kills⟩
  refine ⟨h_ample, h_dual, by simp [show r ≠ 0 by omega], hr, ?_⟩
  rintro B₁ B₂ _ _ @⟨_, f, -, hf, -⟩ @⟨_, f', -, hf', -⟩
  rw [← New.ThetaTori.sizeAt_mul]
  change (B₁ + B₂).thetaNorm 1 (f * f') = B₁.thetaNorm 1 f * B₂.thetaNorm 1 f'
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hf'0 : f' = 0
  · simp [hf'0]
  have h_prod_ne : f * f' ≠ 0 := fun h_prod ↦
    hf'0 (New.ThetaTori.eq_zero_of_differentiable_of_mul_eq_zero hf hf' h_prod hf0)
  rw [thetaNorm_one_eq_one (B₁ + B₂) (hf.mul hf') h_prod_ne,
    thetaNorm_one_eq_one B₁ hf hf0, thetaNorm_one_eq_one B₂ hf' hf'0, mul_one]

/-- Transport of `IsCutOut` across a bijection `eT : J₁ ≃ J₂` of theta coordinate indices. -/
theorem isCutOut_equiv_reindex {J₁ J₂ I k : Type} [Field k] {r i : ℕ} {σ : ℕ → ℕ}
    (eT : J₁ ≃ J₂) {Z₁ : Set (J₁ → k)} {p₁ : I → J₁ → k}
    (hcut : ∀ c₁ : J₁, New.Variety.ThetaNull.IsCutOut r i σ c₁ p₁
      (⨅ w ∈ {w ∈ Z₁ | w c₁ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₁))) :
    let Z₂ : Set (J₂ → k) := (fun w j₂ ↦ w (eT.symm j₂)) '' Z₁
    ∀ c₂ : J₂, New.Variety.ThetaNull.IsCutOut r i σ c₂ (fun a j₂ ↦ p₁ a (eT.symm j₂))
      (⨅ w ∈ {w ∈ Z₂ | w c₂ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₂)) := by
  intro Z₂ c₂
  let c₁ : J₁ := eT.symm c₂
  let I₁ : Ideal (MvPolynomial J₁ k) :=
    ⨅ w ∈ {w ∈ Z₁ | w c₁ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₁)
  let I₂ : Ideal (MvPolynomial J₂ k) :=
    ⨅ w ∈ {w ∈ Z₂ | w c₂ ≠ 0}, RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c₂)
  let e : MvPolynomial J₁ k ≃ₐ[k] MvPolynomial J₂ k := MvPolynomial.renameEquiv k eT
  have he_eval (g : MvPolynomial J₁ k) (w : J₁ → k) :
      MvPolynomial.eval (fun j₂ ↦ w (eT.symm j₂) / w c₁) (e g) =
        MvPolynomial.eval (fun j₁ ↦ w j₁ / w c₁) g := by
    simp [e, MvPolynomial.eval_rename, Function.comp_def]
  have he_mem (g : MvPolynomial J₁ k) : e g ∈ I₂ ↔ g ∈ I₁ := by
    simp only [I₂, I₁, Ideal.mem_iInf, RingHom.mem_ker, Set.mem_ofPred_eq, Z₂, Set.mem_image]
    constructor
    · intro h w ⟨hw, hwc⟩
      exact (he_eval g w).symm.trans (h _ ⟨⟨w, hw, rfl⟩, by simpa [c₁] using hwc⟩)
    · rintro h w₂ ⟨⟨w, hw, rfl⟩, hwc⟩
      exact (he_eval g w).trans (h w ⟨hw, by simpa [c₁] using hwc⟩)
  have h_map : (I₁.restrictScalars k).map e.toLinearEquiv.toLinearMap = I₂.restrictScalars k := by
    ext f
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearEquiv.coe_coe,
      AlgEquiv.toLinearEquiv_apply]
    exact ⟨fun ⟨g, hg, hgf⟩ ↦ hgf ▸ (he_mem g).mpr hg,
      fun hf ↦ ⟨e.symm f, (he_mem (e.symm f)).mp (by simpa using hf), e.apply_symm_apply f⟩⟩
  let q : (MvPolynomial J₁ k ⧸ I₁) ≃ₗ[k] (MvPolynomial J₂ k ⧸ I₂) :=
    Submodule.Quotient.equiv (I₁.restrictScalars k) (I₂.restrictScalars k) e.toLinearEquiv h_map
  have h_hom (d : ℕ) : (MvPolynomial.homogeneousSubmodule J₁ k d).map e.toLinearMap =
      MvPolynomial.homogeneousSubmodule J₂ k d := by
    ext f
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [MvPolynomial.mem_homogeneousSubmodule] at hg ⊢
      simpa [e] using (hg.rename_isHomogeneous : (MvPolynomial.rename eT g).IsHomogeneous d)
    · intro hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      rw [MvPolynomial.mem_homogeneousSubmodule] at hf ⊢
      simpa [e] using (hf.rename_isHomogeneous : (MvPolynomial.rename eT.symm f).IsHomogeneous d)
  refine ⟨?_, fun j ↦ ?_, fun j hj f hf ↦ ?_⟩
  · have hx : e (MvPolynomial.X c₁ - 1) = MvPolynomial.X c₂ - 1 := by
      simp [e, c₁]
    exact hx ▸ (he_mem _).mpr (hcut c₁).X_sub_one_mem
  · have hq_apply (g : MvPolynomial J₁ k) :
        q ((Ideal.Quotient.mkₐ k I₁).toLinearMap g) = (Ideal.Quotient.mkₐ k I₂).toLinearMap (e g) :=
      rfl
    have hq_map : (New.Variety.ThetaNull.imageMod I₁
        (MvPolynomial.homogeneousSubmodule J₁ k (r ^ j))).map q.toLinearMap =
        New.Variety.ThetaNull.imageMod I₂ (MvPolynomial.homogeneousSubmodule J₂ k (r ^ j)) := by
      ext y
      simp only [Submodule.mem_map, New.Variety.ThetaNull.imageMod, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨e g, h_hom (r ^ j) ▸ ⟨g, hg, rfl⟩, (hq_apply g).symm⟩
      · rintro ⟨f, hf, rfl⟩
        have hf' : f ∈ (MvPolynomial.homogeneousSubmodule J₁ k (r ^ j)).map e.toLinearMap :=
          (h_hom (r ^ j)).symm ▸ hf
        obtain ⟨g, hg, rfl⟩ := hf'
        exact ⟨(Ideal.Quotient.mkₐ k I₁).toLinearMap g, ⟨g, hg, rfl⟩, hq_apply g⟩
    rw [← hq_map, LinearEquiv.finrank_map_eq, (hcut c₁).rank j]
  · have hf₁ : e.symm f ∈ MvPolynomial.homogeneousSubmodule J₁ k (r ^ j) := by
      rw [MvPolynomial.mem_homogeneousSubmodule] at hf ⊢
      simpa [e] using (hf.rename_isHomogeneous : (MvPolynomial.rename eT.symm f).IsHomogeneous (r ^ j))
    have hf_mem : f ∈ I₂ ↔ e.symm f ∈ I₁ := by
      simpa using (he_mem (e.symm f))
    rw [hf_mem, (hcut c₁).mem_iff_vanish j hj (e.symm f) hf₁]
    refine forall_congr' fun a ↦ ?_
    simp [e, MvPolynomial.eval_rename, Function.comp_def]

/-- **Concrete `P2` Producer (`hfib`)**: if the linear systems `P : C.I → LineBundle M C.J` have
`C.levelCoords n a` as homogeneous coordinates at `η n`, then `P` cuts out
`Set.range (C.fiberCoords n)` at `η n` (`IsCutOutAt r i_cut σ P (η n) (Set.range (C.fiberCoords n))`). -/
theorem carayol_isCutOutAt_complex {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {C : CarayolComplexPointData F d R} {M : Scheme} {P : C.I → New.LineBundle M C.J}
    {r i_cut : ℕ} {σ : ℕ → ℕ} (hr : 1 < r) {n : C.κ} {ηn : Spec (CommRingCat.of ℂ) ⟶ M}
    (hcoords : ∀ a : C.I, (P a).IsHomogeneousCoords ηn (C.levelCoords n a))
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L}
    {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    (hodd : Odd (Nat.card (CarayolDualTorsion B)))
    (eT : CarayolDualTorsion B ≃ C.J)
    {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    (hL₀ : carayolRTorsionLattice L r ≤ lagrangianLattice B Λ)
    {θ₀ : carayolTangentSpace F → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ)
      (carayolRescaledAction hact hodd).multiplier)
    (hθ₀_ne : θ₀ ≠ 0) {pt : C.I → carayolTangentSpace F}
    (hpt : ∀ j ≤ i_cut, ∀ x : carayolTangentSpace F, r ^ j • x ∈ B.dualLattice →
      ∃ a : C.I, pt a - x ∈ L)
    (hσ : ∀ j : ℕ, Module.finrank ℂ ((r ^ j • B).thetaSpace
        ((carayolRescaledAction hact hodd).multiplier ^ r ^ j)) = σ j)
    (hfib : ∀ (v : carayolTangentSpace F) (t : C.J),
      C.fiberCoords n v t = carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) v)
    (hlev : ∀ (a : C.I) (t : C.J), C.levelCoords n a t = C.fiberCoords n (pt a) t) :
    New.Variety.ThetaNull.IsCutOutAt r i_cut σ P ηn (Set.range (C.fiberCoords n)) := by
  let : Fintype (CarayolDualTorsion B) := Fintype.ofEquiv C.J eT.symm
  let h₁ := carayolRescaledAction hact hodd
  let v : Valuation ℂ NNReal := 1
  have hv_le (z : ℂ) : z ∈ v.valuationSubring := show (1 : Valuation ℂ NNReal) z ≤ 1 from
    Valuation.one_apply_le_one z
  have hG : New.ThetaTori.HasGoodReduction B h₁.multiplier v r :=
    carayol_hasGoodReduction_one h₁ hr
  let φ : v.valuationSubring →+* ℂ := v.valuationSubring.subtype
  have hφ : Function.Surjective φ := fun z ↦ ⟨⟨z, hv_le z⟩, rfl⟩
  have h_mem (t : CarayolDualTorsion B) : carayolThetaCoord h₁ θ₀ t ∈ B.thetaSpace h₁.multiplier :=
    (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀ hθ₀_ne).1 t
  have h_ne (t : CarayolDualTorsion B) : carayolThetaCoord h₁ θ₀ t ≠ 0 := fun h0 ↦ hθ₀_ne <| by
    simp only [carayolThetaCoord, New.ThetaTori.IsHermitianAction.normShift,
      New.ThetaTori.normalizedShift, LinearMap.smul_apply] at h0
    have h1 := congrArg (B.thetaShift (-t.out)) h0
    rw [map_smul, map_zero, show B.thetaShift (-t.out) (B.thetaShift t.out θ₀) = θ₀ from by
      simpa using h₁.isAppellHumbert.thetaShift_thetaShift (-t.out) t.out (f := θ₀)] at h1
    exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero (Complex.exp_ne_zero _))
  let q (z : carayolTangentSpace F) (t : CarayolDualTorsion B) : v.valuationSubring :=
    ⟨carayolThetaCoord h₁ θ₀ t z, hv_le _⟩
  let p (a : C.I) (t : CarayolDualTorsion B) : v.valuationSubring :=
    ⟨carayolThetaCoord h₁ θ₀ t (pt a), hv_le _⟩
  have hq_coords (z : carayolTangentSpace F) :
      New.ThetaTori.IsIntegralCoords (fun t ↦ carayolThetaCoord h₁ θ₀ t z) (q z) := by
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp (C.fiberCoords_ne n z)
    refine ⟨1, fun _ ↦ by simp [q], eT.symm t₀, ?_⟩
    simpa [v, q, ← hfib] using ht₀
  have hp_coords (a : C.I) :
      New.ThetaTori.IsIntegralCoords (fun t ↦ carayolThetaCoord h₁ θ₀ t (pt a)) (p a) := by
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp (C.levelCoords_ne n a)
    refine ⟨1, fun _ ↦ by simp [p], eT.symm t₀, ?_⟩
    simpa [v, p, ← hfib, ← hlev] using ht₀
  obtain ⟨hL_le, hΛ_full, hΛ_self⟩ := lagrangianLattice_isFullRank_and_selfDual hact hΛ
  have h_stab : ∀ u ∈ lagrangianLattice B Λ,
      Fcm (carayolRescaledBeta B (carayolHalfInt F d)) u ∈ lagrangianLattice B Λ := by
    intro u hu
    have hu_dual : u ∈ B.dualLattice := fun l hl ↦ (hΛ_self.ge hu) l (hL_le hl)
    have h_card : Nat.card (CarayolDualTorsion B) • u ∈ L := by
      have h0 : (Nat.card (CarayolDualTorsion B) •
          QuotientAddGroup.mk ⟨u, hu_dual⟩ : CarayolDualTorsion B) = 0 := by
        rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
      rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    have h_eq : Fcm (carayolRescaledBeta B (carayolHalfInt F d)) u =
        Fcm (carayolHalfInt F d) (Nat.card (CarayolDualTorsion B) • u) -
          (Nat.card (CarayolDualTorsion B) / 2) • u := by
      rw [carayolRescaledBeta, map_sub, map_nsmul, map_natCast]
      simp only [sub_apply, smul_apply, map_nsmul, sub_right_inj]
      rw [← Nat.smul_one_eq_cast, smul_apply, one_apply_eq_self]
    rw [h_eq]
    exact Submodule.sub_mem _ (hL_le (hact.map_mem _ _ h_card)) (nsmul_mem hu _)
  have hAH_lag : New.IsAppellHumbert (L := lagrangianLattice B Λ) B h₁.multiplier :=
    New.ThetaTori.isAppellHumbert_canonicalMultiplier h₁.riemannForm_apply_beta_eq_sub
      (fun x y ↦ by rw [hact.conj_symm x y, Complex.conj_re])
      fun u hu w hw ↦ (hΛ_self.ge (h_stab u hu)) w hw
  have h_cut_T (c : CarayolDualTorsion B) :
      New.Variety.ThetaNull.IsCutOut r i_cut σ c
        (fun a t ↦ carayolThetaCoord h₁ θ₀ t (pt a))
        (⨅ w ∈ {w ∈ Set.range (fun z t ↦ carayolThetaCoord h₁ θ₀ t z) | w c ≠ 0},
          RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c)) := by
    let J : Ideal (MvPolynomial (CarayolDualTorsion B) ℂ) :=
      ⨅ w ∈ {w ∈ Set.range (fun z t ↦ carayolThetaCoord h₁ θ₀ t z) | w c ≠ 0},
        RingHom.ker (MvPolynomial.eval fun t ↦ w t / w c)
    have h_ball (j : ℕ) :
        ((MvPolynomial.aeval (carayolThetaCoord h₁ θ₀)).toLinearMap.domRestrict
          (MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B)
            v.valuationSubring (r ^ j))).range =
          New.ThetaTori.HasGoodReduction.normBall (r ^ j • B) (h₁.multiplier ^ r ^ j) v
            (carayolThetaCoord h₁ θ₀ c ^ r ^ j) := by
      rw [LinearMap.range_domRestrict, New.ThetaTori.map_homogeneousSubmodule_eq_formSpan]
      have h_norm_one : B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) = 1 :=
        thetaNorm_one_eq_one B (New.differentiable_of_mem_thetaSpace (h_mem c)) (h_ne c)
      have h_span_eq : Submodule.span v.valuationSubring (Set.range (carayolThetaCoord h₁ θ₀)) =
          (B.thetaSpace h₁.multiplier).restrictScalars v.valuationSubring := by
        rw [← (carayolThetaCoord_mem_and_span h₁ hΛ hθ₀ hθ₀_ne).2]
        ext f
        constructor
        · intro hf
          induction hf using Submodule.span_induction with
          | mem x hx => exact Submodule.subset_span hx
          | zero => exact Submodule.zero_mem _
          | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
          | smul a x _ hx => exact Submodule.smul_mem _ (a : ℂ) hx
        · intro hf
          induction hf using Submodule.span_induction with
          | mem x hx => exact Submodule.subset_span hx
          | zero => exact Submodule.zero_mem _
          | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
          | smul a x _ hx =>
            exact Submodule.smul_mem _ (⟨a, hv_le a⟩ : v.valuationSubring) hx
      have h_span : Submodule.span v.valuationSubring (Set.range (carayolThetaCoord h₁ θ₀)) =
          New.ThetaTori.HasGoodReduction.normBall B h₁.multiplier v
            (carayolThetaCoord h₁ θ₀ c) := by
        rw [h_span_eq]
        ext f
        have h_le1 : B.thetaNorm v f ≤ 1 := ciSup_le fun _ ↦ hv_le _
        simp [hG.mem_normBall, h_norm_one, h_le1]
      rw [New.ThetaTori.formSpan, h_span]
      exact hG.normBall_pow_pow (h_mem c) (hAH_lag.mul_riemannPhase (c.out : _) B)
        (Submodule.smul_mem _ _ (hAH_lag.thetaShift_mem hθ₀ c.out)) (fun _ hu ↦ hL₀ hu) j
    have h_small_eval (j : ℕ) {J₀ : Type} {a : J₀ → carayolTangentSpace F}
        {p₀ : J₀ → CarayolDualTorsion B → v.valuationSubring}
        (ha : ∀ u : (r ^ j • B).dualLattice, ∃ b : J₀, a b - u ∈ L)
        (hp₀ : ∀ b : J₀, New.ThetaTori.IsIntegralCoords
          (fun t ↦ carayolThetaCoord h₁ θ₀ t (a b)) (p₀ b))
        (f : MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B)
          v.valuationSubring (r ^ j)) :
        (r ^ j • B).thetaNorm v (MvPolynomial.aeval (carayolThetaCoord h₁ θ₀) f.val) <
            B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ j ↔
          ∀ b : J₀, (f.val.map φ).eval (φ ∘ p₀ b) = 0 := by
      have h_max (y : v.valuationSubring) : φ y = 0 ↔ v y < 1 := by
        simp [← v.mem_maximalIdeal_iff, ← IsLocalRing.ker_eq_maximalIdeal φ hφ]
      have h_aff (b : J₀) : New.ThetaTori.IsIntegralCoords
          (fun g : MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B)
              v.valuationSubring (r ^ j) ↦
            MvPolynomial.aeval (carayolThetaCoord h₁ θ₀) g.val (a b))
          fun g ↦ g.val.eval (p₀ b) := by
        obtain ⟨s₀, hs₀, t₀, ht₀⟩ := hp₀ b
        refine ⟨s₀ ^ r ^ j, fun g ↦ ?_, ⟨_, MvPolynomial.isHomogeneous_X_pow t₀ _⟩,
          by simp [ht₀]⟩
        simpa [MvPolynomial.eval_eq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, hs₀,
          div_eq_inv_mul] using g.property.eval₂_const_mul (algebraMap ..) _ s₀⁻¹
      simpa [New.ThetaTori.thetaNorm_pow, ← h_max, MvPolynomial.map_eval] using
        (hG.pow j).thetaNorm_lt_iff_coords (New.thetaSpace.pow (h_mem c) _)
          (pow_ne_zero _ (h_ne c)) (h_ball j) ha h_aff f
    have h_small_J (j : ℕ) (f : MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B)
        v.valuationSubring (r ^ j)) :
        (r ^ j • B).thetaNorm v (MvPolynomial.aeval (carayolThetaCoord h₁ θ₀) f.val) <
            B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ j ↔
          f.val.map φ ∈ J := by
      obtain ⟨e, he_pos, h_deg⟩ := lt_iff_exists_add.mp (Nat.pow_lt_pow_succ (n := j) hG.one_lt)
      let f' : MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B)
          v.valuationSubring (r ^ (j + 1)) :=
        ⟨f.val * MvPolynomial.X c ^ e, by
          simpa [h_deg] using f.property.mul (MvPolynomial.isHomogeneous_X_pow c e)⟩
      have h_mul : (r ^ (j + 1) • B).thetaNorm v
          (MvPolynomial.aeval (carayolThetaCoord h₁ θ₀) f'.val) =
          (r ^ j • B).thetaNorm v (MvPolynomial.aeval (carayolThetaCoord h₁ θ₀) f.val) *
            B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ e := by
        rw [show f'.val = f.val * MvPolynomial.X c ^ e from rfl, map_mul, map_pow,
          MvPolynomial.aeval_X, h_deg, add_smul, ← New.ThetaTori.thetaNorm_pow,
          New.ThetaTori.LatticeForm.thetaNorm, New.ThetaTori.sizeAt_mul]
        exact hG.hasMultiplicativeNorm
          (.of_mem_thetaSpace (hG.pow j).toIsAmpleType (Submodule.mem_inf.mp ((h_ball j).le ⟨f, rfl⟩)).1)
          (.of_mem_thetaSpace (hG.nsmul he_pos.ne') (New.thetaSpace.pow (h_mem c) e))
      rw [show (r ^ j • B).thetaNorm v (MvPolynomial.aeval (carayolThetaCoord h₁ θ₀) f.val) <
            B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ j ↔
          (r ^ (j + 1) • B).thetaNorm v (MvPolynomial.aeval (carayolThetaCoord h₁ θ₀) f'.val) <
            B.thetaNorm v (carayolThetaCoord h₁ θ₀ c) ^ r ^ (j + 1) by
          simp_rw [h_mul, h_deg, pow_add,
            mul_lt_mul_iff_left₀ (pow_pos (hG.thetaNorm_pos (h_mem c) (h_ne c)) e)],
        h_small_eval (j + 1) (fun u ↦ ⟨(u : carayolTangentSpace F), by simp⟩) hq_coords f']
      simp +contextual [J, f', he_pos.ne', or_iff_not_imp_right, f.property.eval₂_const_mul,
        div_eq_inv_mul, φ, q, Function.comp_def]
    refine ⟨by simp +contextual, fun j ↦ ?_, fun j hj f₀ hf₀ ↦ ?_⟩
    · rw [← hσ j]
      let red : MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B)
            v.valuationSubring (r ^ j) →ₛₗ[φ] MvPolynomial (CarayolDualTorsion B) ℂ ⧸ J :=
        { toFun g := Ideal.Quotient.mk J (g.val.map φ)
          map_add' := by simp
          map_smul' c' g := by
            simp [Algebra.smul_def, show algebraMap ℂ (MvPolynomial (CarayolDualTorsion B) ℂ ⧸ J)
              (φ c') = Ideal.Quotient.mk J (MvPolynomial.C (φ c')) from rfl] }
      have h_surj (d : ℕ) : Function.Surjective fun g : MvPolynomial.homogeneousSubmodule
          (CarayolDualTorsion B) v.valuationSubring d ↦
          (⟨g.val.map φ, g.property.map φ⟩ :
            MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B) ℂ d) := by
        rintro ⟨g, hg⟩
        obtain ⟨f, hf⟩ := MvPolynomial.map_surjective φ hφ g
        exact ⟨⟨MvPolynomial.homogeneousComponent d f, MvPolynomial.homogeneousComponent_mem _ _⟩,
          Subtype.ext (by
            simpa [MvPolynomial.map_homogeneousComponent, hf] using
              MvPolynomial.homogeneousComponent_eq_self hg)⟩
      rw [show New.Variety.ThetaNull.imageMod J
          (MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B) ℂ (r ^ j)) =
          Submodule.span ℂ (Set.range red) by
        rw [← (New.Variety.ThetaNull.imageMod ..).span_eq, Submodule.map_coe, Set.image_eq_range,
          ← (h_surj (r ^ j)).range_comp]
        rfl]
      exact (hG.pow j).finrank_reduction_eq (New.thetaSpace.pow (h_mem c) _)
        (pow_ne_zero _ (h_ne c)) (h_ball j) hφ fun g ↦ by
          rw [New.ThetaTori.thetaNorm_pow]
          exact Ideal.Quotient.eq_zero_iff_mem.trans (h_small_J j g).symm
    · obtain ⟨f_raw, hf_raw⟩ := MvPolynomial.map_surjective φ hφ f₀
      let f : MvPolynomial.homogeneousSubmodule (CarayolDualTorsion B)
          v.valuationSubring (r ^ j) :=
        ⟨MvPolynomial.homogeneousComponent (r ^ j) f_raw,
          MvPolynomial.homogeneousComponent_mem _ _⟩
      have hf_eq : f.val.map φ = f₀ := by
        simpa [f, MvPolynomial.map_homogeneousComponent, hf_raw] using
          MvPolynomial.homogeneousComponent_eq_self hf₀
      rw [← hf_eq, ← h_small_J j f,
        h_small_eval j (fun u ↦ hpt j hj u.1 (New.ThetaTori.mem_dualLattice_nsmul.mp u.2))
          hp_coords f]
      rfl
  have h_reindex := isCutOut_equiv_reindex eT h_cut_T
  have hZ_eq : ((fun w j₂ ↦ w (eT.symm j₂)) ''
      Set.range (fun z t ↦ carayolThetaCoord h₁ θ₀ t z)) = Set.range (C.fiberCoords n) := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, funext fun t ↦ hfib z t⟩
    · rintro ⟨z, rfl⟩
      exact ⟨fun t ↦ carayolThetaCoord h₁ θ₀ t z, ⟨z, rfl⟩, funext fun t ↦ (hfib z t).symm⟩
  have hp_eq : (fun a j₂ ↦ carayolThetaCoord h₁ θ₀ (eT.symm j₂) (pt a)) = C.levelCoords n := by
    ext a j₂
    rw [← hfib, ← hlev]
  rw [hZ_eq, hp_eq] at h_reindex
  intro l hl c
  have h_cut := h_reindex c
  refine ⟨h_cut.X_sub_one_mem, h_cut.rank, fun j hj f hf ↦ ?_⟩
  rw [h_cut.mem_iff_vanish j hj f hf]
  refine forall_congr' fun a ↦ ?_
  have hu : IsUnit (C.levelCoords n a (l a)) :=
    ((hcoords a).landsIn_iff_isUnit (l a)).mp (hl a)
  have h_trans : (fun k ↦ (P a).transition (l a) k (CommRingCat.of ℂ) ηn) =
      fun k ↦ (C.levelCoords n a (l a))⁻¹ * C.levelCoords n a k := by
    ext k
    rw [(hcoords a).transition_eq_mul_inverse hu k, Ring.inverse_eq_inv', mul_comm]
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf
  rw [h_trans, show MvPolynomial.eval (fun k ↦ (C.levelCoords n a (l a))⁻¹ * C.levelCoords n a k) f =
      (C.levelCoords n a (l a))⁻¹ ^ (r ^ j) * MvPolynomial.eval (C.levelCoords n a) f from
    hf.eval₂_const_mul ..]
  simp [hu.ne_zero]

end ComplexCutOut

end Lib.HilbertGalois.Carayol
