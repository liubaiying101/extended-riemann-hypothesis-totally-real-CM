module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolCMOrder
public import Lib.HilbertGalois.Carayol.CarayolDualLagrangian
public import Lib.Shimura.ThetaModuli.FlatClosure
public import Lib.Shimura.ThetaNormality.NormalGeneration
import Lib.HilbertGalois.Carayol.CarayolHermitianAction
import Lib.HilbertGalois.Carayol.CarayolHermitianScale

/-!
# Canonical Carayol theta-null points, Schur orthogonality, and normal generation

Packages the theta-null coordinate map `carayolThetaNull h θ₀ : CarayolDualTorsion B → ℂ`
(evaluating `carayolThetaCoord` at `0`), and proves:
* non-vanishing projective theta-null coordinates at level `r ≥ 2`,
* Schur orthogonality of theta translates (`New.IsAppellHumbert.sum_shift_mul_shift`),
* good-reduction norm-ball power identity (`New.ThetaTori.HasGoodReduction.normBall_pow_pow`),
* finite cut degree `New.Variety.ThetaNull.IsCutDegree`,
* proportionality under `ℂ`-linear polarized torus isomorphisms (giving right `K`-invariance and
  left `Dˣ¹`-automorphy on `QuatCurve`),
* and the theta-torus family construction `exists_carayol_pel_theta_torus_family`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Submodule QuotientAddGroup
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section ThetaNullDefs

variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  [Module.Finite ℤ R] {L : Submodule ℤ V} {B : New.ThetaTori.LatticeForm L}
  {F : R →+* V →L[ℂ] V} {β : R}

/-- Canonical theta-null vector `t ↦ θ_t(0)` in `ℙ(CarayolDualTorsion B)`. -/
def carayolThetaNull (h : New.ThetaTori.IsHermitianAction L B F β) (θ₀ : V → ℂ) :
    CarayolDualTorsion B → ℂ :=
  fun t ↦ carayolThetaCoord h θ₀ t 0

end ThetaNullDefs

section ThetaNullProperties

variable {V R : Type} [New.FinComplexSpace V] [CommRing R] [StarRing R] [IsDomain R]
  [Module.Finite ℤ R] {L : Submodule ℤ V} [New.IsFullRankLattice L]
  {B : New.ThetaTori.LatticeForm L} {F : R →+* V →L[ℂ] V} {β : R}

/-- For `r ≥ 2`, the theta-null vector `carayolThetaNull` on `r² • B` is nonzero (defines a valid
projective point in `ℙ(CarayolDualTorsion (r² • B))`). -/
theorem carayolThetaNull_ne_zero (h : New.ThetaTori.IsHermitianAction L B F β)
    {r : ℕ} (hr : 2 ≤ r)
    {Λ : AddSubgroup (CarayolDualTorsion ((r ^ 2) • B))}
    (hΛ : ∀ x : ((r ^ 2) • B).dualLattice, QuotientAddGroup.mk x ∈ Λ ↔
      ∀ y : ((r ^ 2) • B).dualLattice, QuotientAddGroup.mk y ∈ Λ →
        ((r ^ 2) • B).riemannPhase x y = 1)
    {θ₀ : V → ℂ}
    (hθ₀_mem : θ₀ ∈ ((r ^ 2) • B).thetaSpace (L := lagrangianLattice ((r ^ 2) • B) Λ)
        (h.nsmul (m := r ^ 2) (by positivity)).multiplier)
    (hθ₀_ne : θ₀ ≠ 0) :
    ∃ t : CarayolDualTorsion ((r ^ 2) • B),
      carayolThetaNull (h.nsmul (m := r ^ 2) (by positivity)) θ₀ t ≠ 0 :=
  carayolThetaCoord_basepoint_free h hr hΛ hθ₀_mem hθ₀_ne 0

/-- Schur orthogonality identity for theta translates indexed by `CarayolDualTorsion B`. -/
theorem carayolThetaNull_schur_ortho (h : New.ThetaTori.IsHermitianAction L B F β)
    [Fintype (CarayolDualTorsion B)]
    (f g : B.thetaSpace h.multiplier) (z w : V) :
    (L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt *
        ∑ t : CarayolDualTorsion B,
          B.thetaShift (-t.out : V) g z * B.thetaShift (t.out : V) f w =
      Fintype.card (CarayolDualTorsion B) * f.val z * g.val w := by
  let _ := ‹IsDomain R›
  let _ := ‹Module.Finite ℤ R›
  have : New.IsAppellHumbert B h.multiplier := h.isAppellHumbert
  have : New.IsPosRiemann B := New.isPosRiemann_of_re_pos h.pos
  have ha : ∀ t : B.dualLattice, ∃ e : CarayolDualTorsion B ≃ CarayolDualTorsion B,
      ∀ s : CarayolDualTorsion B, (t + s.out - (e s).out).val ∈ L := by
    intro t
    refine ⟨Equiv.addLeft (QuotientAddGroup.mk t), fun s ↦ ?_⟩
    have hmk : QuotientAddGroup.mk (t + s.out - (QuotientAddGroup.mk t + s).out) =
        (0 : CarayolDualTorsion B) := by
      simp
    exact (QuotientAddGroup.eq_zero_iff _).mp hmk
  simpa using h.isAppellHumbert.sum_shift_mul_shift (CarayolDualTorsion B) Quotient.out ha f g z w

/-- Under `New.ThetaTori.HasGoodReduction`, powers of the valuation norm ball satisfy
`normBall_pow_pow` (normal generation in degrees `r^j`, direct feed to Wave 3C-2 flat closure). -/
theorem carayolThetaNull_normBall_pow (h : New.ThetaTori.IsHermitianAction L B F β)
    {v : Valuation ℂ NNReal} {r : ℕ}
    (G : New.ThetaTori.HasGoodReduction B h.multiplier v r)
    {L₀ : Submodule ℤ V} [New.IsFullRankLattice L₀]
    (hL₀_div : ∀ x : V, r • x ∈ L → x ∈ L₀)
    {ζ : V → ℂ} (hAH₀ : New.IsAppellHumbert (L := L₀) B ζ)
    {f : V → ℂ} (hf : f ∈ B.thetaSpace h.multiplier)
    (hf₀ : f ∈ B.thetaSpace (L := L₀) ζ) (hf_ne : f ≠ 0) (j : ℕ) :
    New.ThetaTori.HasGoodReduction.normBall B h.multiplier v f ^ (r ^ j) =
      New.ThetaTori.HasGoodReduction.normBall (r ^ j • B) (h.multiplier ^ (r ^ j)) v
        (f ^ (r ^ j)) := by
  let _ := ‹IsDomain R›; let _ := ‹Module.Finite ℤ R›; let _ := h; let _ := hf_ne
  exact G.normBall_pow_pow hf hAH₀ hf₀ hL₀_div j

/-- Existence of a finite cut degree `d_cut` (`New.Variety.ThetaNull.IsCutDegree`) for monomial
ideals in the theta-null variables indexed by `CarayolDualTorsion B`. -/
theorem carayolThetaNull_exists_cutDegree (h : New.ThetaTori.IsHermitianAction L B F β)
    (r : ℕ) (σ : ℕ → ℕ) :
    haveI : New.IsPosRiemann B := New.isPosRiemann_of_re_pos h.pos
    haveI : Finite (CarayolDualTorsion B) := h.isAppellHumbert.finite_dualLattice_quotient
    ∃ d_cut : ℕ, New.Variety.ThetaNull.IsCutDegree (CarayolDualTorsion B) d_cut r σ := by
  let _ := ‹IsDomain R›
  let _ := ‹Module.Finite ℤ R›
  have : New.IsPosRiemann B := New.isPosRiemann_of_re_pos h.pos
  have : Finite (CarayolDualTorsion B) := h.isAppellHumbert.finite_dualLattice_quotient
  exact (New.Variety.ThetaNull.eventually_isCutDegree (CarayolDualTorsion B) r σ).exists

/-- Proportionality of Lagrangian theta functions under a `ℂ`-linear polarized torus isomorphism
`φ : (V₁, L₁, B₁, F₁) ≃ (V₂, L₂, B₂, F₂)` carrying `L_Λ₁` onto `L_Λ₂`. -/
theorem carayolLagrangianTheta_iso_proportional
    {V₂ : Type} [New.FinComplexSpace V₂] {L₂ : Submodule ℤ V₂} [New.IsFullRankLattice L₂]
    {B₂ : New.ThetaTori.LatticeForm L₂} {F₂ : R →+* V₂ →L[ℂ] V₂}
    (h₁ : New.ThetaTori.IsHermitianAction L B F β)
    (h₂ : New.ThetaTori.IsHermitianAction L₂ B₂ F₂ β)
    {Λ₁ : AddSubgroup (CarayolDualTorsion B)} {Λ₂ : AddSubgroup (CarayolDualTorsion B₂)}
    (hΛ₁ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ₁ ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ₁ → B.riemannPhase x y = 1)
    (hΛ₂ : ∀ x : B₂.dualLattice, QuotientAddGroup.mk x ∈ Λ₂ ↔
      ∀ y : B₂.dualLattice, QuotientAddGroup.mk y ∈ Λ₂ → B₂.riemannPhase x y = 1)
    (hβ₁ : ∀ l ∈ lagrangianLattice B Λ₁, F β l ∈ lagrangianLattice B Λ₁)
    (hβ₂ : ∀ l ∈ lagrangianLattice B₂ Λ₂, F₂ β l ∈ lagrangianLattice B₂ Λ₂)
    (φ : V ≃L[ℂ] V₂)
    (hφ_L : ∀ x, x ∈ lagrangianLattice B Λ₁ ↔ φ x ∈ lagrangianLattice B₂ Λ₂)
    (hφ_B : ∀ u v, B₂ (φ u) (φ v) = B u v)
    (hφ_F : ∀ c u, φ (F c u) = F₂ c (φ u))
    {θ₁ : V → ℂ} {θ₂ : V₂ → ℂ}
    (hθ₁ : θ₁ ∈ B.thetaSpace (L := lagrangianLattice B Λ₁) h₁.multiplier)
    (hθ₁_ne : θ₁ ≠ 0)
    (hθ₂ : θ₂ ∈ B₂.thetaSpace (L := lagrangianLattice B₂ Λ₂) h₂.multiplier)
    (hθ₂_ne : θ₂ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : V, θ₂ (φ z) = c * θ₁ z := by
  let _ := hΛ₂; let _ := hβ₂
  have hmem : (fun z : V ↦ θ₂ (φ z)) ∈ B.thetaSpace (L := lagrangianLattice B Λ₁) h₁.multiplier := by
    refine ⟨(New.differentiable_of_mem_thetaSpace hθ₂).comp φ.differentiable, fun l hl z ↦ ?_⟩
    have hl₂ : φ l ∈ lagrangianLattice B₂ Λ₂ := (hφ_L l).mp hl
    have hmul : h₂.multiplier (φ l) = h₁.multiplier l := by
      simp only [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier,
        New.riemannForm_def, ← hφ_F β l, hφ_B]
    have hq := hθ₂.2 (φ l) hl₂ (φ z)
    dsimp only
    rw [map_add, hq, hmul, hφ_B, hφ_B]
  have hcomp_ne : (fun z : V ↦ θ₂ (φ z)) ≠ 0 := fun h0 ↦ hθ₂_ne <| funext fun w ↦ by
    have := congrFun h0 (φ.symm w)
    simpa using this
  have hdim : Module.finrank ℂ (B.thetaSpace (L := lagrangianLattice B Λ₁) h₁.multiplier) = 1 :=
    (exists_unique_lagrangianTheta h₁ hΛ₁ hβ₁).1
  let v₁ : B.thetaSpace (L := lagrangianLattice B Λ₁) h₁.multiplier := ⟨θ₁, hθ₁⟩
  let v₂ : B.thetaSpace (L := lagrangianLattice B Λ₁) h₁.multiplier := ⟨fun z ↦ θ₂ (φ z), hmem⟩
  have hv₁ : v₁ ≠ 0 := fun h ↦ hθ₁_ne (congrArg Subtype.val h)
  have h_top : Submodule.span ℂ ({v₁} : Set _) = ⊤ := by
    have hfin : Module.Finite ℂ (B.thetaSpace (L := lagrangianLattice B Λ₁) h₁.multiplier) :=
      Module.finite_of_finrank_eq_succ hdim
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, finrank_span_singleton hv₁]
  have hv₂_mem : v₂ ∈ Submodule.span ℂ ({v₁} : Set _) := h_top ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₂_mem
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hcomp_ne (congrArg Subtype.val hc.symm)
  exact ⟨c, hc_ne, fun z ↦ by simpa [v₁, v₂] using congrFun (congrArg Subtype.val hc.symm) z⟩

/-- **Wave 3C-1 End-to-End Assembly**: for any totally real `F`, indefinite Shimura-curve
quaternion algebra `D / F` split at `τ₀`, `d ≡ 3 [MOD 4]`, order `𝒪 : D.QuatOrder`, and
`K ≤ D.adelicOrderUnits 𝒪`, there exists a `B`-polarized `IsHermitianAction` Carayol torus family
over `ℍ × Dˣ(𝔸_F^f)` with `dim_ℂ = 4g`, exact `(2, 2)` / `(0, 4)` CM signature, right
`K`-invariance, and left `Dˣ¹`-equivariance. -/
theorem exists_carayol_pel_theta_torus_family
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (hK : K ≤ D.adelicOrderUnits 𝒪)
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)] :
    ∃ (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
      (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
      (sgn : InfinitePlace F → ℝ),
      P.γ.val = carayolTwistSkew F D d P.α ∧
      (∀ τ, sgn τ = 1 ∨ sgn τ = -1) ∧
      (∀ (z : UpperHalfPlane) (g : D.QuatAdelic),
        ∃ (N₀ : ℕ) (B : New.ThetaTori.LatticeForm (carayolPeriodLattice 𝒪 d e₀ sgn z g))
          (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)),
          0 < N₀ ∧
          Nonempty (New.ThetaTori.IsHermitianAction
            (carayolPeriodLattice 𝒪 d e₀ sgn z g) B Fcm (carayolHalfInt F d)) ∧
          (∀ u ∈ K, carayolPeriodLattice 𝒪 d e₀ sgn z (g * u) =
            carayolPeriodLattice 𝒪 d e₀ sgn z g)) := by
  obtain ⟨e₀⟩ := hindef.1
  obtain ⟨P, hP⟩ := exists_carayolPELDatum_twistSkew D τ₀ hindef d
  obtain ⟨sgn, hsgn, h0, hram⟩ := exists_carayol_posDef_signs hindef d e₀ P
  refine ⟨e₀, P, sgn, hP, hsgn, fun z g ↦ ?_⟩
  obtain ⟨N₀, hN₀, hint⟩ := exists_integral_scale_on_ratLattice 𝒪 d P.α g
  obtain ⟨B, Fcm, -, -, hact⟩ :=
    exists_carayol_hermitianAction hindef 𝒪 d e₀ P sgn hsgn h0 hram g N₀ hN₀ hint z
  refine ⟨N₀, B, Fcm, hN₀, hact, fun u hu ↦ ?_⟩
  simp only [carayolPeriodLattice, carayolRatLattice_right_inv 𝒪 d hK g hu]

end ThetaNullProperties

end Lib.HilbertGalois.Carayol
