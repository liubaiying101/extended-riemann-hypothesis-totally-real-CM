module

public import Lib.HilbertGalois.Carayol.CarayolWoodsHoleTrace
import Lib.HilbertGalois.Carayol.CarayolRightCoincidence

/-!
# `ε`-Twisted Woods Hole Fiber-Coincidence and Realization Packages

Generalizes `CarayolEllipticOrbitDatum`, `CarayolFiberCoincidencePkg`, and
`CarayolWoodsHoleRealization` to allow an `j`-dependent CM scaling factor `ε j : 𝓞 E`
on the Kuga–Sato multiplier `α`, matching `CarayolJumpEpsSeparation`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial Finset CategoryTheory AlgebraicGeometry ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section EpsPkg

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Elliptic orbit datum with an `j`-dependent CM scaling factor `ε j : 𝓞 E` for `G'`-correspondences. -/
structure CarayolEllipticOrbitDatumE (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    extends CarayolEllipticOrbitDatum F d w where
  ε : J → 𝓞 (cmCompositum F d)

/-- `ε`-twisted top-weight (`h = w.k τ₀ - 1`) Cauchy elliptic sum of an orbit datum at index `b`. -/
def CarayolEllipticOrbitDatumE.ellipticSumTopE {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatumE F d w)
    (b : {τ : InfinitePlace F // τ ≠ E_dat.τ₀} → ℕ) : ℂ :=
  ∑ j ∈ E_dat.J₀, E_dat.c_pt j *
    (∏ τ : InfinitePlace F, cmEmbAt F d τ (E_dat.ε j : cmCompositum F d) ^ (w.k τ - 2)) *
    (E_dat.μ₁ j E_dat.τ₀ ^ (w.k E_dat.τ₀ - 1) / (E_dat.μ₁ j E_dat.τ₀ - E_dat.μ₂ j E_dat.τ₀)) *
    LinearMap.trace ℂ (IndefWeightSpace F E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b))
      (E_dat.D_q.indefWeightRep E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b) (E_dat.γ_pt j))

/-- `ε`-twisted bottom-weight (`h = 0`) Cauchy elliptic sum of an orbit datum at index `b`. -/
def CarayolEllipticOrbitDatumE.ellipticSumZeroE {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatumE F d w)
    (b : {τ : InfinitePlace F // τ ≠ E_dat.τ₀} → ℕ) : ℂ :=
  ∑ j ∈ E_dat.J₀, E_dat.c_pt j *
    (∏ τ : InfinitePlace F, cmEmbAt F d τ (E_dat.ε j : cmCompositum F d) ^ (w.k τ - 2)) *
    (E_dat.μ₂ j E_dat.τ₀ ^ (w.k E_dat.τ₀ - 1) / (E_dat.μ₂ j E_dat.τ₀ - E_dat.μ₁ j E_dat.τ₀)) *
    LinearMap.trace ℂ (IndefWeightSpace F E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b))
      (E_dat.D_q.indefWeightRep E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b) (E_dat.γ_pt j))

/-- Fiber coincidence index on `carayolPeriodLattice` for `CarayolEllipticOrbitDatumE` at `j`. -/
def CarayolEllipticOrbitDatumE.fiberIdx {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatumE F d w)
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d)) (j : E_dat.J) : ℕ :=
  ∏ i : Fin (kugaSatoExp w),
    (carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
      (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.relIndex
      ((carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
        (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.comap
        ((1 : Module.End ℂ (carayolTangentSpace F)) -
          (carayolCMActionLin E_dat.τ₀ d (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
            (2 * (α i * E_dat.ε j))).comp
            (carayolRightMulLin d E_dat.e₀ (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
              (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j) (E_dat.hg_pt j)
              ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
              (E_dat.hq₀_pt j))).toAddMonoidHom)

/-- `ε`-twisted fiber-grouped coincidence package on a proper projective Galois cover `W' → Y`. -/
structure CarayolFiberCoincidencePkgE {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    [Algebra (cmCompositum F d) ℂ] {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatumE F d w)
    (R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)) (Y : Over (Spec (CommRingCat.of R)))
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d)) where
  W' : Over (Spec (CommRingCat.of R))
  I₀ : Type
  u : I₀ → (W' ⟶ Y)
  β : I₀ →₀ ℂ
  c_leg : W' ⟶ Y
  D_deg : ℂ
  hD : D_deg ≠ 0
  cls : (Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ)) → E_dat.J
  h_maps : ∀ y ∈ {y : Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ) |
    y.snd.down ≫ c_leg = y.snd.down ≫ u y.fst}, cls y ∈ E_dat.J₀
  h_fiber_sum : ∀ j ∈ E_dat.J₀,
    (∑ᶠ y ∈ {y : Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ) |
      y.snd.down ≫ c_leg = y.snd.down ≫ u y.fst ∧ cls y = j}, β y.fst) =
      D_deg * (E_dat.fiberIdx α j : ℂ) * E_dat.c_pt j *
        ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1
  h_chart : ∀ y ∈ {y : Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ) |
    y.snd.down ≫ c_leg = y.snd.down ≫ u y.fst},
    ∃ (φ : ℂ × (Fin (kugaSatoExp w) → carayolTangentSpace F) → (New.specOver R ℂ ⟶ W')),
      φ 0 = y.snd.down ∧ New.HolomorphicAt (fun x ↦ (φ x).left) 0 ∧
      New.IsHolomorphicImmersionAt (fun x ↦ (φ x ≫ c_leg).left) 0 ∧
      ∀ᶠ x in nhds (0 : ℂ × (Fin (kugaSatoExp w) → carayolTangentSpace F)),
        φ x ≫ u y.fst = φ (carayolRightCoincidenceDiff d E_dat.e₀
          (UpperHalfPlane.fixedPt (E_dat.gℝ_pt (cls y)) (E_dat.hell_pt (cls y)))
          (ellipticMultiplier (E_dat.gℝ_pt (cls y)) (UpperHalfPlane.fixedPt (E_dat.gℝ_pt (cls y)) (E_dat.hell_pt (cls y))))
          (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt (cls y)).val) (E_dat.gℝ_pt (cls y))
          (E_dat.hg_pt (cls y))
          ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt (cls y)) (E_dat.hell_pt (cls y))).mpr rfl)
          (E_dat.hq₀_pt (cls y)) (α * fun _ ↦ E_dat.ε (cls y)) x) ≫ c_leg

/-- `ε`-twisted pullback/Galois-cover realization package for `(S_words, c_w)` at `α`. -/
structure CarayolWoodsHoleRealizationE {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
    {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatumE F d w) {σ : Type}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ) (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d)) where
  base : CarayolFiberCoincidencePkgE E_dat R (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w)) α
  hprop : IsProper base.W'.hom
  hred : AlgebraicGeometry.IsReduced base.W'.left
  hproj : New.Variety.HasProjEmbedding base.W'.hom
  Δ : FiniteGrp.{0}
  deck : Δ.toGrp →* CategoryTheory.End base.W'
  π₀ : base.W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w)
  hG : New.Variety.IsGaloisCovering π₀ deck
  J_b : Type
  u_b : J_b → (base.W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
  β_b : J_b →₀ ℂ
  β_L : List σ → base.I₀ →₀ ℂ
  hβ : base.β = ∑ L ∈ S_words, c_w L • β_L L
  hpull : ∀ (n : Fin (2 * (kugaSatoExp w * carayolAbelianDim F + 1) + 1)) (L : List σ), L ∈ S_words →
    ∀ {M : Type 2} [AddCommGroup M] [Module ℂ M]
      (Ψ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj
        (.op (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))) →ₗ[ℚ_[ℓ]]
        (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op base.W')) →+ M),
      (∑ i ∈ (β_L L).support, β_L L i •
        Ψ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (base.u i).op).hom) =
      ∑ j ∈ β_b.support, β_b j •
        Ψ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u_b j).op).hom ∘ₗ
          (L.map (eig.T n)).prod)

/-- Cancellation from `IsNullFamily` for an `ε`-twisted `CarayolFiberCoincidencePkgE`. -/
lemma carayol_geom_null_of_isNullFamily_eps {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} [Algebra (cmCompositum F d) ℂ]
    (E_dat : CarayolEllipticOrbitDatumE F d w) {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {Y : Over (Spec (CommRingCat.of R))} {h : ℕ}
    (pkg : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d), CarayolFiberCoincidencePkgE E_dat R Y α)
    (h_null : ∀ α, New.Variety.IsNullFamily (pkg α).u (pkg α).β (kugaSatoExp w * carayolAbelianDim F + 1) h) :
    ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      ∑ j ∈ E_dat.J₀,
        (C (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
          carayolGeomLocalTerm E_dat.τ₀ (E_dat.μ₁ j) (E_dat.μ₂ j) (2 * (α * fun _ ↦ E_dat.ε j))).coeff h = 0 := by
  classical
  intro α
  let P_pt (j : E_dat.J) : Polynomial ℂ :=
    carayolRightCoincidencePoly d E_dat.e₀ (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
      (ellipticMultiplier (E_dat.gℝ_pt j) (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)))
      (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j) (E_dat.hg_pt j)
      ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
      (E_dat.hq₀_pt j) (α * fun _ ↦ E_dat.ε j)
  let S := {y : Σ _ : (pkg α).β.support, New.Variety.PointsIn (pkg α).W' (CommAlgCat.of ℂ ℂ) |
    y.snd.down ≫ (pkg α).c_leg = y.snd.down ≫ (pkg α).u y.fst}
  have h_tan : ∀ y ∈ S,
      New.Variety.IsTangentPoly (kugaSatoExp w * carayolAbelianDim F + 1)
        ((New.Variety.algPoints ℂ (CommRingCat.of R)).map (pkg α).c_leg)
        ((New.Variety.algPoints ℂ (CommRingCat.of R)).map ((pkg α).u y.fst))
        y.snd (P_pt ((pkg α).cls y)) ∧ (P_pt ((pkg α).cls y)).eval 1 ≠ 0 := by
    intro y hy
    obtain ⟨φ, hφ0, hhol, himm, hK⟩ := (pkg α).h_chart y hy
    have hcan := carayol_right_coincidence_cancel E_dat.hindef E_dat.𝒪 d E_dat.e₀ (E_dat.γ_pt ((pkg α).cls y))
      (E_dat.hg_pt ((pkg α).cls y)) (E_dat.hell_pt ((pkg α).cls y)) (E_dat.hq₀_pt ((pkg α).cls y))
      (E_dat.g₀_pt ((pkg α).cls y)) (α * fun _ ↦ E_dat.ε ((pkg α).cls y)) (E_dat.hγ_stab ((pkg α).cls y))
      (E_dat.μ₁ ((pkg α).cls y)) (E_dat.μ₂ ((pkg α).cls y)) (E_dat.hμ₁₀ ((pkg α).cls y))
      (E_dat.hμ₂₀ ((pkg α).cls y)) (E_dat.hμ_ram ((pkg α).cls y)) h
    exact ⟨carayol_right_coincidence_isTangentPoly d E_dat.e₀ _ _ _ _ _ _ _
      (α * fun _ ↦ E_dat.ε ((pkg α).cls y)) (pkg α).c_leg ((pkg α).u y.fst)
      y.snd.down φ hφ0 hhol himm hK, hcan.1⟩
  obtain ⟨hS_fin, hS_sum⟩ := h_null α (pkg α).c_leg (fun y ↦ P_pt ((pkg α).cls y)) h_tan
  have hS_sum' : ∑ y ∈ hS_fin.toFinset,
      (pkg α).β y.fst * ((P_pt ((pkg α).cls y)).coeff h / (P_pt ((pkg α).cls y)).eval 1) = 0 := by
    rw [← finsum_mem_coe_finset]
    simpa [Set.Finite.coe_toFinset, mul_div_assoc] using hS_sum
  have hfib_sum : ∑ j ∈ E_dat.J₀,
      (E_dat.fiberIdx α j : ℂ) * (E_dat.c_pt j *
        ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
        ((P_pt j).coeff h / (P_pt j).eval 1) = 0 := by
    have hD_sum : (pkg α).D_deg * ∑ j ∈ E_dat.J₀,
        (E_dat.fiberIdx α j : ℂ) * (E_dat.c_pt j *
          ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
            (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
          ((P_pt j).coeff h / (P_pt j).eval 1) = 0 := by
      rw [← hS_sum', ← Finset.sum_fiberwise_of_maps_to
        (fun y hy ↦ (pkg α).h_maps y (hS_fin.mem_toFinset.mp hy)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfilt : (∑ y ∈ hS_fin.toFinset with (pkg α).cls y = j,
          (pkg α).β y.fst * ((P_pt ((pkg α).cls y)).coeff h / (P_pt ((pkg α).cls y)).eval 1)) =
          (∑ y ∈ hS_fin.toFinset with (pkg α).cls y = j, (pkg α).β y.fst) *
            ((P_pt j).coeff h / (P_pt j).eval 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [(Finset.mem_filter.mp hy).2]
      have hfib_j : (∑ y ∈ hS_fin.toFinset with (pkg α).cls y = j, (pkg α).β y.fst) =
          (pkg α).D_deg * (E_dat.fiberIdx α j : ℂ) * E_dat.c_pt j *
            ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
              (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1 := by
        have hcoe : (↑(hS_fin.toFinset.filter fun y ↦ (pkg α).cls y = j) : Set _) =
            {y : Σ _ : (pkg α).β.support, New.Variety.PointsIn (pkg α).W' (CommAlgCat.of ℂ ℂ) |
              y.snd.down ≫ (pkg α).c_leg = y.snd.down ≫ (pkg α).u y.fst ∧ (pkg α).cls y = j} := by
          ext y; simp
        rw [← finsum_mem_coe_finset, hcoe]
        exact (pkg α).h_fiber_sum j hj
      rw [hfilt, hfib_j]; ring
    exact (mul_eq_zero.mp hD_sum).resolve_left (pkg α).hD
  rw [← hfib_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcan := carayol_right_coincidence_cancel E_dat.hindef E_dat.𝒪 d E_dat.e₀ (E_dat.γ_pt j)
    (E_dat.hg_pt j) (E_dat.hell_pt j) (E_dat.hq₀_pt j) (E_dat.g₀_pt j) (α * fun _ ↦ E_dat.ε j)
    (E_dat.hγ_stab j) (E_dat.μ₁ j) (E_dat.μ₂ j) (E_dat.hμ₁₀ j) (E_dat.hμ₂₀ j) (E_dat.hμ_ram j) h
  have hcan_eq : (E_dat.fiberIdx α j : ℂ) * ((P_pt j).coeff h / (P_pt j).eval 1) =
      (carayolGeomLocalTerm E_dat.τ₀ (E_dat.μ₁ j) (E_dat.μ₂ j) (2 * (α * fun _ ↦ E_dat.ε j))).coeff h := by
    simpa only [CarayolEllipticOrbitDatumE.fiberIdx, Nat.cast_prod, Pi.mul_apply, Pi.ofNat_apply] using hcan.2.2.2
  rw [coeff_C_mul, ← hcan_eq]; ring

end EpsPkg

end Lib.HilbertGalois.Carayol
