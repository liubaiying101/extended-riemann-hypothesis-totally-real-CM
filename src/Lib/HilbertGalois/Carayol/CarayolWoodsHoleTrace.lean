module

public import Lib.HilbertGalois.Carayol.CarayolFiberCoincidence
public import Lib.HilbertGalois.Carayol.CarayolFiberLocalTerm
import Lib.HilbertGalois.Carayol.CarayolEigenJumpNull
import Lib.HilbertGalois.Carayol.CarayolGeomLocalTerm
import Lib.HilbertGalois.Carayol.CarayolRightCoincidence

/-!
# End-to-End Woods Hole Elliptic Trace Vanishing (`K5`, Both Hodge Weights `h = k₀ - 1` and `h = 0`)

Combines:
1. `CarayolEigenJumpNull.carayol_kugaSato_isNullFamily_of_jump_eq_zero` (Hodge–Tate jump = 0 → `IsNullFamily`),
2. `CarayolFiberCoincidence` + `CarayolRightCoincidence` (`IsTangentPoly`, `relIndex / P_fib(1)` cancellation
   to `carayolGeomLocalTerm`, fiber-grouped Lefschetz sum),
3. `CarayolGeomLocalTerm.carayol_geom_morita_separation_trace_of_null` (`h = w.k τ₀ - 1`) and
   `CarayolGeomLocalTerm.carayol_geom_morita_separation_trace_of_null_zero` (`h = 0`).
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial Finset CategoryTheory AlgebraicGeometry ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

/-- Base elliptic orbit datum for Carayol Kuga–Sato Woods Hole extraction. -/
structure CarayolEllipticOrbitDatum (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (w : QuatWeight F) where
  D_q : QuatAlg F
  τ₀ : InfinitePlace F
  hindef : D_q.IsIndefiniteCurveQuat τ₀
  𝒪 : D_q.QuatOrder
  e₀ : D_q.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ
  J : Type
  J₀ : Finset J
  c_pt : J → ℂ
  μ₁ : J → InfinitePlace F → ℂ
  μ₂ : J → InfinitePlace F → ℂ
  γ_pt : J → D_q.Carrierˣ
  gℝ_pt : J → GL (Fin 2) ℝ
  g₀_pt : J → D_q.QuatAdelic
  hg_pt : ∀ j, 0 < (gℝ_pt j).det.val
  hell_pt : ∀ j, (gℝ_pt j).IsElliptic
  hq₀_pt : ∀ j, splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) (γ_pt j).val) =
    (gℝ_pt j).val.map (algebraMap ℝ ℂ)
  hγ_stab : ∀ j, ∀ x ∈ carayolRatLattice 𝒪 d (g₀_pt j),
    x * quatMap (algebraMap F (cmCompositum F d)) (γ_pt j).val ∈ carayolRatLattice 𝒪 d (g₀_pt j)
  hμ₁₀ : ∀ j, μ₁ j τ₀ = UpperHalfPlane.denom (gℝ_pt j) (UpperHalfPlane.fixedPt (gℝ_pt j) (hell_pt j))
  hμ₂₀ : ∀ j, μ₂ j τ₀ = starRingEnd ℂ (μ₁ j τ₀)
  hμ_ram : ∀ j τ, τ ≠ τ₀ →
    μ₁ j τ + μ₂ j τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) (γ_pt j).val)).trace ∧
    μ₁ j τ * μ₂ j τ = (ramQuatToMat F d τ (quatMap (algebraMap F (cmCompositum F d)) (γ_pt j).val)).det
  hγ_tr : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}),
    μ₁ j τ.1 + μ₂ j τ.1 = (D_q.toGL2Complex τ.1 (γ_pt j)).val.trace
  hγ_det : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}),
    μ₁ j τ.1 * μ₂ j τ.1 = (D_q.toGL2Complex τ.1 (γ_pt j)).val.det

/-- Fiber-grouped coincidence package on a proper projective Galois cover `W' → Y` for multiplier `α`. -/
structure CarayolFiberCoincidencePkg {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    [Algebra (cmCompositum F d) ℂ] {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatum F d w)
    (R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)) (Y : Over (Spec (CommRingCat.of R)))
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d)) where
  W' : Over (Spec (CommRingCat.of R))
  I₀ : Type
  u : I₀ → (W' ⟶ Y)
  β : I₀ →₀ ℂ
  c_leg : W' ⟶ Y
  D_deg : ℕ
  hD : (D_deg : ℂ) ≠ 0
  cls : (Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ)) → E_dat.J
  h_img : cls '' {y : Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ) |
    y.snd.down ≫ c_leg = y.snd.down ≫ u y.fst} = (E_dat.J₀ : Set E_dat.J)
  h_card : ∀ j ∈ (E_dat.J₀ : Set E_dat.J),
    Nat.card {y ∈ {y : Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ) |
      y.snd.down ≫ c_leg = y.snd.down ≫ u y.fst} | cls y = j} =
      (∏ i : Fin (kugaSatoExp w),
        (carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
          (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.relIndex
          ((carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
            (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.comap
            ((1 : Module.End ℂ (carayolTangentSpace F)) -
              (carayolCMActionLin E_dat.τ₀ d (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (2 * α i)).comp
                (carayolRightMulLin d E_dat.e₀ (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
                  (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j) (E_dat.hg_pt j)
                  ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
                  (E_dat.hq₀_pt j))).toAddMonoidHom)) * D_deg
  h_pt : ∀ y ∈ {y : Σ _ : β.support, New.Variety.PointsIn W' (CommAlgCat.of ℂ ℂ) |
    y.snd.down ≫ c_leg = y.snd.down ≫ u y.fst},
    β y.fst = E_dat.c_pt (cls y) * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
      (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt (cls y))).det.val ^ w.detPow τ.1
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
          (E_dat.hq₀_pt (cls y)) α x) ≫ c_leg

/-- Commuting Hecke eigensystem + `p`-adic Hodge-Tate comparison datum on Carayol Kuga–Sato `A^ν`. -/
structure CarayolEigenSystemDatum {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R) (ν : ℕ) (σ : Type)
    (A : New.ClosurePlace) [place : New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ] where
  T : ∀ n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1), σ → Module.End ℚ_[ℓ]
    ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op (G.toUniversalData.toIntegralCurve.kugaSato ν)))
  hT_gal : ∀ n s (g : Gal(New.Ω / cmCompositum F d)), Commute (T n s)
    (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
      Gal(New.Ω / cmCompositum F d) (G.toUniversalData.toIntegralCurve.kugaSato ν) n.1 g)
  hTT : ∀ n s t, Commute (T n s) (T n t)
  θ : σ → ℂ
  hR : ∀ r' : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r' ∈ A
  N : ℕ
  r : New.GalRep ℓ (cmCompositum F d) (Fin N)
  Fmap : ∀ n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1),
    (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op (G.toUniversalData.toIntegralCurve.kugaSato ν)) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ
  h_eig : New.Variety.IsEigenQuotient
    (V := fun n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1) ↦
      (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj
        (.op (G.toUniversalData.toIntegralCurve.kugaSato ν)))
    (fun n ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
      (New.decompGroup Gal(New.Ω / cmCompositum F d) A) (G.toUniversalData.toIntegralCurve.kugaSato ν) n.1)
    T (New.ιℓ ∘ θ) (r.comp (New.decompGroup Gal(New.Ω / cmCompositum F d) A).subtype) Fmap
  γ_gp : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]
  a : New.Gp ℓ
  ha : ∀ x, γ_gp x = a x
  h_emb : ∀ y, a (New.ιℓ (algebraMap (cmCompositum F d) ℂ y)) = place.e (algebraMap (cmCompositum F d) New.Ω y)

/-- Pullback/Galois-cover realization package for a Hecke linear combination `(S_words, c_w)` at `α`. -/
structure CarayolWoodsHoleRealization {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} (G : CarayolGoodReductionDatum F (cmCompositum F d) R)
    {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatum F d w) {σ : Type}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ) (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d)) where
  base : CarayolFiberCoincidencePkg E_dat R (G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w)) α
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

section WoodsHoleTrace

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayol_woodsHole_geom_null_of_isNullFamily {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} [Algebra (cmCompositum F d) ℂ]
    (E_dat : CarayolEllipticOrbitDatum F d w) {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {Y : Over (Spec (CommRingCat.of R))} {h : ℕ}
    (pkg : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d), CarayolFiberCoincidencePkg E_dat R Y α)
    (h_null : ∀ α, New.Variety.IsNullFamily (pkg α).u (pkg α).β (kugaSatoExp w * carayolAbelianDim F + 1) h) :
    ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      ∑ j ∈ E_dat.J₀,
        (C (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
          carayolGeomLocalTerm E_dat.τ₀ (E_dat.μ₁ j) (E_dat.μ₂ j) (2 * α)).coeff h = 0 := by
  intro α
  let P_pt (j : E_dat.J) : Polynomial ℂ :=
    carayolRightCoincidencePoly d E_dat.e₀ (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
      (ellipticMultiplier (E_dat.gℝ_pt j) (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)))
      (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j) (E_dat.hg_pt j)
      ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
      (E_dat.hq₀_pt j) α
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
      (E_dat.g₀_pt ((pkg α).cls y)) α (E_dat.hγ_stab ((pkg α).cls y))
      (E_dat.μ₁ ((pkg α).cls y)) (E_dat.μ₂ ((pkg α).cls y)) (E_dat.hμ₁₀ ((pkg α).cls y))
      (E_dat.hμ₂₀ ((pkg α).cls y)) (E_dat.hμ_ram ((pkg α).cls y)) h
    exact ⟨carayol_right_coincidence_isTangentPoly d E_dat.e₀ _ _ _ _ _ _ _ α (pkg α).c_leg ((pkg α).u y.fst)
      y.snd.down φ hφ0 hhol himm hK, hcan.1⟩
  obtain ⟨hS_fin, hS_sum⟩ := h_null α (pkg α).c_leg (fun y ↦ P_pt ((pkg α).cls y)) h_tan
  let idx (j : E_dat.J) : ℕ :=
    ∏ i : Fin (kugaSatoExp w),
      (carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
        (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.relIndex
        ((carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
          (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.comap
          ((1 : Module.End ℂ (carayolTangentSpace F)) -
            (carayolCMActionLin E_dat.τ₀ d (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (2 * α i)).comp
              (carayolRightMulLin d E_dat.e₀ (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
                (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j) (E_dat.hg_pt j)
                ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
                (E_dat.hq₀_pt j))).toAddMonoidHom)
  let f_base (j : E_dat.J) : ℂ :=
    (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
      (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
      ((P_pt j).coeff h / (P_pt j).eval 1)
  have hfib := carayol_finsum_image_eq_zero_of_fibers hS_fin (pkg α).cls
    (fun y ↦ (pkg α).β y.fst * (P_pt ((pkg α).cls y)).coeff h / (P_pt ((pkg α).cls y)).eval 1)
    f_base idx (pkg α).D_deg (pkg α).hD
    (fun y hy ↦ by dsimp only [f_base]; rw [mul_div_assoc, (pkg α).h_pt y hy])
    (fun j hj ↦ (pkg α).h_card j (by rwa [(pkg α).h_img] at hj)) hS_sum
  rw [(pkg α).h_img, finsum_mem_coe_finset] at hfib
  rw [← hfib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcan := carayol_right_coincidence_cancel E_dat.hindef E_dat.𝒪 d E_dat.e₀ (E_dat.γ_pt j)
    (E_dat.hg_pt j) (E_dat.hell_pt j) (E_dat.hq₀_pt j) (E_dat.g₀_pt j) α (E_dat.hγ_stab j)
    (E_dat.μ₁ j) (E_dat.μ₂ j) (E_dat.hμ₁₀ j) (E_dat.hμ₂₀ j) (E_dat.hμ_ram j) h
  dsimp only [f_base, idx]
  rw [coeff_C_mul, Nat.cast_prod, mul_left_comm, hcan.2.2.2]

private lemma carayol_woodsHole_geom_null_of_jump {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    [Algebra (cmCompositum F d) ℂ] {G : CarayolGoodReductionDatum F (cmCompositum F d) R}
    {w : QuatWeight F} {E_dat : CarayolEllipticOrbitDatum F d w} {σ : Type}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_idx : ℕ) (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (h_idx : ℤ) = 0)
    (h_realize : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 →
      ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
        Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) :
    ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      ∑ j ∈ E_dat.J₀,
        (C (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
          carayolGeomLocalTerm E_dat.τ₀ (E_dat.μ₁ j) (E_dat.μ₂ j) (2 * α)).coeff h_idx = 0 := by
  obtain ⟨S_words, c_w, hc_one, h_ks⟩ := carayol_kugaSato_isNullFamily_of_jump_eq_zero G (kugaSatoExp w)
    eig.T eig.hT_gal eig.hTT eig.hR eig.h_eig eig.ha eig.h_emb h_jump
  let rel := fun α ↦ Classical.choice (h_realize S_words c_w hc_one α)
  have hnull : ∀ α, New.Variety.IsNullFamily (rel α).base.u (rel α).base.β (kugaSatoExp w * carayolAbelianDim F + 1) h_idx := fun α ↦ by
    let _ := (rel α).hprop; let _ := (rel α).hred
    exact h_ks (rel α).hproj (rel α).hG (rel α).base.u (rel α).base.β (rel α).u_b (rel α).β_b (rel α).β_L (rel α).hβ (rel α).hpull
  exact carayol_woodsHole_geom_null_of_isNullFamily E_dat (fun α ↦ (rel α).base) hnull

/-- **End-to-End Woods Hole Trace Vanishing (`h = w.k τ₀ - 1`)** (`K5`): if `w.k τ₀ - 1` is NOT a
Hodge–Tate jump of `(eig.r, A)` at `eig.γ_gp`, then any fiber-grouped coincidence realization of
the nullifying Hecke word combination yields vanishing Cauchy elliptic trace at weight `w.k τ₀ - 1`. -/
theorem carayol_woodsHole_elliptic_trace_vanishing_top {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    [Algebra (cmCompositum F d) ℂ] {G : CarayolGoodReductionDatum F (cmCompositum F d) R}
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ) (E_dat : CarayolEllipticOrbitDatum F d w) {σ : Type}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp ((w.k E_dat.τ₀ - 1 : ℕ) : ℤ) = 0)
    (h_realize : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 →
      ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
        Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) :
    ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1)),
      ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w E_dat.τ₀ b *
        ∑ j ∈ E_dat.J₀, E_dat.c_pt j * (E_dat.μ₁ j E_dat.τ₀ ^ (w.k E_dat.τ₀ - 1) / (E_dat.μ₁ j E_dat.τ₀ - E_dat.μ₂ j E_dat.τ₀)) *
          LinearMap.trace ℂ (IndefWeightSpace F E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b))
            (E_dat.D_q.indefWeightRep E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b) (E_dat.γ_pt j)) = 0 := by
  let M : (E_dat.J → ℂ) →ₗ[ℂ] ℂ :=
    { toFun g := ∑ j ∈ E_dat.J₀, g j, map_add' := fun _ _ ↦ Finset.sum_add_distrib, map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  exact carayol_geom_morita_separation_trace_of_null hw E_dat.c_pt E_dat.μ₁ E_dat.μ₂ E_dat.γ_pt
    E_dat.hγ_tr E_dat.hγ_det M (carayol_woodsHole_geom_null_of_jump eig (w.k E_dat.τ₀ - 1) h_jump h_realize)

/-- **End-to-End Woods Hole Trace Vanishing (`h = 0`)** (`K5`): if `0` is NOT a Hodge–Tate jump of
`(eig.r, A)` at `eig.γ_gp`, then the same fiber-grouped realization yields vanishing conjugate Cauchy trace. -/
theorem carayol_woodsHole_elliptic_trace_vanishing_zero {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    [Algebra (cmCompositum F d) ℂ] {G : CarayolGoodReductionDatum F (cmCompositum F d) R}
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ) (E_dat : CarayolEllipticOrbitDatum F d w) {σ : Type}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (0 : ℤ) = 0)
    (h_realize : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 →
      ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
        Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) :
    ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1)),
      ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w E_dat.τ₀ b *
        ∑ j ∈ E_dat.J₀, E_dat.c_pt j * (E_dat.μ₂ j E_dat.τ₀ ^ (w.k E_dat.τ₀ - 1) / (E_dat.μ₂ j E_dat.τ₀ - E_dat.μ₁ j E_dat.τ₀)) *
          LinearMap.trace ℂ (IndefWeightSpace F E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b))
            (E_dat.D_q.indefWeightRep E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b) (E_dat.γ_pt j)) = 0 := by
  let M : (E_dat.J → ℂ) →ₗ[ℂ] ℂ :=
    { toFun g := ∑ j ∈ E_dat.J₀, g j, map_add' := fun _ _ ↦ Finset.sum_add_distrib, map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  exact carayol_geom_morita_separation_trace_of_null_zero hw E_dat.c_pt E_dat.μ₁ E_dat.μ₂ E_dat.γ_pt
    E_dat.hγ_tr E_dat.hγ_det M (carayol_woodsHole_geom_null_of_jump eig 0 h_jump h_realize)

end WoodsHoleTrace

end Lib.HilbertGalois.Carayol
