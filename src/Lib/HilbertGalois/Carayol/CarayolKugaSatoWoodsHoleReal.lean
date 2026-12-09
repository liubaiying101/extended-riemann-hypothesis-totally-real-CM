module

public import Lib.HilbertGalois.Carayol.CarayolJumpEpsPkg
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoFiberSum
import Lib.HilbertGalois.Carayol.CarayolRightCoincidence

/-!
# `CarayolWoodsHoleRealizationE` from an Orbit-Parametrized Galois Cover

Reduction of the geometric Woods Hole realization on the Kuga–Sato variety `A^ν` to:

1. `CarayolKugaSatoGaloisInput`: the scheme-level deep-level Galois cover `π₀ : W' → A^ν` with
   Hecke legs `u`, base correspondence `(u_b, β_b)` and the cohomological word-composition
   identity `hpull` (the output of the Galois-cover construction `CarayolKugaSatoGalois`),
2. a complex-point `CarayolOrbitCover` of `W'` compatible with the legs (`hc`, `hu`),
3. the elliptic orbit dictionary `(cJ, oJ, zJ)` of `E_dat.J₀` (`hsurj`, `hinj`),
4. the Hecke-weight identity `c_pt * ∏ det ^ detPow = C_geom * weight`, the lattice-index
   identity `hidx` (only at orbit data carrying a coincidence), and the linearized coincidence
   charts `hchart`.

`carayol_woodsHoleRealizationE_of_orbitCover` assembles `cls`, `h_maps`, `h_fiber_sum`
(with `D_deg = [K' : N] / C_geom`) via `carayol_exists_cls_fiberSum`; when `E_dat.J` is empty the
realization is the zero kernel on the same cover.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial Finset CategoryTheory AlgebraicGeometry ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section Realization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Galois-cover input** for the Woods Hole realization of the Hecke word combination
`(S_words, c_w)`: a proper reduced projective Galois cover `π₀ : W' → A^ν` carrying the Hecke legs
`u i`, the base leg `c_leg`, the base correspondence `(u_b, β_b)`, and the word-composition
identity `∑ i, β_L L i • u i^* = ∑ j, β_b j • (u_b j^* ∘ T_L)` on `ℓ`-adic cohomology. -/
structure CarayolKugaSatoGaloisInput {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (G : CarayolGoodReductionDatum F (cmCompositum F d) R) (ν : ℕ) {σ : Type}
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]
    (eig : CarayolEigenSystemDatum G ν σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ) where
  W' : Over (Spec (CommRingCat.of R))
  hprop : IsProper W'.hom
  hred : AlgebraicGeometry.IsReduced W'.left
  hproj : New.Variety.HasProjEmbedding W'.hom
  Δ : FiniteGrp.{0}
  deck : Δ.toGrp →* CategoryTheory.End W'
  π₀ : W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν
  hG : New.Variety.IsGaloisCovering π₀ deck
  I₀ : Type
  u : I₀ → (W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν)
  β : I₀ →₀ ℂ
  c_leg : W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν
  J_b : Type
  u_b : J_b → (W' ⟶ G.toUniversalData.toIntegralCurve.kugaSato ν)
  β_b : J_b →₀ ℂ
  β_L : List σ → I₀ →₀ ℂ
  hβ : β = ∑ L ∈ S_words, c_w L • β_L L
  hpull : ∀ (n : Fin (2 * (ν * carayolAbelianDim F + 1) + 1)) (L : List σ), L ∈ S_words →
    ∀ {M : Type 2} [AddCommGroup M] [Module ℂ M]
      (Ψ : ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj
        (.op (G.toUniversalData.toIntegralCurve.kugaSato ν)) →ₗ[ℚ_[ℓ]]
        (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).obj (.op W')) →+ M),
      (∑ i ∈ (β_L L).support, β_L L i •
        Ψ ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u i).op).hom) =
      ∑ j ∈ β_b.support, β_b j •
        Ψ (((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n.1).map (u_b j).op).hom ∘ₗ
          (L.map (eig.T n)).prod)

variable {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] [Algebra (cmCompositum F d) ℂ]
  {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
  {G : CarayolGoodReductionDatum F (cmCompositum F d) R} {w : QuatWeight F} {σ : Type}
  {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]

omit [Algebra (cmCompositum F d) ℂ] in
/-- The fiber coincidence index `E_dat.fiberIdx α j` is positive (odd lattice index). -/
lemma CarayolEllipticOrbitDatumE.fiberIdx_ne_zero (E_dat : CarayolEllipticOrbitDatumE F d w)
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d)) (j : E_dat.J) : E_dat.fiberIdx α j ≠ 0 := by
  have hcan := carayol_right_coincidence_cancel E_dat.hindef E_dat.𝒪 d E_dat.e₀ (E_dat.γ_pt j)
    (E_dat.hg_pt j) (E_dat.hell_pt j) (E_dat.hq₀_pt j) (E_dat.g₀_pt j) (α * fun _ ↦ E_dat.ε j)
    (E_dat.hγ_stab j) (E_dat.μ₁ j) (E_dat.μ₂ j) (E_dat.hμ₁₀ j) (E_dat.hμ₂₀ j) (E_dat.hμ_ram j) 0
  have hpos : 0 < E_dat.fiberIdx α j := by
    simpa only [CarayolEllipticOrbitDatumE.fiberIdx, Pi.mul_apply] using hcan.2.1
  exact hpos.ne'

/-- **Woods Hole realization from an orbit-parametrized Galois cover.** Given the Galois-cover
input `I`, a complex-point orbit parametrization `C` of `I.W'` compatible with the legs, the
elliptic orbit dictionary `(cJ, oJ, zJ)` of `E_dat.J₀`, the weight / lattice-index identities and
the linearized coincidence charts, `E_dat` is realized on `A^ν` with
`D_deg = [K' : N] / C_geom`. -/
theorem carayol_woodsHoleRealizationE_of_orbitCover (E_dat : CarayolEllipticOrbitDatumE F d w)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (S_words : Finset (List σ)) (c_w : List σ → ℂ)
    (α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d))
    (I : CarayolKugaSatoGaloisInput G (kugaSatoExp w) eig S_words c_w)
    {Γ Gad : Type} [Group Γ] [Group Gad]
    (C : CarayolOrbitCover Γ Gad UpperHalfPlane (carayolTangentSpace F)
      (New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ))
      (New.specOver R ℂ ⟶ G.toUniversalData.toIntegralCurve.kugaSato (kugaSatoExp w))
      (kugaSatoExp w))
    [Finite (C.K' ⧸ C.N.subgroupOf C.K')]
    (Mcm : Fin (kugaSatoExp w) → carayolTangentSpace F →+ carayolTangentSpace F)
    (h : I.I₀ → Gad)
    (hc : ∀ a, (C.pt a).down ≫ I.c_leg = C.dat a)
    (hu : ∀ q a, (C.pt a).down ≫ I.u q = C.dat (a.1, a.2.1 * h q, fun i ↦ Mcm i (a.2.2 i)))
    (hdeep : ∀ q ∈ I.β.support, ∀ n ∈ C.N, (h q)⁻¹ * n * h q ∈ C.K')
    (hW : ∀ x, ∀ k ∈ C.K',
      carayolAbstractHeckeWeight C.K' h I.β (x * k) = carayolAbstractHeckeWeight C.K' h I.β x)
    (cJ : E_dat.J → Gad) (oJ : E_dat.J → Γ) (zJ : E_dat.J → UpperHalfPlane)
    (hzJ : ∀ j ∈ E_dat.J₀, C.act (oJ j) (zJ j) = zJ j)
    (hzJ_uniq : ∀ j ∈ E_dat.J₀, ∀ z, C.act (oJ j) z = z → z = zJ j)
    (hsurj : ∀ (g : Gad) (z : UpperHalfPlane) (γ : Γ) (q : I.I₀), q ∈ I.β.support →
      C.act γ z = z → (∃ k ∈ C.K', C.ι γ * (g * h q) * k = g) →
      ∃ j ∈ E_dat.J₀, ∃ δ : Γ, ∃ κ ∈ C.K', g = C.ι δ * (cJ j * κ) ∧ δ⁻¹ * γ * δ = oJ j)
    (hinj : ∀ j ∈ E_dat.J₀, ∀ j' ∈ E_dat.J₀, ∀ γ : Γ,
      (∃ κ ∈ C.K', ∃ κ' ∈ C.K', C.ι γ * cJ j * κ = cJ j' * κ') →
      γ * oJ j * γ⁻¹ = oJ j' → j = j')
    (hidx : ∀ j ∈ E_dat.J₀,
      (∃ q ∈ I.β.support, ∃ κ ∈ C.K', (cJ j)⁻¹ * C.ι (oJ j) * cJ j * κ * h q ∈ C.K') →
      (∏ i, (C.Λ (cJ j) (zJ j)).relIndex ((C.Λ (cJ j) (zJ j)).comap
        (AddMonoidHom.id (carayolTangentSpace F) - (C.ρ (oJ j) (zJ j)).comp (Mcm i)))) =
        E_dat.fiberIdx α j)
    (C_geom : ℂ) (hC : C_geom ≠ 0)
    (hwt : ∀ j ∈ E_dat.J₀,
      E_dat.c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
        (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) =
      C_geom * carayolAbstractHeckeWeight C.K' h I.β ((cJ j)⁻¹ * C.ι (oJ j) * cJ j))
    (hchart : ∀ j ∈ E_dat.J₀, ∀ y ∈ carayolOrbitClassSet C.ι C.K' C.Λ C.pt h I.β (cJ j) (oJ j)
        (zJ j) (fun i ↦ (C.ρ (oJ j) (zJ j)).comp (Mcm i)),
      ∃ (φ : ℂ × (Fin (kugaSatoExp w) → carayolTangentSpace F) → (New.specOver R ℂ ⟶ I.W')),
        φ 0 = y.snd.down ∧ New.HolomorphicAt (fun x ↦ (φ x).left) 0 ∧
        New.IsHolomorphicImmersionAt (fun x ↦ (φ x ≫ I.c_leg).left) 0 ∧
        ∀ᶠ x in nhds (0 : ℂ × (Fin (kugaSatoExp w) → carayolTangentSpace F)),
          φ x ≫ I.u y.fst = φ (carayolRightCoincidenceDiff d E_dat.e₀
            (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
            (ellipticMultiplier (E_dat.gℝ_pt j)
              (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)))
            (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j)
            (E_dat.hg_pt j)
            ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j)
              (E_dat.hell_pt j)).mpr rfl)
            (E_dat.hq₀_pt j) (α * fun _ ↦ E_dat.ε j) x) ≫ I.c_leg) :
    Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α) := by
  by_cases hJ : Nonempty E_dat.J
  swap
  · -- no orbit classes: realize with the zero kernel on the same cover
    have hemp (y : Σ _ : (0 : I.I₀ →₀ ℂ).support,
        New.Variety.PointsIn I.W' (CommAlgCat.of ℂ ℂ)) : False := by
      have hy : (y.1 : I.I₀) ∈ (0 : I.I₀ →₀ ℂ).support := y.1.2
      exact Finsupp.mem_support_iff.mp hy Finsupp.zero_apply
    exact ⟨{
      base := {
        W' := I.W', I₀ := I.I₀, u := I.u, β := 0, c_leg := I.c_leg, D_deg := 1
        hD := one_ne_zero
        cls := fun y ↦ (hemp y).elim
        h_maps := fun y _ ↦ (hemp y).elim
        h_fiber_sum := fun j _ ↦ (hJ ⟨j⟩).elim
        h_chart := fun y _ ↦ (hemp y).elim }
      hprop := I.hprop, hred := I.hred, hproj := I.hproj, Δ := I.Δ, deck := I.deck, π₀ := I.π₀
      hG := I.hG, J_b := I.J_b, u_b := I.u_b, β_b := 0, β_L := fun _ ↦ 0
      hβ := by simp
      hpull := fun n L _ M _ _ Ψ ↦ by simp }⟩
  obtain ⟨cls, hcls, hsum⟩ := carayol_exists_cls_fiberSum C Mcm h I.β
    (fun p ↦ p.down ≫ I.c_leg) (fun q p ↦ p.down ≫ I.u q) hc hu hdeep hW E_dat.J₀ cJ oJ zJ
    hzJ hzJ_uniq hsurj hinj
    (fun j hj hm ↦ by rw [hidx j hj hm]; exact E_dat.fiberIdx_ne_zero α j)
  have hcard : (Nat.card (C.K' ⧸ C.N.subgroupOf C.K') : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨{
    base := {
      W' := I.W', I₀ := I.I₀, u := I.u, β := I.β, c_leg := I.c_leg
      D_deg := (Nat.card (C.K' ⧸ C.N.subgroupOf C.K') : ℂ) / C_geom
      hD := div_ne_zero hcard hC
      cls := cls
      h_maps := fun y hy ↦ (hcls y hy).1
      h_fiber_sum := fun j hj ↦ by
        refine (hsum j hj).trans ?_
        rw [mul_assoc ((Nat.card (C.K' ⧸ C.N.subgroupOf C.K') : ℂ) / C_geom) _ _,
          mul_assoc ((Nat.card (C.K' ⧸ C.N.subgroupOf C.K') : ℂ) / C_geom) _ _, mul_assoc
          (E_dat.fiberIdx α j : ℂ) _ _, hwt j hj]
        by_cases hm : ∃ q ∈ I.β.support, ∃ κ ∈ C.K',
            (cJ j)⁻¹ * C.ι (oJ j) * cJ j * κ * h q ∈ C.K'
        · rw [hidx j hj hm]
          field_simp
        · rw [carayolAbstractHeckeWeight_eq_zero_of_not_meets C.K' h I.β _ hm]
          simp only [mul_zero]
      h_chart := fun y hy ↦ hchart (cls y) (hcls y hy).1 y (hcls y hy).2 }
    hprop := I.hprop, hred := I.hred, hproj := I.hproj, Δ := I.Δ, deck := I.deck, π₀ := I.π₀
    hG := I.hG, J_b := I.J_b, u_b := I.u_b, β_b := I.β_b, β_L := I.β_L, hβ := I.hβ
    hpull := I.hpull }⟩

end Realization

end Lib.HilbertGalois.Carayol
