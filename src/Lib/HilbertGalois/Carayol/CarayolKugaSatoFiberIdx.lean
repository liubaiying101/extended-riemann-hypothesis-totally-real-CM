module

public import Lib.HilbertGalois.Carayol.CarayolFiberCoincidence
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCanonIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartLinearize
import Lib.HilbertGalois.Carayol.CarayolKugaSatoChartMatch
import Lib.HilbertGalois.Carayol.CarayolRightCoincidence

/-!
# Fiber Lattice Index and Fixed Points on the Canonical Cover (`CarayolKugaSatoFiberIdx`)

Discharges the `hidx`, `hzJ`, `hzJ_uniq` hypotheses of
`carayol_woodsHoleRealizationE_of_orbitCover` for an orbit representative `o ∈ G'(ℚ)⁺` with
`a • ι(γ) = b • o⁻¹` and `splitQuatToMat (Classical.choice hindef.1) ι(γ) = gℝ`:

* `carayolCanonPeriodLattice_isFullRank`: the canonical period lattice is a full-rank lattice.
* `carayolSimilActUHP_fixed_iff_of_split`: `o` fixes exactly `fixedPt gℝ` on `ℍ`.
* `carayol_relIndex_canon_eq`: for every full-rank lattice `L` stable under
  `carayolCanonRightMul o z₀ ∘ CM(c)`, the index of `L` in the preimage of `L` under
  `1 - carayolCanonRightMul o z₀ ∘ CM(c)` equals the index of `carayolPeriodLattice` under
  `1 - CM(2 β) ∘ carayolRightMulLin ι(γ)` (`c * a = (2 β) * b`); both are `det * conj det`.
-/

@[expose] public section

noncomputable section

open Complex UpperHalfPlane Matrix NumberField
open scoped Classical

namespace Lib.HilbertGalois.Carayol

section FiberIdx

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)]

/-- The canonical period lattice `carayolCanonPeriodLattice` is a full-rank lattice in
`carayolTangentSpace F`. -/
theorem carayolCanonPeriodLattice_isFullRank (hindef : D.IsIndefiniteCurveQuat τ₀)
    (𝒪 : D.QuatOrder) (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (g : carayolSimilAdelic D d) (z : UpperHalfPlane) :
    New.IsFullRankLattice (carayolCanonPeriodLattice hindef 𝒪 d α Q b g z) := by
  let Lβ : Submodule ℤ (carayolTangentSpace F) := carayolBetaPeriodLattice 𝒪 d α Q b
    (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g)
    (carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)
  have hβ : New.IsFullRankLattice Lβ := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d α Q b _ _
  let Ψ := carayolCanonTorusIso hindef hindef.1 d g z
  have hmem (u : carayolTangentSpace F) :
      Ψ u ∈ Lβ ↔ u ∈ carayolCanonPeriodLattice hindef 𝒪 d α Q b g z :=
    carayolCanonTorusIso_mem_lattice hindef 𝒪 d α Q b g z u
  have hdisc : DiscreteTopology (carayolCanonPeriodLattice hindef 𝒪 d α Q b g z) := by
    let φ : carayolCanonPeriodLattice hindef 𝒪 d α Q b g z → Lβ :=
      fun u ↦ ⟨Ψ u.1, (hmem u.1).mpr u.2⟩
    have hφ : Continuous φ :=
      Continuous.subtype_mk (Ψ.continuous.comp continuous_subtypeVal) _
    exact DiscreteTopology.of_continuous_injective hφ fun u v h ↦
      Subtype.ext (Ψ.injective (congrArg Subtype.val h))
  have hlat : IsZLattice ℝ (carayolCanonPeriodLattice hindef 𝒪 d α Q b g z) := ⟨by
    let ΨR : carayolTangentSpace F ≃ₗ[ℝ] carayolTangentSpace F :=
      Ψ.toLinearEquiv.restrictScalars ℝ
    have hset : (carayolCanonPeriodLattice hindef 𝒪 d α Q b g z :
        Set (carayolTangentSpace F)) =
        ΨR.symm.toLinearMap '' (Lβ : Set (carayolTangentSpace F)) := by
      ext u
      constructor
      · intro hu
        exact ⟨Ψ u, (hmem u).mpr hu, ΨR.symm_apply_apply u⟩
      · rintro ⟨v, hv, rfl⟩
        refine (hmem _).mp ?_
        have hv' : Ψ (ΨR.symm v) = v := ΨR.apply_symm_apply v
        change Ψ (ΨR.symm v) ∈ Lβ
        rw [hv']
        exact hv
    rw [hset, ← Submodule.map_span, IsZLattice.span_top (K := ℝ) (L := Lβ), Submodule.map_top,
      LinearEquiv.range]⟩
  exact {}

variable (hindef : D.IsIndefiniteCurveQuat τ₀) (o : carayolSimilRatPos D d) {γ : D.Carrierˣ}
  {a b : cmCompositum F d} (hb : b ≠ 0)
  (hrel : a • quatMap (algebraMap F (cmCompositum F d)) γ.val =
    b • (o.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val)

include hb hrel in
/-- **Fixed point of the orbit representative** (`hzJ`, `hzJ_uniq`): `o` fixes `z ∈ ℍ` iff
`z = fixedPt gℝ`. -/
theorem carayolSimilActUHP_fixed_iff_of_split {gℝ : GL (Fin 2) ℝ} (hg : 0 < gℝ.det.val)
    (hell : gℝ.IsElliptic)
    (hq₀ : splitQuatToMat F d (Classical.choice hindef.1)
      (quatMap (algebraMap F (cmCompositum F d)) γ.val) = gℝ.val.map (algebraMap ℝ ℂ))
    (z : UpperHalfPlane) :
    carayolSimilActUHP τ₀ hindef.1 o z = z ↔ z = UpperHalfPlane.fixedPt gℝ hell := by
  rw [carayolSimilActUHP_eq_inv_smul_of_split hindef o hb hrel hq₀, inv_smul_eq_iff, eq_comm,
    UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell]

include hb hrel in
/-- **Lattice-index identity** (`hidx`, one factor): on any full-rank lattice `L` stable under
`ρ ∘ M = carayolCanonRightMul o z₀ ∘ CM(c)`, the index `[L : (1 - ρ ∘ M)⁻¹ L]` equals the index
of `carayolPeriodLattice 𝒪 … g₀` under `1 - CM(2 β) ∘ carayolRightMulLin ι(γ)`, where
`c * a = (2 β) * b` and `z₀ = fixedPt gℝ`. -/
theorem carayol_relIndex_canon_eq (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (he₀ : e₀ = Classical.choice hindef.1) {gℝ : GL (Fin 2) ℝ} (hg : 0 < gℝ.det.val)
    (hell : gℝ.IsElliptic)
    (hq₀ : splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val) =
      gℝ.val.map (algebraMap ℝ ℂ))
    {c β : 𝓞 (cmCompositum F d)}
    (hcc : (c : cmCompositum F d) * a =
      ((2 * β : 𝓞 (cmCompositum F d)) : cmCompositum F d) * b)
    (L : Submodule ℤ (carayolTangentSpace F)) [New.IsFullRankLattice L]
    (ρ M : carayolTangentSpace F →+ carayolTangentSpace F)
    (hρ : ∀ v, ρ v = carayolCanonRightMul hindef hindef.1 d o (UpperHalfPlane.fixedPt gℝ hell) v)
    (hM : ∀ v, M v = carayolCMActionLin τ₀ d (UpperHalfPlane.fixedPt gℝ hell) c v)
    (hL : L.toAddSubgroup ≤ L.toAddSubgroup.comap (ρ.comp M))
    (𝒪 : D.QuatOrder) (g₀ : D.QuatAdelic)
    (hγ_stab : ∀ x ∈ carayolRatLattice 𝒪 d g₀,
      x * quatMap (algebraMap F (cmCompositum F d)) γ.val ∈ carayolRatLattice 𝒪 d g₀) :
    L.toAddSubgroup.relIndex (L.toAddSubgroup.comap
        (AddMonoidHom.id (carayolTangentSpace F) - ρ.comp M)) =
      (carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) (UpperHalfPlane.fixedPt gℝ hell)
        g₀).toAddSubgroup.relIndex
        ((carayolPeriodLattice 𝒪 d e₀ (fun _ ↦ -1) (UpperHalfPlane.fixedPt gℝ hell)
          g₀).toAddSubgroup.comap
          ((1 : Module.End ℂ (carayolTangentSpace F)) -
            (carayolCMActionLin τ₀ d (UpperHalfPlane.fixedPt gℝ hell) (2 * β)).comp
              (carayolRightMulLin d e₀ (UpperHalfPlane.fixedPt gℝ hell)
                (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg
                ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell).mpr rfl)
                hq₀)).toAddMonoidHom) := by
  subst he₀
  have hfix : gℝ • UpperHalfPlane.fixedPt gℝ hell = UpperHalfPlane.fixedPt gℝ hell :=
    (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hg hell).mpr rfl
  have hz₀ : carayolSimilActUHP τ₀ hindef.1 o (UpperHalfPlane.fixedPt gℝ hell) =
      UpperHalfPlane.fixedPt gℝ hell :=
    (carayolSimilActUHP_fixed_iff_of_split hindef o hb hrel hg hell hq₀ _).mpr rfl
  obtain ⟨-, hinj, -, hrelE, -, -⟩ := carayol_right_relIndex_one hindef 𝒪 d
    (Classical.choice hindef.1) γ hg hell hq₀ g₀ β hγ_stab
  have hF : AddMonoidHom.id (carayolTangentSpace F) - ρ.comp M =
      ((1 : Module.End ℂ (carayolTangentSpace F)) -
        (carayolCMActionLin τ₀ d (UpperHalfPlane.fixedPt gℝ hell) (2 * β)).comp
          (carayolRightMulLin d (Classical.choice hindef.1) (UpperHalfPlane.fixedPt gℝ hell)
            (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀)).toAddMonoidHom :=
    AddMonoidHom.ext fun v ↦ by
      change v - ρ (M v) = v - carayolCMActionLin τ₀ d (UpperHalfPlane.fixedPt gℝ hell) (2 * β)
        (carayolRightMulLin d (Classical.choice hindef.1) (UpperHalfPlane.fixedPt gℝ hell)
          (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀ v)
      rw [hρ, hM, carayolCanonRightMul_cm_fixed hindef hindef.1 o hb hrel hcc _ hz₀ gℝ hg hfix hq₀]
  have hmemL : ∀ v ∈ L, ((1 : Module.End ℂ (carayolTangentSpace F)) -
      (carayolCMActionLin τ₀ d (UpperHalfPlane.fixedPt gℝ hell) (2 * β)).comp
        (carayolRightMulLin d (Classical.choice hindef.1) (UpperHalfPlane.fixedPt gℝ hell)
          (quatMap (algebraMap F (cmCompositum F d)) γ.val) gℝ hg hfix hq₀)) v ∈ L :=
    fun v hv ↦ by
      have h1 : ρ (M v) ∈ L := hL hv
      exact (congrArg (· ∈ L) (DFunLike.congr_fun hF v)).mp (L.sub_mem hv h1)
  have hrelL := New.relIndex_comap_eq_det_mul_conj_det hmemL hinj
  rw [hF]
  exact Nat.cast_injective (R := ℂ) (hrelL.trans hrelE.symm)

end FiberIdx

end Lib.HilbertGalois.Carayol
