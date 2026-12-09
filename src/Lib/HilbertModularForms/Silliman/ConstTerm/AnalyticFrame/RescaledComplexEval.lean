module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.FiberTrivPow
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueComplexEval
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Complex Uniformisation Rescaling by `N(P.t c)^{-1/(2g)}`

Rescales `HodgePullbackFamily` so complex Hodge evaluation cancels `normFactor P k c`:
1. `rescaleUniformisation u α hα`: precomposes `u.expMap` with `(α⁻¹ : ℂ) • ·` (`α : ℂ`, `α ≠ 0`),
   preserving full-rank lattice, surjectivity, holomorphic immersion, and universality.
2. `HodgePullbackFamily.rescale fam α hα`: rescales every fiber uniformisation `fam.u τ` by `α`,
   proving `fiberTriv₁_rescale` (multiplies `fiberTriv₁` by `(α ^ fam.g)⁻¹`) and
   `evalViaTriv₁_rescale` (multiplies weight-`k` evaluation by `((α ^ fam.g)⁻¹) ^ k`).
3. `normFactorScaleReal P c g`: `N(P.t c)^{-1/(2g)} ∈ ℝ_{>0}`, whose `g`-th power inverse equals
   `N(P.t c)^{+1/2} = (normFactor P 1 c)⁻¹`, so rescaling `fam c` by `normFactorScaleReal P c g`
   multiplies weight-`k` `evalHodgeRaw` by `N(P.t c)^{+k/2} = (normFactor P k c)⁻¹` — cancelling
   `normFactor P k c` in both `qExp` and `constTermMap` for all `p` (including `p = 2`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame

/-! ### 1. Scalar Rescaling of Complex Uniformisations -/

section UniformisationRescale

variable {F : Type} [Field F] [NumberField F]

/-- Continuous `ℂ`-linear automorphism `z ↦ α • z` on `RMComplexSpace F` for `α ≠ 0`. -/
def smulCLE (α : ℂ) (hα : α ≠ 0) : RMComplexSpace F ≃L[ℂ] RMComplexSpace F :=
  { toLinearEquiv :=
      { toFun := fun z ↦ α • z
        invFun := fun z ↦ α⁻¹ • z
        left_inv := fun z ↦ by simp [smul_smul, inv_mul_cancel₀ hα]
        right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hα]
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun _ _ ↦ smul_comm _ _ _ }
    continuous_toFun := continuous_const_smul α
    continuous_invFun := continuous_const_smul α⁻¹ }

@[simp]
lemma smulCLE_apply (α : ℂ) (hα : α ≠ 0) (z : RMComplexSpace F) :
    smulCLE (F := F) α hα z = α • z := rfl

@[simp]
lemma smulCLE_symm_apply (α : ℂ) (hα : α ≠ 0) (z : RMComplexSpace F) :
    (smulCLE (F := F) α hα).symm z = α⁻¹ • z := rfl

lemma smulCLE_det (α : ℂ) (hα : α ≠ 0) :
    (smulCLE (F := F) α hα).toLinearMap.det = α ^ Fintype.card (InfinitePlace F) := by
  have heq : (smulCLE (F := F) α hα).toLinearMap = α • LinearMap.id := by
    ext z w; rfl
  rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi]

lemma isFullRankLattice_map_smulCLE (L : Submodule ℤ (RMComplexSpace F))
    [New.IsFullRankLattice L] (α : ℂ) (hα : α ≠ 0) :
    New.IsFullRankLattice (L.map ((smulCLE (F := F) α hα).toLinearMap.restrictScalars ℤ)) := by
  let Φ := smulCLE (F := F) α hα
  let L' := L.map (Φ.toLinearMap.restrictScalars ℤ)
  have hmem_symm : ∀ y : L', Φ.symm y.1 ∈ L := fun y ↦ by
    rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    have : Φ.symm y.1 = x := by rw [← hxy]; exact Φ.symm_apply_apply x
    rwa [this]
  have hhomeo : L ≃ₜ L' :=
    { toFun := fun x ↦ ⟨Φ x.1, Submodule.mem_map_of_mem x.2⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, hmem_symm y⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr (Φ.continuous.comp continuous_induced_dom)
      continuous_invFun := continuous_induced_rng.mpr (Φ.symm.continuous.comp continuous_induced_dom) }
  have hdisc : DiscreteTopology L' := discreteTopology_iff_isOpen_singleton.mpr fun y ↦ by
    have ho : IsOpen ({hhomeo.symm y} : Set L) := isOpen_discrete _
    have himg : hhomeo '' ({hhomeo.symm y} : Set L) = {y} := by simp
    rw [← himg]; exact hhomeo.isOpenMap _ ho
  have hspan : Submodule.span ℝ (L' : Set (RMComplexSpace F)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : Φ.symm v ∈ Submodule.span ℝ (L : Set (RMComplexSpace F)) := by
      rw [IsZLattice.span_top (K := ℝ) (L := L)]; trivial
    have hmem : Φ (Φ.symm v) ∈
        (Submodule.span ℝ (L : Set (RMComplexSpace F))).map (Φ.toLinearMap.restrictScalars ℝ) :=
      Submodule.mem_map_of_mem hv
    rw [Φ.apply_symm_apply, Submodule.map_span] at hmem
    have hsub : (Φ.toLinearMap.restrictScalars ℝ) '' (L : Set (RMComplexSpace F)) ⊆
        (L' : Set (RMComplexSpace F)) := by
      rintro _ ⟨x, hx, rfl⟩; exact Submodule.mem_map_of_mem hx
    exact Submodule.span_mono hsub hmem
  exact { toDiscreteTopology := hdisc, span_top := hspan }

lemma holomorphicAt_comp_cle {P Q : Type} [New.FinComplexSpace.{0} P]
    [New.FinComplexSpace.{0} Q] {X : Scheme} {φ : P → (Spec ⟨ℂ⟩ ⟶ X)} {w₀ : Q}
    (Ψ : Q →L[ℂ] P) (hφ : New.HolomorphicAt φ (Ψ w₀)) :
    New.HolomorphicAt (fun w ↦ φ (Ψ w)) w₀ := by
  intro U f hf hlands
  obtain ⟨hev, hanal⟩ := hφ hf hlands
  exact ⟨Ψ.continuous.continuousAt.eventually hev, hanal.comp (Ψ.analyticAt w₀)⟩

lemma isHolomorphicImmersionAt_comp_cle {X : Scheme}
    {φ : RMComplexSpace F → (Spec ⟨ℂ⟩ ⟶ X)} {z : RMComplexSpace F}
    (Ψ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F) (hφ : New.IsHolomorphicImmersionAt φ (Ψ z)) :
    New.IsHolomorphicImmersionAt (fun w ↦ φ (Ψ w)) z := by
  refine ⟨holomorphicAt_comp_cle Ψ.toContinuousLinearMap hφ.1, fun v hv ↦ ?_⟩
  have hΨv : New.IsFirstOrderConst φ (Ψ z) (Ψ v) := by
    intro U s hlands
    obtain ⟨hL, hJet⟩ := hv U s hlands
    refine ⟨hL, ?_⟩
    have hanal := (hφ.1 (New.PointFn.isRegularOn_ofSection s) hlands).2
    have hfd : fderiv ℂ (fun w ↦ New.PointFn.ofSection s ⟨ℂ⟩ (φ (Ψ w))) z =
        (fderiv ℂ (fun w ↦ New.PointFn.ofSection s ⟨ℂ⟩ (φ w)) (Ψ z)).comp
          Ψ.toContinuousLinearMap := by
      have h1 : HasFDerivAt (fun w ↦ New.PointFn.ofSection s ⟨ℂ⟩ (φ w))
          (fderiv ℂ (fun w ↦ New.PointFn.ofSection s ⟨ℂ⟩ (φ w)) (Ψ z)) (Ψ z) :=
        hanal.differentiableAt.hasFDerivAt
      exact (h1.comp z Ψ.hasFDerivAt).fderiv
    rw [hfd] at hJet
    exact hJet
  have h0 : Ψ v = 0 := hφ.2 (Ψ v) hΨv
  exact Ψ.injective (h0.trans (map_zero Ψ).symm)

/-- Precomposes a complex uniformisation `u` with `(α⁻¹ : ℂ) • ·` (`α ≠ 0`), so
`u.expMap z = (rescaleUniformisation u α hα).expMap (α • z)`. -/
def rescaleUniformisation {A : Over (Spec ⟨ℂ⟩)} [New.AddObj A]
    (u : New.Uniformisation A (RMComplexSpace F)) (α : ℂ) (hα : α ≠ 0) :
    New.Uniformisation A (RMComplexSpace F) :=
  let Φ := smulCLE (F := F) α hα
  { expMap := u.expMap.comp Φ.symm.toLinearMap.toAddMonoidHom
    lattice := u.lattice.map (Φ.toLinearMap.restrictScalars ℤ)
    isFullRankLattice := isFullRankLattice_map_smulCLE u.lattice α hα
    surjective := u.surjective.comp Φ.symm.surjective
    eq_zero_iff := fun z ↦ by
      constructor
      · intro hz
        rcases Submodule.mem_map.mp hz with ⟨x, hx, hxz⟩
        change u.expMap (Φ.symm z) = 0
        rw [← hxz]
        change u.expMap (Φ.symm (Φ x)) = 0
        rw [Φ.symm_apply_apply]
        exact (u.eq_zero_iff x).mp hx
      · intro hz
        change u.expMap (Φ.symm z) = 0 at hz
        have hmem : Φ.symm z ∈ u.lattice := (u.eq_zero_iff _).mpr hz
        have hmem' : Φ (Φ.symm z) ∈ u.lattice.map (Φ.toLinearMap.restrictScalars ℤ) :=
          Submodule.mem_map_of_mem hmem
        rwa [Φ.apply_symm_apply] at hmem'
    immersive := fun z ↦ by
      have h : New.atGeneric (u.expMap.comp Φ.symm.toLinearMap.toAddMonoidHom) =
          fun w ↦ New.atGeneric u.expMap (Φ.symm w) := by
        funext w; rfl
      rw [h]
      exact isHolomorphicImmersionAt_comp_cle (φ := New.atGeneric u.expMap) Φ.symm
        (u.immersive (Φ.symm z))
    universal := fun γ hγ ↦ by
      obtain ⟨G, hG⟩ := u.universal γ hγ
      exact ⟨Φ.toContinuousLinearMap.comp G, fun w ↦ by
        change u.expMap (Φ.symm (Φ (G w))) = γ w
        rw [Φ.symm_apply_apply]; exact hG w⟩ }

lemma rescaleUniformisation_expMap_smul {A : Over (Spec ⟨ℂ⟩)} [New.AddObj A]
    (u : New.Uniformisation A (RMComplexSpace F)) (α : ℂ) (hα : α ≠ 0) (z : RMComplexSpace F) :
    u.expMap z = (rescaleUniformisation u α hα).expMap (smulCLE (F := F) α hα z) := by
  change u.expMap z = u.expMap ((smulCLE (F := F) α hα).symm (smulCLE (F := F) α hα z))
  rw [(smulCLE (F := F) α hα).symm_apply_apply]

end UniformisationRescale

/-! ### 2. `HodgePullbackFamily.rescale` & `normFactor` Cancellation -/

section FamilyRescale

variable {F : Type} [Field F] [NumberField F]

/-- Rescales every fiber uniformisation `fam.u τ` by a nonzero scalar `α : ℂ`. -/
def rescaleHodgePullbackFamily (fam : HodgePullbackFamily F) (α : ℂ) (hα : α ≠ 0) :
    HodgePullbackFamily F where
  S := fam.S
  A := fam.A
  g := fam.g
  instSmoothA := fam.instSmoothA
  hg := fam.hg
  Y := fam.Y
  instIntY := fam.instIntY
  U := fam.U
  instNonemptyU := fam.instNonemptyU
  sY := fam.sY
  D := fam.D
  p_U := fam.p_U
  h_add := fam.h_add
  u τ := letI := fam.h_add τ; rescaleUniformisation (fam.u τ) α hα
  h0 τ := by
    let _ := fam.h_add τ
    have h := fam.h0 τ
    change (fam.A.baseChange (fam.D.η τ ≫ fam.p_U)).zeroSection =
      ((fam.u τ).expMap ((smulCLE (F := F) α hα).symm 0)).left
    rw [map_zero]; exact h
  h_u_hol z₀ hz₀ := by
    let Ψ : (InfinitePlace F → ℂ) × RMComplexSpace F →L[ℂ]
        (InfinitePlace F → ℂ) × RMComplexSpace F :=
      { toLinearMap :=
          { toFun := fun q ↦ (q.1, α⁻¹ • q.2)
            map_add' := fun _ _ ↦ Prod.ext rfl (smul_add _ _ _)
            map_smul' := fun _ _ ↦ Prod.ext rfl (smul_comm _ _ _) }
        cont := continuous_fst.prodMk ((continuous_const_smul α⁻¹).comp continuous_snd) }
    have hΨ0 : Ψ (z₀, 0) = (z₀, 0) := Prod.ext rfl (smul_zero _)
    have h := fam.h_u_hol z₀ hz₀
    rw [← hΨ0] at h
    exact holomorphicAt_comp_cle
      (φ := fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        let _ := fam.h_add τ
        ((fam.u τ).expMap q.2).left ≫ Limits.pullback.fst fam.A.toOver.hom (fam.D.η τ ≫ fam.p_U))
      Ψ h

/-- Rescaling `fam` by `α ≠ 0` multiplies `fiberTriv₁` by `(α ^ fam.g)⁻¹`. -/
theorem fiberTriv₁_rescale {U' : Scheme.{0}} (ω : InvertibleSheaf U')
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (α : ℂ) (hα : α ≠ 0) (τ : HilbertHalfSpace F) :
    (fiberTriv₁ ω (rescaleHodgePullbackFamily fam α hα) q eω τ).hom =
      (fiberTriv₁ ω fam q eω τ).hom ≫
        ObjectProperty.homMk
          (X := 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
          (Y := 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
          ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ ((α ^ fam.g)⁻¹))) := by
  let _ := fam.h_add τ
  let _ := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
  let Φ := smulCLE (F := F) α hα
  let u₂ := rescaleUniformisation (fam.u τ) α hα
  have h0₂ : (fam.A.baseChange (fam.D.η τ ≫ fam.p_U)).zeroSection = (u₂.expMap 0).left :=
    (rescaleHodgePullbackFamily fam α hα).h0 τ
  have hcomp := hodgeLineComplexIso_comp (fam.h0 τ) h0₂ fam.g fam.hg Φ
    (rescaleUniformisation_expMap_smul (fam.u τ) α hα)
  have hdet : Φ.toLinearMap.det = α ^ fam.g := by
    rw [smulCLE_det, fam.hg]
  rw [hdet] at hcomp
  let mPow : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ (α ^ fam.g)))
  let mInv : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ (α ^ fam.g)⁻¹))
  have hinv_iso :
      (hodgeLineComplexIso u₂ h0₂ fam.g fam.hg).symm.hom =
        (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm.hom ≫ mInv := by
    have hmul : mPow ≫ mInv = 𝟙 (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) := by
      apply ObjectProperty.hom_ext
      change Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of ℂ)).Modules) (toSpecℂ ⊤ (α ^ fam.g)) ≫
          Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of ℂ)).Modules) (toSpecℂ ⊤ (α ^ fam.g)⁻¹) =
        𝟙 _
      rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hα), map_one, Scheme.Modules.globalSectionsSmul_one]
    calc (hodgeLineComplexIso u₂ h0₂ fam.g fam.hg).symm.hom
        = (hodgeLineComplexIso u₂ h0₂ fam.g fam.hg).symm.hom ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = (hodgeLineComplexIso u₂ h0₂ fam.g fam.hg).symm.hom ≫ (mPow ≫ mInv) := by rw [hmul]
      _ = (hodgeLineComplexIso u₂ h0₂ fam.g fam.hg).symm.hom ≫
            (hodgeLineComplexIso u₂ h0₂ fam.g fam.hg).hom ≫
            (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm.hom ≫ mInv := by
            simp only [mPow, hcomp, Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc]
      _ = (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm.hom ≫ mInv := by
            simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]
  dsimp only [fiberTriv₁, Iso.trans_hom]
  simp only [Category.assoc]
  exact congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) hinv_iso

/-- Rescaling `fam` by `α ≠ 0` multiplies `evalViaTriv₁` in weight `k` by `((α ^ fam.g)⁻¹) ^ k`. -/
theorem evalViaTriv₁_rescale {U' : Scheme.{0}} (ω : InvertibleSheaf U')
    (fam : HodgePullbackFamily F) (q : fam.Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (fam.U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (α : ℂ) (hα : α ≠ 0) (τ : HilbertHalfSpace F) (k : ℕ)
    (s : Γ((TauCeti.tensorPow ω k).obj, ⊤)) :
    evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q)
        (fiberTriv₁ ω (rescaleHodgePullbackFamily fam α hα) q eω τ) k s =
      ((α ^ fam.g)⁻¹) ^ k *
        evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q) (fiberTriv₁ ω fam q eω τ) k s := by
  let triv₁ : (InvertibleSheaf.pullback (fam.D.η τ ≫ fam.U.ι ≫ q)).obj ω ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) := fiberTriv₁ ω fam q eω τ
  let triv₂ : (InvertibleSheaf.pullback (fam.D.η τ ≫ fam.U.ι ≫ q)).obj ω ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    fiberTriv₁ ω (rescaleHodgePullbackFamily fam α hα) q eω τ
  have h1 : triv₂.hom = triv₁.hom ≫
      ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ ((α ^ fam.g)⁻¹))) :=
    fiberTriv₁_rescale ω fam q eω α hα τ
  have hpow : (TauCeti.tensorPowMapIso triv₂ k ≪≫ TauCeti.tensorPowUnitIso k).hom =
      (TauCeti.tensorPowMapIso triv₁ k ≪≫ TauCeti.tensorPowUnitIso k).hom ≫
        unitEndPowSpec ((α ^ fam.g)⁻¹) k := by
    dsimp only [Iso.trans_hom]
    rw [TauCeti.tensorPowMapIso_hom, h1, TauCeti.tensorPowMap_comp, Category.assoc,
      tensorPowUnitIso_conj_smul ((α ^ fam.g)⁻¹) k]
    simp only [TauCeti.tensorPowMapIso_hom, Category.assoc]
  change evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q) triv₂ k s =
    ((α ^ fam.g)⁻¹) ^ k * evalViaTriv₁ (fam.D.η τ ≫ fam.U.ι ≫ q) triv₁ k s
  unfold evalViaTriv₁
  let x0 : Γ((Scheme.Modules.pullback (fam.D.η τ ≫ fam.U.ι ≫ q)).obj (TauCeti.tensorPow ω k).obj, ⊤) :=
    (fam.D.η τ ≫ fam.U.ι ≫ q).pullbackSections (TauCeti.tensorPow ω k).obj ⊤ s
  have hmor : eqToHom (InvertibleSheaf.pullback_obj_obj (fam.D.η τ ≫ fam.U.ι ≫ q)
        (TauCeti.tensorPow ω k)).symm ≫
      ((monoidalTensorPowIso (InvertibleSheaf.pullback (fam.D.η τ ≫ fam.U.ι ≫ q)) ω k).hom ≫
        (TauCeti.tensorPowMapIso triv₂ k ≪≫ TauCeti.tensorPowUnitIso k).hom).hom =
      (eqToHom (InvertibleSheaf.pullback_obj_obj (fam.D.η τ ≫ fam.U.ι ≫ q)
        (TauCeti.tensorPow ω k)).symm ≫
        ((monoidalTensorPowIso (InvertibleSheaf.pullback (fam.D.η τ ≫ fam.U.ι ≫ q)) ω k).hom ≫
          (TauCeti.tensorPowMapIso triv₁ k ≪≫ TauCeti.tensorPowUnitIso k).hom).hom) ≫
        (unitEndPowSpec ((α ^ fam.g)⁻¹) k).hom := by
    rw [hpow]; simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  have hval := congrArg (fun φ : (Scheme.Modules.pullback (fam.D.η τ ≫ fam.U.ι ≫ q)).obj
      (TauCeti.tensorPow ω k).obj ⟶ 𝟙_ (Spec (.of ℂ)).Modules ↦ fromUnitSpecℂ (φ.app ⊤ x0)) hmor
  refine hval.trans ?_
  exact fromUnitSpecℂ_unitEndPowSpec ((α ^ fam.g)⁻¹) k _

/-- C3 positive real rescaling factor `N(P.t c)^{-1/(2g)} ∈ ℝ_{>0}`. -/
def normFactorScale (P : PolarizationData F) (c : NarrowClassGroup F) : ℂ :=
  ((((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
    (-(1 : ℝ) / (2 * (Fintype.card (InfinitePlace F) : ℝ))) : ℝ) : ℂ)

lemma normFactorScale_ne_zero (P : PolarizationData F) (c : NarrowClassGroup F) :
    normFactorScale P c ≠ 0 := by
  have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'

/-- `((normFactorScale P c ^ g)⁻¹) ^ k * normFactor P k c = 1`: exact C3 cancellation of
`normFactor P k c = N(P.t c)^{-k/2}` for EVERY weight `k : ℕ` and EVERY prime `p` (incl. `p = 2`). -/
theorem normFactorScale_mul_normFactor (P : PolarizationData F) (c : NarrowClassGroup F)
    {g : ℕ} (hg : Fintype.card (InfinitePlace F) = g) (k : ℕ) :
    (((normFactorScale P c ^ g)⁻¹) ^ k) * normFactor P (k : ℤ) c = 1 := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    rw [← hg]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  unfold normFactorScale normFactor
  rw [hg, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_one]
  congr 1
  rw [← Real.rpow_natCast _ g, ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le,
    ← Real.rpow_natCast _ k, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  have hexp : -(-(1 : ℝ) / (2 * (g : ℝ)) * (g : ℝ)) * (k : ℝ) + -((k : ℤ) : ℝ) / 2 = 0 := by
    have hg0 : (g : ℝ) ≠ 0 := hg_pos.ne'
    push_cast; field_simp; ring
  rw [hexp, Real.rpow_zero]

/-- Uniform `c`-independent positive real discriminant rescaling factor `|disc(F)|^{1/(2g)} ∈ ℝ_{>0}`. -/
def discrScale (F : Type) [Field F] [NumberField F] : ℂ :=
  ((|(NumberField.discr F : ℝ)| ^ ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ))) : ℝ) : ℂ)

lemma discrScale_ne_zero (F : Type) [Field F] [NumberField F] :
    discrScale F ≠ 0 := by
  have hpos : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'

/-- `(discrScale F) ^ [F : ℚ] = √|disc(F)|`, so rescaling by `discrScale F` multiplies
`fiberTriv₁` by `|disc(F)|^{-1/2}` uniformly across all narrow classes `c`. -/
theorem discrScale_pow_finrank (F : Type) [Field F] [NumberField F] :
    (discrScale F) ^ Module.finrank ℚ F = (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) := by
  have hpos : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hg0 : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  unfold discrScale
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
  congr 2
  field_simp

end FamilyRescale

end Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
