module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenTorsSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartYOrb
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenAbSep
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Auxiliary Definitions and Lemmas for `GeneralSiegelPkg` (`GeneralSiegelPkgAux`)

Defines `FixesOrbitMuAt` and `GenFormalChartSiegelPkg`, plus `finite_orbitK1GenIdx`, holomorphic
helpers for `homogEval`, `orbitK1_point_eq_of_fixesOrbitMuAt`, and `mf_ratio_inv_of_fixesOrbitMuAt`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing MvPolynomial
  NumberField NumberField.InfinitePlace Over Topology TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge New New.PointFn
open scoped Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section GenPkgAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Predicate that `γ` fixes the `ηU`-point and all `muLine` torsion points of every orbit factor
`k` at a single half-space point `τ` (relative to cusp matrix `g_q`). -/
def FixesOrbitMuAt (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (g_q γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) : Prop :=
  ∀ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
    let c_k := orbitClass 𝔫 c₀ k.2
    let X := M.X c_k
    let h_k := orbitElem M 𝔫 c₀ k.1 k.2 * g_q
    X.ηU (h_k • (γ • τ)) = X.ηU (h_k • τ) ∧
    ∀ t : MuTorsIdx P 𝔫 c_k,
      ((X.u (h_k • (γ • τ))).expMap (rmPeriodMap (h_k • (γ • τ)) ![0, muTorsRep t])).left ≫
          (X.toFamily (X.ηU (h_k • (γ • τ)))).left =
        ((X.u (h_k • τ)).expMap (rmPeriodMap (h_k • τ) ![0, muTorsRep t])).left ≫
          (X.toFamily (X.ηU (h_k • τ))).left

/-- General-cusp Siegel chart package on `D` (equipped with `C : GenOrbitChartCompat U 𝔫 o D`). -/
structure GenFormalChartSiegelPkg (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D) (φ : FracHomℂ U.S.OUnr) where
  hdom :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W))
  hint :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    IsIntegrallyClosed (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W))
  hft :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    Algebra.FiniteType ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W))
  Γ_stab : Subgroup (GL (Fin 2) F)
  S :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    letI : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := hdom
    SiegelChartComplexData (F := F) Γ_stab (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W))
  hcore : ∃ M_sub : (Ideal (𝓞 F))⁰, GammaPrincipal P M_sub (orbitBaseClass 𝔫 o) ≤ Γ_stab
  hle_one : Γ_stab ≤ (GammaPrincipal P 1 (orbitBaseClass 𝔫 o)).comap (MulAut.conj C.g_q).toMonoidHom
  hqExp_cleared :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    ∀ b : ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W),
      ∃ (N_b D_b : FormalQSeries F D.M_hi ℂ) (fN_b fD_b : HilbertHalfSpace F → ℂ),
        D_b ≠ 0 ∧ IsConvergentQSeries N_b fN_b ∧ IsConvergentQSeries D_b fD_b ∧
        D_b * (chartQExpℂ D φ b).1.1 = N_b ∧
        (∀ z, S.Δ z ≠ 0 → fD_b z ≠ 0) ∧
        (∀ z, S.Δ z ≠ 0 → fN_b z = fD_b z * S.η z b)
  hη_inv : ∀ γ ∈ Γ_stab, ∀ z, S.Δ z ≠ 0 → S.Δ (γ • z) ≠ 0 ∧ S.η (γ • z) = S.η z
  hscalar_unit_mem : ∀ u : (𝓞 F)ˣ, scalarUnitGL u ∈ Γ_stab
  hstab_fwd : ∀ γ ∈ Γ_stab, ∀ w₀ : InfinitePlace F,
    ∃ τ : HilbertHalfSpace F, ¬ IsAlgebraic ℚ (τ w₀ : ℂ) ∧
      FixesOrbitMuAt U.G 𝔫 (orbitBaseClass 𝔫 o) C.g_q γ τ
  hstab_bwd : ∀ γ ∈ (GammaPrincipal P 1 (orbitBaseClass 𝔫 o)).comap (MulAut.conj C.g_q).toMonoidHom,
    (∀ τ : HilbertHalfSpace F, FixesOrbitMuAt U.G 𝔫 (orbitBaseClass 𝔫 o) C.g_q γ τ) →
    γ ∈ Γ_stab

lemma finite_orbitK1GenIdx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Finite (OrbitK1GenIdx M 𝔫 c₀) := by
  let T := (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      OrbitΩ M (orbitClass 𝔫 c₀ j.2) → OrbitT M (orbitClass 𝔫 c₀ j.2)) ⊕
    ((OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ⊕
      (Σ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2) × OrbitT M (orbitClass 𝔫 c₀ j.2)))
  let f : OrbitK1GenIdx M 𝔫 c₀ → T
    | .ab j g => Sum.inl ⟨j, g⟩
    | .abInv j => Sum.inr (Sum.inl j)
    | .tors j t s => Sum.inr (Sum.inr ⟨j, t, s⟩)
  have hf : Function.Injective f := by
    rintro (⟨j₁, g₁⟩ | ⟨j₁⟩ | ⟨j₁, t₁, s₁⟩) (⟨j₂, g₂⟩ | ⟨j₂⟩ | ⟨j₂, t₂, s₂⟩) h <;>
      dsimp only [f] at h <;> cases h <;> rfl
  exact Finite.of_injective f hf

lemma isHolomorphic_comp_smul {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {f : HilbertHalfSpace F → ℂ} (hf : IsHolomorphic f) :
    IsHolomorphic (fun τ ↦ f (γ • τ)) :=
  (hf.slash 0 hγ).congr fun _ _ ↦ by simp [slash, automorphyFactor, detNormFactor]

omit [NumberField.IsTotallyReal F] in
lemma isHolomorphic_pow {f : HilbertHalfSpace F → ℂ} (hf : IsHolomorphic f) (n : ℕ) :
    IsHolomorphic (fun τ ↦ f τ ^ n) := by
  induction n with
  | zero => simpa using isHolomorphic_const (F := F) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

omit [NumberField.IsTotallyReal F] in
lemma isHolomorphic_homogEval {ι : Type*} (d : ℕ)
    {fD : HilbertHalfSpace F → ℂ} {fN : ι → HilbertHalfSpace F → ℂ}
    (hD : IsHolomorphic fD) (hN : ∀ i, IsHolomorphic (fN i)) (Q : MvPolynomial ι ℂ) :
    IsHolomorphic (fun τ ↦ homogEval (RingHom.id ℂ) d (fD τ) (fun i ↦ fN i τ) Q) := by
  classical
  have hprod (s : Finset ι) (g : ι → HilbertHalfSpace F → ℂ) (hg : ∀ i ∈ s, IsHolomorphic (g i)) :
      IsHolomorphic (fun τ ↦ ∏ i ∈ s, g i τ) := by
    induction s using Finset.induction with
    | empty => simpa using isHolomorphic_const (F := F) 1
    | @insert a s ha ih =>
      simpa only [Finset.prod_insert ha] using
        (hg a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hsum (s : Finset (ι →₀ ℕ)) (g : (ι →₀ ℕ) → HilbertHalfSpace F → ℂ)
      (hg : ∀ a ∈ s, IsHolomorphic (g a)) : IsHolomorphic (fun τ ↦ ∑ a ∈ s, g a τ) := by
    induction s using Finset.induction with
    | empty => simpa using isHolomorphic_const (F := F) 0
    | @insert a s ha ih =>
      exact ((hg a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))).congr fun _ _ ↦ by
          simp [Finset.sum_insert ha]
  dsimp only [homogEval, RingHom.id_apply]
  exact hsum Q.support _ fun (m : ι →₀ ℕ) _ ↦
    ((isHolomorphic_const (Q.coeff m)).mul
      (hprod m.support _ fun i _ ↦ isHolomorphic_pow (hN i) _)).mul (isHolomorphic_pow hD _)

lemma fn_ne_zero_of_series_ne_zero {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {S : FormalQSeries F M ℂ} {f : HilbertHalfSpace F → ℂ}
    (hc : IsConvergentQSeries S f) (hS : S ≠ 0) : f ≠ 0 := fun h0 ↦ hS <|
  formalQSeries_eq_zero_of_isConvergentQSeries_nhd (φ := RingHom.id ℂ) Function.injective_id
    (by rw [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) S = S from
      FormalQSeries.ext (funext fun _ ↦ rfl)]; exact hc)
    (τ₀ := fun _ ↦ UpperHalfPlane.I) (Filter.Eventually.of_forall fun _ ↦ congrFun h0 _)

lemma orbitK1_point_eq_of_fixesOrbitMuAt
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q γ : GL (Fin 2) F} {τ : HilbertHalfSpace F}
    (hfix : FixesOrbitMuAt M 𝔫 c₀ g_q γ τ) :
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_q • (γ • τ))).left =
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ)).left := by
  let _ : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  refine congrArg Over.Hom.left ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).hom_ext fun i ↦ ?_)
  rw [(orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point_comp_proj,
    (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point_comp_proj]
  apply OverMorphism.ext
  rcases i with k | ⟨k, ⟨_, ⟨t, rfl⟩⟩⟩
  · change (M.X (orbitClass 𝔫 c₀ k.2)).ηU (orbitElem M 𝔫 c₀ k.1 k.2 • (g_q • (γ • τ))) =
      (M.X (orbitClass 𝔫 c₀ k.2)).ηU (orbitElem M 𝔫 c₀ k.1 k.2 • (g_q • τ))
    rw [← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q (γ • τ),
      ← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q τ]; exact (hfix k).1
  · have _ : IsClosedImmersion (rmMTorsionι (M.X (orbitClass 𝔫 c₀ k.2)) (torsNorm_ne_zero 𝔫)).left :=
      isClosedImmersion_rmMTorsionι _ _
    refine (cancel_mono (rmMTorsionι (M.X (orbitClass 𝔫 c₀ k.2)) (torsNorm_ne_zero 𝔫)).left).1 ?_
    change (rmTorsionComplexPt M 𝔫 _ (muTorsToTorsIdx P 𝔫 _ t) _).left ≫ _ =
      (rmTorsionComplexPt M 𝔫 _ (muTorsToTorsIdx P 𝔫 _ t) _).left ≫ _
    rw [rmTorsionComplexPt_comp_ι, rmTorsionComplexPt_comp_ι,
      expMap_torsIdxRep_muTors, expMap_torsIdxRep_muTors,
      ← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q (γ • τ),
      ← gl2_mul_smul (orbitElem M 𝔫 c₀ k.1 k.2) g_q τ]
    exact (hfix k).2 t

lemma mf_ratio_inv_of_fixesOrbitMuAt
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} {ch : OrbitK1ChartData U.G 𝔫 c₀}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ ch cp M_core c_star)
    {γ : GL (Fin 2) F} (hγ_pos : γ ∈ GL2Plus F)
    (hfix : ∀ τ, FixesOrbitMuAt U.G 𝔫 c₀ g_q γ τ)
    (idx : OrbitK1GenIdx U.G 𝔫 c₀) (τ : HilbertHalfSpace F) :
    mf.numFn idx (γ • τ) * mf.denFn idx τ = mf.numFn idx τ * mf.denFn idx (γ • τ) := by
  let Φ (z : InfinitePlace F → ℂ) : ℂ :=
    let τ' := fun w ↦ UpperHalfPlane.ofComplex (z w)
    mf.numFn idx (γ • τ') * mf.denFn idx τ' - mf.numFn idx τ' * mf.denFn idx (γ • τ')
  have hΦ_hol : IsHolomorphic (fun τ' ↦
      mf.numFn idx (γ • τ') * mf.denFn idx τ' - mf.numFn idx τ' * mf.denFn idx (γ • τ')) :=
    ((isHolomorphic_comp_smul hγ_pos (mf.hnum_mod idx).1).mul (mf.hden_mod idx).1).sub
      ((mf.hnum_mod idx).1.mul (isHolomorphic_comp_smul hγ_pos (mf.hden_mod idx).1))
  have hΦ_an : AnalyticOnNhd ℂ Φ (halfSpaceSet F) := fun _ hz ↦
    hΦ_hol.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hz)
  have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
  have hev : Φ =ᶠ[𝓝 (fun w ↦ ((g_q⁻¹ • ch.τ₀ : HilbertHalfSpace F) w : ℂ))] 0 := by
    filter_upwards [eventually_landsIn_W_K1 U 𝔫 c₀ hg_pos ch] with z hL
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hpt := orbitK1_point_eq_of_fixesOrbitMuAt U.G 𝔫 c₀ (hfix τ')
    have hLγ : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • (γ • τ'))).left ch.W_K1 :=
      hpt.symm ▸ hL
    have he1 := ch.hπ_K1_eval_scale 1 (g_q • (γ • τ')) (by rwa [hone, Category.comp_id]) (MvPolynomial.X idx)
    have he2 := ch.hπ_K1_eval_scale 1 (g_q • τ') (by rwa [hone, Category.comp_id]) (MvPolynomial.X idx)
    rw [hone, Category.comp_id, MvPolynomial.eval₂_X] at he1 he2
    have hval : orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 (g_q • (γ • τ')) idx =
        orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 (g_q • τ') idx := by
      rw [← he1, ← he2, hpt]
    dsimp only [Φ, Pi.zero_apply]
    rw [(mf.heval idx (γ • τ') hLγ).2, (mf.heval idx τ' hL).2, hval]; ring
  have hzero := hΦ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isConnected_halfSpaceSet.isPreconnected (fun w ↦ ((g_q⁻¹ • ch.τ₀) w).im_pos) hev
    (fun w ↦ (τ w).im_pos)
  have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  simpa only [Φ, hτ_eq, Pi.zero_apply, sub_eq_zero] using hzero

end GenPkgAux

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
