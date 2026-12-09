module

public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactDef
import Lib.HilbertModularForms.Geometry.Engine.CodimTwoFiniteFiber
import Lib.HilbertModularForms.Geometry.Engine.RMCuspCharFinite
import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Boundary Codimension ≥ 2 on `M^min` for `[F : ℚ] ≥ 2`

Combines `RMMinCompactDef`, `CodimTwoFiniteFiber`, `RMCuspFiberFiniteness`, and
`RMHalfSpaceImmersion` to prove:
1. `two_le_topologicalKrullDim_genericFiber_rmMinCompact`: for `[F : ℚ] ≥ 2` and a Dedekind base
   `O ↪ ℂ`, the generic fibre of `M^min` over `Spec O` has Krull dimension `≥ 2`;
2. `isClosed_in_fiber_rmMinCompact_boundary`: every point of `ν⁻¹(rmCuspLocus C0)` is closed in
   its fibre over `Spec O`;
3. `two_le_coheight_rmMinCompact_boundary`: every boundary point `x ∈ ν⁻¹(rmCuspLocus C0)` has
   `2 ≤ Order.coheight x` (feeding `HartogsExtension` directly).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField Topology TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma isClosedImmersion_rmNullClosure_proj
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C0 : RMNullClosure P he hn hr hr1 i ιO) :
    IsClosedImmersion (C0.proj ()).left := by
  let Z : Unit → Over (Spec (.of O)) :=
    fun _ ↦ Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))
  let u : ∏ᶜ Z ⟶ Z () := Pi.π Z ()
  have : IsIso u := ⟨⟨Pi.lift fun _ ↦ 𝟙 (Z ()), Pi.hom_ext _ _ fun _ ↦ by simp [u], by simp [u]⟩⟩
  change IsClosedImmersion (C0.incl.left ≫ u.left)
  infer_instance

private lemma isDominant_thetaNullProj
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0) : IsDominant π.left := by
  have := isClosedImmersion_rmNullClosure_proj C0
  have hpt (τ : HilbertHalfSpace F) : (C.point τ).left ≫ π.left = (C0.point τ).left := by
    rw [← cancel_mono (C0.proj ()).left, Category.assoc, ← Over.comp_left, hπ,
      ← Over.comp_left, C.point_comp_proj, ← Over.comp_left, C0.point_comp_proj]
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    C0.isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  exact ⟨(C.point τ).left pt, by simpa [Scheme.Hom.comp_apply] using congrArg (· pt) (hpt τ)⟩

private lemma isDominant_rmMinCompactToNull
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O]
    [TauCeti.Ring.IsUniversallyJapanese O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMNullClosure P he hn hr hr1 i ιO}
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0) :
    IsDominant (rmMinCompactToNull π) := by
  let _ : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  let _ : AlgebraicGeometry.IsIntegral C0.scheme.left := isIntegral_rmNullClosure C C0
  let _ : IsProper π.left := isProper_thetaNullProjection π
  let _ : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  have _ : IsDominant π.left := isDominant_thetaNullProj hπ
  have _ : IsDominant (C.scheme.left.fromSpecStalk (genericPoint C.scheme.left)) :=
    isDominant_fromSpecStalk_genericPoint
  have _ : IsDominant (rmMinCompactGenMap π) := (IsDominant.comp_iff _ _).mpr inferInstance
  let _ : QuasiCompact (rmMinCompactGenMap π) := inferInstance
  let _ : QuasiSeparated (rmMinCompactGenMap π) := inferInstance
  exact Scheme.Hom.isDominant_fromNormalization (rmMinCompactGenMap π)

/-- When `[F : ℚ] ≥ 2` and `ιO : O →+* ℂ` is injective on a Dedekind domain `O`, the generic fibre
of `M^min` over `Spec O` has Krull dimension at least `2`. -/
theorem two_le_topologicalKrullDim_genericFiber_rmMinCompact
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDedekindDomain O] [Countable O]
    [TauCeti.Ring.IsUniversallyJapanese O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (hg : 2 ≤ Module.finrank ℚ F)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π) :
    2 ≤ topologicalKrullDim
      (pullback (rmMinCompactToNull π ≫ C0.scheme.hom)
        ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) : Scheme.{0}) := by
  let S : Scheme.{0} := Spec (.of O); let K := Localization (nonZeroDivisors O)
  let gK : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let s_U : X.U_ab.toScheme ⟶ S := X.U_ab.ι ≫ C.scheme.hom
  obtain ⟨W, hW, hw₀⟩ := exists_isAffineOpen_landsIn (X.ηU X.τ₀)
  let w₀ := rmFinOfHalfSpace X.τ₀
  let φ : (Fin (Module.finrank ℚ F) → ℂ) → (Spec (.of ℂ) ⟶ X.U_ab.toScheme) := fun w ↦ X.ηU (rmHalfSpaceOfFin w)
  have h_w₀_eq : φ w₀ = X.ηU X.τ₀ := by
    have h_eq : rmHalfSpaceOfFin w₀ = X.τ₀ := by
      ext p; simp [w₀, rmHalfSpaceOfFin, rmFinOfHalfSpace, UpperHalfPlane.ofComplex_apply_of_im_pos (X.τ₀ p).im_pos]
    simp [φ, h_eq]
  have hw₀' : LandsIn (φ w₀) W := h_w₀_eq ▸ hw₀
  have h_imm : IsHolomorphicImmersionAt φ w₀ := rmHalfSpace_isHolomorphicImmersionAt P he hn hr hr1 i ιO X X.τ₀
  let B := Γ(X.U_ab.toScheme, W); let ev₀ : B →+* ℂ := (PointFn.evalSection (φ w₀) hw₀').hom
  have _ : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  have _ : IsReduced X.U_ab.toScheme := isReduced_of_isOpenImmersion X.U_ab.ι
  have h_sep : New.IsSeparatingFamily (fun _ : Unit ↦ φ w₀) := ⟨inferInstance, h_w₀_eq ▸ X.τ₀_dense⟩
  have hev₀ : Function.Injective ev₀ := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    have h_ext := h_sep.pointFn_ext (PointFn.isRegularOn_ofSection a) (PointFn.isRegularOn_ofSection (0 : B))
      (fun _ _ ↦ by rw [PointFn.ofSection_eq hw₀', PointFn.ofSection_eq hw₀', map_zero]; exact ha)
      B hW.fromSpec (landsIn_fromSpec hW (𝟙 _))
    rwa [← Category.id_comp hW.fromSpec, ← Spec.map_id, PointFn.ofSection_map_fromSpec, PointFn.ofSection_map_fromSpec] at h_ext
  have _ : IsDomain B := hev₀.isDomain
  let ρ : CommRingCat.of O ⟶ B := Spec.preimage (hW.fromSpec ≫ s_U)
  let _ : Algebra O B := ρ.hom.toAlgebra; have hρ : Spec.map ρ = hW.fromSpec ≫ s_U := Spec.map_preimage _
  have hev₀_comp : ev₀.comp (algebraMap O B) = ιO := RingHom.ext fun o ↦ congrArg
    (fun (f : CommRingCat.of O ⟶ CommRingCat.of ℂ) ↦ f o) (Spec.map_injective (by
      change Spec.map (ρ ≫ PointFn.evalSection (φ w₀) hw₀') = Spec.map (CommRingCat.ofHom ιO)
      rw [Spec.map_comp, hρ, ← Category.assoc, PointFn.map_evalSection_fromSpec hW hw₀',
        show φ w₀ ≫ s_U = Spec.map (CommRingCat.ofHom ιO) from by
          rw [h_w₀_eq]; dsimp only [s_U]; rw [← Category.assoc, X.ηU_eq, (C.point X.τ₀).w]; rfl]))
  have hOB : Function.Injective (algebraMap O B) := fun a b hab ↦ hιO (by rw [← hev₀_comp, RingHom.comp_apply, RingHom.comp_apply, hab])
  have _ : IsProper C.scheme.hom := (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).1
  have _ : LocallyOfFiniteType (Spec.map ρ) := by rw [hρ]; infer_instance
  have _ : Algebra.FiniteType O B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := ρ)).mp (by rw [hρ]; infer_instance)
  have h_near : ∀ᶠ w in nhds w₀, LandsIn (φ w) W := (h_imm.1 (PointFn.isRegularOn_ofSection (0 : B)) hw₀').1
  let δ (v : Fin (Module.finrank ℚ F) → ℂ) (b : B) : ℂ := fderiv ℂ (fun w ↦ PointFn.ofSection b (.of ℂ) (φ w)) w₀ v
  have h_diff (b : B) : DifferentiableAt ℂ (fun w ↦ PointFn.ofSection b (.of ℂ) (φ w)) w₀ :=
    (h_imm.1 (PointFn.isRegularOn_ofSection b) hw₀').2.differentiableAt
  have h_dim_tensor : (2 : WithBot ℕ∞) ≤ ringKrullDim (B ⊗[O] K) := by
    refine le_trans (WithBot.coe_le_coe.mpr (mod_cast hg)) (finrank_le_ringKrullDim_of_deriv hOB ev₀ hev₀ δ ?_ ?_ ?_ ?_ ?_)
    · intro c v w b; simp [δ]
    · intro v a b
      have heq : (fun w ↦ PointFn.ofSection (a + b) (.of ℂ) (φ w)) =ᶠ[nhds w₀]
          fun w ↦ PointFn.ofSection a (.of ℂ) (φ w) + PointFn.ofSection b (.of ℂ) (φ w) := h_near.mono fun w hw ↦ by simp [PointFn.ofSection_eq hw]
      dsimp only [δ]; rw [heq.fderiv_eq]; simp [fderiv_fun_add (h_diff a) (h_diff b)]
    · intro v a b
      have heq : (fun w ↦ PointFn.ofSection (a * b) (.of ℂ) (φ w)) =ᶠ[nhds w₀]
          fun w ↦ PointFn.ofSection a (.of ℂ) (φ w) * PointFn.ofSection b (.of ℂ) (φ w) := h_near.mono fun w hw ↦ by simp [PointFn.ofSection_eq hw]
      dsimp only [δ]; rw [heq.fderiv_eq]; simp [fderiv_fun_mul (h_diff a) (h_diff b), PointFn.ofSection_eq hw₀', ev₀]
    · intro v o
      have hconst : (fun w ↦ PointFn.ofSection (algebraMap O B o) (.of ℂ) (φ w)) =ᶠ[nhds w₀] fun _ ↦ ιO o := h_near.mono fun w hw ↦ by
        dsimp only; rw [PointFn.ofSection_eq hw]
        have hu : ρ ≫ PointFn.evalSection (φ w) hw = CommRingCat.ofHom ιO := Spec.map_injective (by
          rw [Spec.map_comp, hρ, ← Category.assoc, PointFn.map_evalSection_fromSpec hW hw]
          dsimp only [φ, s_U]; rw [← Category.assoc, X.ηU_eq, (C.point (rmHalfSpaceOfFin w)).w]; rfl)
        exact CommRingCat.hom_ext_iff.mp hu |> fun h ↦ RingHom.congr_fun h o
      simp [δ, hconst.fderiv_eq]
    · intro v hv
      obtain ⟨τ, hτ⟩ := h_imm.1.exists_isJet (LinearMap.applyₗ v)
      have hτ_eq : τ = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ w₀ := by
        refine PointFn.point_eq_of_ofSection_eq hW (hτ.landsIn hw₀') (hw₀'.comp _) fun b ↦ ?_
        have hvb : (fderiv ℂ (fun w ↦ PointFn.ofSection b (.of ℂ) (φ w)) w₀) v = 0 := hv b
        rw [hτ.ofSection_eq hw₀' b, LinearMap.applyₗ_apply_apply, ContinuousLinearMap.coe_coe, hvb, TrivSqZeroExt.inr_zero, add_zero]
        simpa [TrivSqZeroExt.algebraMap_eq_inl, specMap] using
          (PointFn.isRegularOn_ofSection b (CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) (φ w₀) hw₀').symm
      rw [hτ_eq] at hτ; exact h_imm.2 v hτ
  have h_dim_BK : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (Spec.map ρ) gK : Scheme.{0}) := by
    let e_spec : (pullback (Spec.map ρ) gK : Scheme.{0}) ≅ Spec (.of (B ⊗[O] K)) := pullbackSpecIso O B K
    rw [e_spec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    change (2 : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum (B ⊗[O] K))
    rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have h_dim_W : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (hW.fromSpec ≫ s_U) gK : Scheme.{0}) := by
    rwa [← (pullbackIsoLeft (hW.fromSpec ≫ s_U) (Spec.map ρ) gK (Iso.refl _) (by simp [hρ])).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have h_dim_Uab : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback s_U gK : Scheme.{0}) :=
    h_dim_W.trans (topologicalKrullDim_pullback_le_of_isOpenImmersion hW.fromSpec s_U gK)
  let V := rmCuspLocusCompl C0; have hV : X.U_ab = π.left ⁻¹ᵁ V := rmOpenAbelianLocus_eq_preimage_cuspLocusCompl X hπ hA3
  let p_fin := π.left.resLE V X.U_ab hV.le
  have _ : IsFinite p_fin := isFinite_thetaNullProj_of_badReductionCusp X hπ hA3
  have hp_over : p_fin ≫ (V.ι ≫ C0.scheme.hom) = s_U := by dsimp [p_fin, s_U]; rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w π]
  have h_dim_V : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (V.ι ≫ C0.scheme.hom) gK : Scheme.{0}) := by
    rw [← hp_over] at h_dim_Uab
    exact h_dim_Uab.trans (topologicalKrullDim_pullback_le_of_isIntegralHom p_fin (V.ι ≫ C0.scheme.hom) gK)
  have h_dim_X0 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback C0.scheme.hom gK : Scheme.{0}) :=
    h_dim_V.trans (topologicalKrullDim_pullback_le_of_isOpenImmersion V.ι C0.scheme.hom gK)
  have h_fin_ν : IsFinite (rmMinCompactToNull π) := (isFinite_and_isProper_rmMinCompact X hπ hA3).1
  have _ : IsDominant (rmMinCompactToNull π) := isDominant_rmMinCompactToNull hπ
  have _ : Surjective (rmMinCompactToNull π) :=
    surjective_of_isDominant_of_isClosed_range _ (rmMinCompactToNull π).isClosedMap.isClosed_range
  let ν_K := pullback.fst (pullback.snd gK C0.scheme.hom) (rmMinCompactToNull π)
  have _ : IsFinite ν_K := inferInstance
  have h_dim_MminK : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback (rmMinCompactToNull π ≫ C0.scheme.hom) gK : Scheme.{0}) := by
    rw [(pullbackCompIso (rmMinCompactToNull π) C0.scheme.hom gK).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact h_dim_X0.trans ((pullbackSymmetry gK C0.scheme.hom).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.le.trans
      (topologicalKrullDim_le_of_isClosedMap_of_surjective ν_K ν_K.isClosedMap (inferInstance : Surjective ν_K).1))
  let e_gK := pullbackIsoBase (rmMinCompactToNull π ≫ C0.scheme.hom) (S.fromSpecStalk (genericPoint S)) gK
    (TauCeti.specFractionRingIsoFunctionField O K)
    (TauCeti.specFractionRingIsoFunctionField_hom_fromSpecStalk O K)
  rw [← e_gK.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact h_dim_MminK

/-- Every point of `M^min` lying over `rmCuspLocus C0` is closed in its fibre over `Spec O`. -/
theorem isClosed_in_fiber_rmMinCompact_boundary
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O]
    [TauCeti.Ring.IsUniversallyJapanese O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π)
    {x y : rmMinCompact π} (hx : rmMinCompactToNull π x ∈ rmCuspLocus C0)
    (hxy : x ⤳ y)
    (hf : (rmMinCompactToNull π ≫ C0.scheme.hom) y = (rmMinCompactToNull π ≫ C0.scheme.hom) x) :
    y = x := by
  have _ : IsFinite (rmMinCompactToNull π) := (isFinite_and_isProper_rmMinCompact X hπ hA3).1
  have _ : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmNullClosure_proj C0
  have hx' : (C0.proj ()).left (rmMinCompactToNull π x) ∈ rmCuspCharLocus O (RMLevelIndex P e (r * r * n)) := hx
  simp only [rmCuspCharLocus, Set.mem_iUnion] at hx'
  obtain ⟨H, _, a, ha⟩ := hx'
  obtain ⟨ι, hι_cl, hι_fin, hι_rng⟩ := exists_finite_closedImmersion_cuspChar O H a
  have hx_rng : (C0.proj ()).left (rmMinCompactToNull π x) ∈ Set.range ι := hι_rng.symm.subset ha
  have hsp_proj := (hxy.map (rmMinCompactToNull π).continuous).map (C0.proj ()).left.continuous
  have ⟨zx, hzx⟩ := hx_rng
  obtain ⟨zy, hzy⟩ := hsp_proj.mem_closed hι_cl.isClosedEmbedding.isClosed_range hx_rng
  have hz_sp : zx ⤳ zy := hι_cl.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp (by simpa [hzx, hzy] using hsp_proj)
  have hz_eq : (ι ≫ prod.snd) zy = (ι ≫ prod.snd) zx := by
    let psnd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O) := prod.snd
    have hw : (C0.proj ()).left ≫ psnd = C0.scheme.hom := (C0.proj ()).w
    change psnd (ι zy) = psnd (ι zx)
    rw [hzy, hzx]; change ((C0.proj ()).left ≫ psnd) (rmMinCompactToNull π y) = ((C0.proj ()).left ≫ psnd) (rmMinCompactToNull π x)
    rw [hw]; exact hf
  have hzy_zx : zy = zx := eq_of_specializes_of_isIntegralHom (ι ≫ prod.snd) hz_sp hz_eq
  have hν_eq : rmMinCompactToNull π y = rmMinCompactToNull π x :=
    (C0.proj ()).left.isClosedEmbedding.injective (by rw [← hzy, ← hzx, hzy_zx])
  exact eq_of_specializes_of_isIntegralHom (rmMinCompactToNull π) hxy hν_eq

/-- **Boundary codimension ≥ 2 on `M^min` (for `[F : ℚ] ≥ 2`)**: every point `x : rmMinCompact π`
lying over the cusp locus `rmCuspLocus C0` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_rmMinCompact_boundary
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDedekindDomain O] [Countable O]
    [TauCeti.Ring.IsUniversallyJapanese O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (hg : 2 ≤ Module.finrank ℚ F)
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hA3 : RMBadReductionCusp X π)
    {x : rmMinCompact π} (hx : rmMinCompactToNull π x ∈ rmCuspLocus C0) :
    2 ≤ Order.coheight x := by
  have _ : AlgebraicGeometry.IsIntegral (rmMinCompact π) := isIntegral_rmMinCompact π
  have hfin_prop := isFinite_and_isProper_rmMinCompact X hπ hA3
  have _ : IsFinite (rmMinCompactToNull π) := hfin_prop.1
  have _ : IsProper (rmMinCompactToNull π ≫ C0.scheme.hom) := hfin_prop.2
  have _ : LocallyOfFiniteType (rmMinCompactToNull π ≫ C0.scheme.hom) := inferInstance
  have _ : IsDominant (rmMinCompactToNull π) := isDominant_rmMinCompactToNull hπ
  have _ : IsDominant C0.scheme.hom := by
    have h_inj_spec : IsDominant (Spec.map (CommRingCat.ofHom ιO)) :=
      ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by simp [(RingHom.injective_iff_ker_eq_bot _).mp hιO])⟩
    have h_comp : (C0.point X.τ₀).left ≫ C0.scheme.hom = Spec.map (CommRingCat.ofHom ιO) :=
      (C0.point X.τ₀).w
    rw [← h_comp] at h_inj_spec
    exact IsDominant.of_comp (C0.point X.τ₀).left C0.scheme.hom
  exact two_le_coheight_of_closed_in_fiber_over_dedekind (rmMinCompactToNull π ≫ C0.scheme.hom)
    (rmMinCompactToNull π ≫ C0.scheme.hom).genericPoint_eq_of_isDominant
    (two_le_topologicalKrullDim_genericFiber_rmMinCompact hιO hg X hπ hA3)
    fun y hxy hf ↦ isClosed_in_fiber_rmMinCompact_boundary X hπ hA3 hx hxy hf

end Lib.HilbertModularForms.Geometry.Engine
