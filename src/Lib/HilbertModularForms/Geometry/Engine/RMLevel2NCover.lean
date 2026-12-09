module

public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import Lib.General.Geometry.SmoothnessCriterion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.LineBundle.Germ
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Regular

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Opposite Over Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
  New.Variety TauCeti TauCeti.AlgebraicGeometry
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section ComplexUniformisation
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] {O : Type} [CommRing O] (ιO : O →+* ℂ) {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)

/-- Holomorphy of `z ↦ X.ηU (ofComplex ∘ z)` at any point `τ : ℍ^F`. -/
lemma rmHalfSpace_holomorphicAt (τ : HilbertHalfSpace F) : HolomorphicAt (fun z : InfinitePlace F → ℂ ↦ X.ηU (fun p ↦ UpperHalfPlane.ofComplex (z p))) (fun p ↦ (τ p : ℂ)) := by
  let eBack : (InfinitePlace F → ℂ) →L[ℂ] (Fin (Module.finrank ℚ F) → ℂ) := ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℂ) (rmPlaceEquiv F k)
  rw [show (fun z : InfinitePlace F → ℂ ↦ X.ηU (fun p ↦ UpperHalfPlane.ofComplex (z p))) = fun z ↦ X.ηU (rmHalfSpaceOfFin (eBack z)) from funext fun z ↦ congrArg X.ηU (funext fun p ↦ by simp [rmHalfSpaceOfFin, eBack])]
  exact (rmHalfSpace_isHolomorphicImmersionAt P he hn hr hr1 i ιO X τ).1.comp (g := eBack) (v₀ := fun p ↦ (τ p : ℂ)) (eBack.analyticAt _)

/-- Local holomorphic coordinates and analytic openness of `ℍ^F → U_ab(ℂ)` at any `τ₀ : ℍ^F` in a smooth open `V ⊆ X.U_ab` of relative dimension `g = [F : ℚ]`. -/
theorem rmHalfSpace_isOpenMap_analytic (τ₀ : HilbertHalfSpace F) (V : X.U_ab.toScheme.Opens) (hV : LandsIn (X.ηU τ₀) V) [SmoothOfRelativeDimension (Module.finrank ℚ F) (V.ι ≫ X.U_ab.ι ≫ C.scheme.hom)] :
    ∃ (W : X.U_ab.toScheme.Opens) (z : Fin (Module.finrank ℚ F) → Γ(X.U_ab.toScheme, W)) (D : (Fin (Module.finrank ℚ F) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℚ F) → ℂ)),
      LandsIn (X.ηU τ₀) W ∧ let Z : (Fin (Module.finrank ℚ F) → ℂ) → (Fin (Module.finrank ℚ F) → ℂ) := fun w k ↦ ofSection (z k) (.of ℂ) (X.ηU (rmHalfSpaceOfFin w))
      AnalyticAt ℂ Z (rmFinOfHalfSpace τ₀) ∧ HasStrictFDerivAt Z (D : (Fin (Module.finrank ℚ F) → ℂ) →L[ℂ] (Fin (Module.finrank ℚ F) → ℂ)) (rmFinOfHalfSpace τ₀) ∧ Filter.map Z (nhds (rmFinOfHalfSpace τ₀)) = nhds (Z (rmFinOfHalfSpace τ₀)) := by
  let g := Module.finrank ℚ F; let sV : V.toScheme ⟶ Spec (.of O) := V.ι ≫ X.U_ab.ι ≫ C.scheme.hom
  let pt₀ : Spec (.of ℂ) ⟶ V.toScheme := IsOpenImmersion.lift V.ι (X.ηU τ₀) (by rw [Scheme.Opens.range_ι]; rintro _ ⟨_, rfl⟩; exact hV trivial)
  have hpt₀ : pt₀ ≫ V.ι = X.ηU τ₀ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨U, _, W₀, hW₀, hxW₀, eUW, hsm⟩ := SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := g) (f := sV) (pt₀ (IsLocalRing.closedPoint ℂ))
  obtain ⟨ψ, hψC, hψ_et⟩ := hsm.exists_etale_mvPolynomial; let W : X.U_ab.toScheme.Opens := V.ι ''ᵁ W₀; have hW_aff : IsAffineOpen W := hW₀.image_of_isOpenImmersion V.ι
  have hηW : LandsIn (X.ηU τ₀) W := landsIn_iff_mem.mpr ⟨_, hxW₀, by change (pt₀ ≫ V.ι) _ = _; rw [hpt₀]⟩
  let eW : Γ(X.U_ab.toScheme, W) ≅ Γ(V.toScheme, W₀) := V.ι.appIso W₀; let z : Fin g → Γ(X.U_ab.toScheme, W) := fun k ↦ eW.inv (ψ (MvPolynomial.X k))
  let ev (s : Γ(X.U_ab.toScheme, W)) (w : Fin g → ℂ) : ℂ := ofSection s (.of ℂ) (X.ηU (rmHalfSpaceOfFin w)); let Z : (Fin g → ℂ) → (Fin g → ℂ) := fun w k ↦ ev (z k) w; let w₀ := rmFinOfHalfSpace τ₀
  have h_w₀ : rmHalfSpaceOfFin w₀ = τ₀ := funext fun p ↦ by simp [w₀, rmHalfSpaceOfFin, rmFinOfHalfSpace, UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ p).im_pos]
  have hηW₀ : LandsIn (X.ηU (rmHalfSpaceOfFin w₀)) W := by rwa [h_w₀]
  have h_imm := rmHalfSpace_isHolomorphicImmersionAt P he hn hr hr1 i ιO X τ₀
  have hZ_an : AnalyticAt ℂ Z w₀ := AnalyticAt.pi fun k ↦ (h_imm.1 (isRegularOn_ofSection (z k)) hηW₀).2; have hZ_strict : HasStrictFDerivAt Z (fderiv ℂ Z w₀) w₀ := hZ_an.hasStrictFDerivAt
  have h_inj : Function.Injective (fderiv ℂ Z w₀) := (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
    let A := MvPolynomial (Fin g) Γ(Spec (.of O), U); let : Algebra A Γ(X.U_ab.toScheme, W) := (eW.inv.hom.comp ψ).toAlgebra
    have : Algebra.FormallyUnramified A Γ(X.U_ab.toScheme, W) := (RingHom.Etale.stableUnderComposition _ _ hψ_et (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso eW.inv))).formallyUnramified
    have h_near : ∀ᶠ w in nhds w₀, LandsIn (X.ηU (rmHalfSpaceOfFin w)) W := (h_imm.1 (isRegularOn_ofSection (0 : Γ(X.U_ab.toScheme, W))) hηW₀).1
    have h_fderiv_z (k : Fin g) : fderiv ℂ (ev (z k)) w₀ v = 0 := by
      have hpr := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) k).hasFDerivAt.comp w₀ hZ_strict.hasFDerivAt).fderiv
      change fderiv ℂ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g ↦ ℂ) k) ∘ Z) w₀ v = 0; rw [hpr, ContinuousLinearMap.comp_apply, hv, map_zero]
    have h_fderiv_A (P₀ : A) : fderiv ℂ (ev (algebraMap A Γ(X.U_ab.toScheme, W) P₀)) w₀ v = 0 := by
      induction P₀ using MvPolynomial.induction_on with
      | C a =>
        have h_eq : ev (algebraMap A Γ(X.U_ab.toScheme, W) (MvPolynomial.C a)) =ᶠ[nhds w₀] fun _ ↦ ofSection a (.of ℂ) (Spec.map (CommRingCat.ofHom ιO)) := h_near.mono fun w hw ↦ by
          have hwV : LandsIn (X.ηU (rmHalfSpaceOfFin w)) V := by rw [← Scheme.Opens.opensRange_ι V]; exact hw.mono (V.ι.image_le_opensRange W₀)
          let ptw : Spec (.of ℂ) ⟶ V.toScheme := IsOpenImmersion.lift V.ι (X.ηU (rmHalfSpaceOfFin w)) (by rw [Scheme.Opens.range_ι]; rintro _ ⟨_, rfl⟩; exact hwV trivial)
          have hptw : ptw ≫ V.ι = X.ηU (rmHalfSpaceOfFin w) := IsOpenImmersion.lift_fac _ _ _
          have hw₀ : LandsIn ptw W₀ := landsIn_iff_mem.mpr <| by
            obtain ⟨y, hy, hy_eq⟩ := landsIn_iff_mem.mp hw
            have hptw_ap : V.ι (ptw (IsLocalRing.closedPoint (CommRingCat.of ℂ))) = X.ηU (rmHalfSpaceOfFin w) (IsLocalRing.closedPoint (CommRingCat.of ℂ)) := congrArg (fun f : Spec (.of ℂ) ⟶ X.U_ab.toScheme ↦ f (IsLocalRing.closedPoint (CommRingCat.of ℂ))) hptw
            exact (V.ι.isOpenEmbedding.injective (hy_eq.trans hptw_ap.symm)) ▸ hy
          have hsec : algebraMap A Γ(X.U_ab.toScheme, W) (MvPolynomial.C a) = eW.inv (sV.appLE U W₀ eUW a) := by change eW.inv ((ψ.comp MvPolynomial.C) a) = _; rw [hψC]
          have happ : V.ι.appLE W W₀ (V.ι.preimage_image_eq W₀).ge (eW.inv (sV.appLE U W₀ eUW a)) = sV.appLE U W₀ eUW a := by rw [← V.ι.appIso_hom' W₀]; exact ConcreteCategory.congr_hom eW.inv_hom_id _
          dsimp only [ev]; rw [hsec, ← hptw, ← ofSection_appLE V.ι (V.ι.preimage_image_eq W₀).ge _ hw₀, happ, ofSection_appLE sV eUW a hw₀, show ptw ≫ sV = Spec.map (CommRingCat.ofHom ιO) by dsimp only [sV]; rw [← Category.assoc, hptw, ← Category.assoc, X.ηU_eq]; exact (C.point _).w]
        rw [h_eq.fderiv_eq]; simp
      | add p q hp hq =>
        have h_eq : ev (algebraMap A Γ(X.U_ab.toScheme, W) (p + q)) =ᶠ[nhds w₀] fun w ↦ ev (algebraMap A Γ(X.U_ab.toScheme, W) p) w + ev (algebraMap A Γ(X.U_ab.toScheme, W) q) w := h_near.mono fun w hw ↦ by dsimp only [ev]; rw [map_add, ofSection_eq hw, map_add, ← ofSection_eq hw, ← ofSection_eq hw]
        rw [h_eq.fderiv_eq, fderiv_fun_add (h_imm.1 (isRegularOn_ofSection (algebraMap A Γ(X.U_ab.toScheme, W) p)) hηW₀).2.differentiableAt (h_imm.1 (isRegularOn_ofSection (algebraMap A Γ(X.U_ab.toScheme, W) q)) hηW₀).2.differentiableAt]; simp only [_root_.add_apply]; exact (congrArg₂ (· + ·) hp hq).trans (add_zero 0)
      | mul_X p k hp =>
        have h_eq : ev (algebraMap A Γ(X.U_ab.toScheme, W) (p * MvPolynomial.X k)) =ᶠ[nhds w₀] fun w ↦ ev (algebraMap A Γ(X.U_ab.toScheme, W) p) w * ev (z k) w := h_near.mono fun w hw ↦ by dsimp only [ev]; rw [map_mul, ofSection_eq hw, map_mul, ← ofSection_eq hw, ← ofSection_eq hw]; rfl
        rw [h_eq.fderiv_eq, fderiv_fun_mul (h_imm.1 (isRegularOn_ofSection (algebraMap A Γ(X.U_ab.toScheme, W) p)) hηW₀).2.differentiableAt (h_imm.1 (isRegularOn_ofSection (z k)) hηW₀).2.differentiableAt]; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]; exact (congrArg₂ (· + ·) (congrArg (_ * ·) (h_fderiv_z k)) (congrArg (_ * ·) hp)).trans (by ring)
    obtain ⟨τ, hτ⟩ := h_imm.1.exists_isJet (M := ℂ) (LinearMap.applyₗ v); suffices τ = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ X.ηU (rmHalfSpaceOfFin w₀) from h_imm.2 v (by rwa [this] at hτ)
    obtain ⟨θ, rfl⟩ : ∃ θ : Γ(X.U_ab.toScheme, W) ⟶ CommRingCat.of (TrivSqZeroExt ℂ ℂ), Spec.map θ ≫ hW_aff.fromSpec = τ := landsIn_opensRange.1 (hW_aff.opensRange_fromSpec.symm ▸ hτ.landsIn hηW₀)
    have hθ_snd (a : A) : (θ (algebraMap A Γ(X.U_ab.toScheme, W) a)).snd = 0 := by
      have hjet := hτ.ofSection_eq hηW₀ (algebraMap A Γ(X.U_ab.toScheme, W) a); rw [ofSection_map_fromSpec] at hjet
      rw [congrArg TrivSqZeroExt.snd hjet]; simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, LinearMap.applyₗ_apply_apply]; exact h_fderiv_A a
    rw [← hτ.fst_comp]; conv_lhs => rw [show θ = CommRingCat.ofHom ((TrivSqZeroExt.inlHom ℂ ℂ).comp ((TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp θ.hom)) from CommRingCat.hom_ext (eq_inl_comp_fst_of_formallyUnramified θ.hom hθ_snd)]
    simp [specMap, Spec.map_comp]
  let D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ) := ((fderiv ℂ Z w₀).toLinearMap.linearEquivOfInjective h_inj rfl).toContinuousLinearEquiv
  have hD : (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) = fderiv ℂ Z w₀ := by ext v; rfl
  exact ⟨W, z, D, hηW, hZ_an, hD ▸ hZ_strict, (hD ▸ hZ_strict).map_nhds_eq_of_equiv⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma eq_zero_of_ofSection_eq_zero_of_sep {Y : Scheme.{0}} [IsReduced Y] {U : Y.Opens} {η : Spec (.of ℂ) ⟶ Y} (hη : IsDenseFamily fun _ : Unit ↦ η) (hU : LandsIn η U) {s : Γ(Y, U)} (hs : ofSection s (.of ℂ) η = 0) : s = 0 := by
  have hsep : IsSeparatingFamily fun _ : Unit ↦ η := ⟨inferInstance, hη⟩
  refine Y.sheaf.eq_of_locally_eq' (fun V : {V : Y.Opens // IsAffineOpen V ∧ V ≤ U} ↦ V.1) U (fun V ↦ homOfLE V.2.2) (fun x hx ↦ by obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen; exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV, hVU⟩, hxV⟩) s 0 fun V ↦ ?_
  have hV_l : LandsIn V.2.1.fromSpec V.1 := by simpa using landsIn_fromSpec V.2.1 (𝟙 _)
  have h_ext := hsep.pointFn_ext (isRegularOn_ofSection s) (isRegularOn_ofSection (0 : Γ(Y, U))) (fun _ _ ↦ by rw [hs, ofSection_eq hU, map_zero]) Γ(Y, V.1) V.2.1.fromSpec (hV_l.mono V.2.2)
  have hev (r : Γ(Y, U)) : ofSection r Γ(Y, V.1) V.2.1.fromSpec = Y.presheaf.map (homOfLE V.2.2).op r := by rw [← ofSection_map (s := r) (homOfLE V.2.2).op hV_l]; simpa using ofSection_map_fromSpec V.2.1 (Y.presheaf.map (homOfLE V.2.2).op r) (𝟙 Γ(Y, V.1))
  change Y.presheaf.map (homOfLE V.2.2).op s = Y.presheaf.map (homOfLE V.2.2).op 0; rwa [hev, hev] at h_ext

/-- Evaluation of regular functions on `W ⊆ X.U_ab` containing `X.ηU(ℍ^F)` is an injective ring map. -/
theorem rmEvalOpenRingHom_injective (W : X.U_ab.toScheme.Opens) (hW : ∀ τ : HilbertHalfSpace F, LandsIn (X.ηU τ) W) :
    ∃ ev : Γ(X.U_ab.toScheme, W) →+* HolomorphicHalfSpaceRing F, Function.Injective ev ∧ ∀ s τ, (ev s).1 τ = ofSection s (.of ℂ) (X.ηU τ) := by
  have hhol (s : Γ(X.U_ab.toScheme, W)) : IsHolomorphic (fun τ ↦ ofSection s (.of ℂ) (X.ηU τ)) := fun z hz ↦ by
    let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p); have hz_eq : (fun p ↦ (τ p : ℂ)) = z := funext fun p ↦ by simp [τ, UpperHalfPlane.ofComplex_apply_of_im_pos (hz p)]
    exact (hz_eq ▸ ((rmHalfSpace_holomorphicAt P he hn hr hr1 i ιO X τ) (isRegularOn_ofSection s) (by simpa [hz_eq] using hW τ)).2).differentiableAt.differentiableWithinAt
  have : IsReduced X.U_ab.toScheme := have : IsReduced C.scheme.left := C.isSeparatingFamily.1; isReduced_of_isOpenImmersion X.U_ab.ι
  let ev : Γ(X.U_ab.toScheme, W) →+* HolomorphicHalfSpaceRing F :=
    { toFun := fun s ↦ ⟨fun τ ↦ ofSection s (.of ℂ) (X.ηU τ), hhol s⟩, map_one' := Subtype.ext <| funext fun τ ↦ by simp [ofSection_eq (hW τ)]
      map_mul' := fun _ _ ↦ Subtype.ext <| funext fun τ ↦ by simp [ofSection_eq (hW τ)], map_zero' := Subtype.ext <| funext fun τ ↦ by simp [ofSection_eq (hW τ)], map_add' := fun _ _ ↦ Subtype.ext <| funext fun τ ↦ by simp [ofSection_eq (hW τ)] }
  exact ⟨ev, (injective_iff_map_eq_zero ev).mpr fun s hs ↦ eq_zero_of_ofSection_eq_zero_of_sep X.τ₀_dense (hW X.τ₀) (congrFun (congrArg Subtype.val hs) X.τ₀), fun _ _ ↦ rfl⟩

/-- Evaluation of global sections of an invertible sheaf `ℒ` on an integral `ℂ`-scheme `Y` along `j : X.U_ab ↪ Y` gives an **injective `ℂ`-linear map** `Γ(ℒ.obj, ⊤) →ₗ[ℂ] HolomorphicHalfSpaceRing F`. -/
theorem rm_eval_section_holomorphic_and_injective {Y : Scheme.{0}} [IsIntegral Y] (sY : Y ⟶ Spec (.of ℂ)) (j : X.U_ab.toScheme ⟶ Y) [IsOpenImmersion j]
    (hη_over : ∀ τ : HilbertHalfSpace F, (X.ηU τ ≫ j) ≫ sY = 𝟙 (Spec (.of ℂ))) (ℒ : InvertibleSheaf Y) {ι : Type*} (U : ι → Y.Opens)
    (htriv : ∀ k : ι, _root_.SheafOfModules.free (R := Y.ringCatSheaf.over (U k)) PUnit ≅ ℒ.obj.over (U k)) (hcov : ∀ τ : HilbertHalfSpace F, ∃ k : ι, LandsIn (X.ηU τ ≫ j) (U k)) (frame : ι → HilbertHalfSpace F → ℂ)
    (hframe_hol : ∀ (k : ι) (τ : HilbertHalfSpace F), LandsIn (X.ηU τ ≫ j) (U k) → DifferentiableAt ℂ (fun z : InfinitePlace F → ℂ ↦ frame k fun p ↦ UpperHalfPlane.ofComplex (z p)) (fun p ↦ (τ p : ℂ)))
    (hframe_ne : ∀ (k : ι) (τ : HilbertHalfSpace F), LandsIn (X.ηU τ ≫ j) (U k) → frame k τ ≠ 0)
    (hcompat : ∀ (s : Γ(ℒ.obj, ⊤)) (k₁ k₂ : ι) (τ : HilbertHalfSpace F), LandsIn (X.ηU τ ≫ j) (U k₁) → LandsIn (X.ηU τ ≫ j) (U k₂) →
      ofSection (Scheme.Modules.trivializationCoordinate ℒ.obj (htriv k₁) (𝟙 (U k₁)) (ℒ.obj.presheaf.map (U k₁).leTop.op s)) (.of ℂ) (X.ηU τ ≫ j) * frame k₁ τ = ofSection (Scheme.Modules.trivializationCoordinate ℒ.obj (htriv k₂) (𝟙 (U k₂)) (ℒ.obj.presheaf.map (U k₂).leTop.op s)) (.of ℂ) (X.ηU τ ≫ j) * frame k₂ τ) :
    letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩; letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤
    ∃ ev : Γ(ℒ.obj, ⊤) →ₗ[ℂ] HolomorphicHalfSpaceRing F, Function.Injective ev ∧ ∀ (s : Γ(ℒ.obj, ⊤)) (k : ι) (τ : HilbertHalfSpace F), LandsIn (X.ηU τ ≫ j) (U k) →
      (ev s).1 τ = ofSection (Scheme.Modules.trivializationCoordinate ℒ.obj (htriv k) (𝟙 (U k)) (ℒ.obj.presheaf.map (U k).leTop.op s)) (.of ℂ) (X.ηU τ ≫ j) * frame k τ := by
  let : Y.Over (Spec (.of ℂ)) := ⟨sY⟩; let : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤
  let coord (k : ι) (s : Γ(ℒ.obj, ⊤)) : Γ(Y, U k) := Scheme.Modules.trivializationCoordinate ℒ.obj (htriv k) (𝟙 (U k)) (ℒ.obj.presheaf.map (U k).leTop.op s)
  let val (s : Γ(ℒ.obj, ⊤)) (τ : HilbertHalfSpace F) : ℂ := ofSection (coord (hcov τ).choose s) (.of ℂ) (X.ηU τ ≫ j) * frame (hcov τ).choose τ
  have hval_eq (s : Γ(ℒ.obj, ⊤)) (k : ι) (τ : HilbertHalfSpace F) (hτ : LandsIn (X.ηU τ ≫ j) (U k)) : val s τ = ofSection (coord k s) (.of ℂ) (X.ηU τ ≫ j) * frame k τ := hcompat s (hcov τ).choose k τ (hcov τ).choose_spec hτ
  have hval_hol (s : Γ(ℒ.obj, ⊤)) : IsHolomorphic (val s) := fun z hz ↦ by
    let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p); have hz_eq : (fun p ↦ (τ p : ℂ)) = z := funext fun p ↦ by simp [τ, UpperHalfPlane.ofComplex_apply_of_im_pos (hz p)]
    obtain ⟨k, hk⟩ := hcov τ; obtain ⟨h_near, han⟩ := (rmHalfSpace_holomorphicAt P he hn hr hr1 i ιO X τ).comp_hom j (isRegularOn_ofSection (coord k s)) (by simpa [hz_eq] using hk)
    exact (((hz_eq ▸ han).differentiableAt.mul (hz_eq ▸ hframe_hol k τ hk)).congr_of_eventuallyEq ((hz_eq ▸ h_near).mono fun z' hz' ↦ hval_eq s k _ hz')).differentiableWithinAt
  refine ⟨{ toFun := fun s ↦ ⟨val s, hval_hol s⟩
            map_add' := fun s₁ s₂ ↦ Subtype.ext <| funext fun τ ↦ by obtain ⟨k, hk⟩ := hcov τ; change val (s₁ + s₂) τ = val s₁ τ + val s₂ τ; rw [hval_eq _ k τ hk, hval_eq _ k τ hk, hval_eq _ k τ hk]; simp only [coord, map_add, ofSection_eq hk, add_mul]
            map_smul' := fun c s ↦ Subtype.ext <| funext fun τ ↦ by
              obtain ⟨k, hk⟩ := hcov τ; change val (c • s) τ = c * val s τ; rw [hval_eq _ k τ hk, hval_eq _ k τ hk]
              have hsm : coord k (c • s) = ((Y.baseRingToStructurePresheaf ℂ).app (op (U k)) c) * coord k s := by
                have h1 := (((Scheme.Modules.sectionsBasePresheafFunctor ℂ).obj ℒ.obj).map (U k).leTop.op).hom.map_smul c s
                change ℒ.obj.presheaf.map (U k).leTop.op (c • s) = ((Y.baseRingToStructurePresheaf ℂ).app (op (U k)) c) • ℒ.obj.presheaf.map (U k).leTop.op s at h1; dsimp only [coord]; rw [h1, LinearEquiv.map_smul, smul_eq_mul]
              have hbc : ofSection ((Y.baseRingToStructurePresheaf ℂ).app (op (U k)) c) (.of ℂ) (X.ηU τ ≫ j) = c := by
                rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply, ofSection_appLE (Y ↘ Spec (.of ℂ)) (show U k ≤ (Y ↘ Spec (.of ℂ)) ⁻¹ᵁ ⊤ from fun _ _ ↦ trivial) _ hk]
                change ofSection ((Scheme.ΓSpecIso (.of ℂ)).inv c) (.of ℂ) ((X.ηU τ ≫ j) ≫ sY) = c; rw [hη_over τ, ← Spec.map_id, ofSection_ΓSpecIso_inv]; rfl
              rw [hsm, ofSection_eq hk, map_mul, ← ofSection_eq hk, hbc, ← ofSection_eq hk, mul_assoc] },
    (injective_iff_map_eq_zero _).mpr fun s hs ↦ ?_, hval_eq⟩
  obtain ⟨k₀, hk₀⟩ := hcov X.τ₀; have hc0 : ofSection (coord k₀ s) (.of ℂ) (X.ηU X.τ₀ ≫ j) = 0 := (mul_eq_zero.mp ((hval_eq s k₀ X.τ₀ hk₀).symm.trans (congrFun (congrArg Subtype.val hs) X.τ₀))).resolve_right (hframe_ne k₀ X.τ₀ hk₀)
  have hdense_Y : IsDenseFamily (fun _ : Unit ↦ X.ηU X.τ₀ ≫ j) := by
    rw [IsDenseFamily, denseRange_iff_closure_range]
    have hcl_j : (j.opensRange : Set Y) ⊆ closure (Set.range fun _ : Unit ↦ (X.ηU X.τ₀ ≫ j) (IsLocalRing.closedPoint ℂ)) := by rintro _ ⟨u, rfl⟩; have h1 := image_closure_subset_closure_image j.continuous (Set.mem_image_of_mem j (denseRange_iff_closure_range.mp X.τ₀_dense ▸ Set.mem_univ u)); rwa [← Set.range_comp] at h1
    exact Set.Subset.antisymm (Set.subset_univ _) ((j.opensRange.isOpen.dense ⟨j (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)), ⟨_, rfl⟩⟩).closure_eq ▸ (closure_mono hcl_j).trans (by simp))
  have : Nonempty (U k₀ : Y.Opens) := ⟨⟨_, landsIn_iff_mem.mp hk₀⟩⟩
  exact InvertibleSheaf.map_injective_of_isIntegral ℒ (U k₀).leTop <| (Scheme.Modules.trivializationCoordinate ℒ.obj (htriv k₀) (𝟙 (U k₀))).injective <| by simpa [coord] using eq_zero_of_ofSection_eq_zero_of_sep hdense_Y hk₀ hc0

end ComplexUniformisation

section CharZeroLevel2NCover

/-- Normalization of an integral locally-of-finite-type `ℂ`-scheme `Y` in a finite extension `L / K(Y)` is normal, integral, finite over `Y`, and proper over `ℂ` when `Y` is proper. -/
theorem isNormalScheme_and_isFinite_normalization_over_complex {Y : Scheme.{0}} [IsIntegral Y] (sY : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sY]
    (L : Type) [Field L] [Algebra Y.functionField L] [FiniteDimensional Y.functionField L] :
    let fL : Spec (.of L) ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)) ≫ Y.fromSpecStalk (genericPoint Y)
    IsNormalScheme fL.normalization ∧ IsFinite fL.fromNormalization ∧ IsIntegral fL.normalization ∧ (IsProper sY → IsProper (fL.fromNormalization ≫ sY)) := by
  let fL : Spec (.of L) ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)) ≫ Y.fromSpecStalk (genericPoint Y)
  have : IsAffineHom fL := ⟨fun U _ ↦ by
    by_cases hη : genericPoint Y ∈ U
    · rw [show fL ⁻¹ᵁ U = ⊤ from by change Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)) ⁻¹ᵁ (Y.fromSpecStalk (genericPoint Y) ⁻¹ᵁ U) = ⊤; rw [Scheme.fromSpecStalk_preimage_eq_top hη, Scheme.Hom.preimage_top]]; exact isAffineOpen_top _
    · rw [Scheme.eq_bot_of_genericPoint_notMem hη, Scheme.Hom.preimage_bot]; exact isAffineOpen_bot _⟩
  have : IsFinite fL.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType sY L; exact ⟨inferInstance, inferInstance, inferInstance, fun _ ↦ inferInstance⟩

/-- Codimension `≥ 2` transfers across any finite dominant morphism `π : Y' ⟶ Y` of integral schemes with `Y` normal. -/
theorem two_le_coheight_of_isFinite_dominant {Y' Y : Scheme.{0}} [IsIntegral Y'] [IsNormalScheme Y] (π : Y' ⟶ Y) [IsFinite π] [IsDominant π] {x' : Y'} (hx : 2 ≤ Order.coheight (π x')) : 2 ≤ Order.coheight x' := by rwa [Scheme.Hom.coheight_apply_eq_coheight π x'] at hx

/-- Pullback action of a deck transformation `σ : Y' ⟶ Y'` (`σ ≫ π = π`) on sections of `π^* M`. -/
def pullbackSectionAct {Y' Y : Scheme.{0}} (π : Y' ⟶ Y) (σ : Y' ⟶ Y') (hσ : σ ≫ π = π) (M : Y.Modules) (U : Y.Opens) (V : Y'.Opens) (hV : V = π ⁻¹ᵁ U) :
    Γ((Scheme.Modules.pullback π).obj M, V) →+ Γ((Scheme.Modules.pullback π).obj M, V) where
  toFun s := ((Scheme.Modules.pullbackCongr hσ).hom.app M).app V (((Scheme.Modules.pullbackComp σ π).hom.app M).app V (σ.pullbackSectionsLE ((Scheme.Modules.pullback π).obj M) V V (by subst hV; intro x hx; change (σ ≫ π) x ∈ U; rwa [hσ]) s))
  map_zero' := by simp
  map_add' _ _ := by simp

lemma pullbackSectionAct_pullback {Y' Y : Scheme.{0}} (π : Y' ⟶ Y) (σ : Y' ⟶ Y') (hσ : σ ≫ π = π) (M : Y.Modules) (U : Y.Opens) (V : Y'.Opens) (hV : V = π ⁻¹ᵁ U) (s : Γ(M, U)) :
    pullbackSectionAct π σ hσ M U V hV (π.pullbackSectionsLE M U V hV.le s) = π.pullbackSectionsLE M U V hV.le s := by
  dsimp only [pullbackSectionAct, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ hσ]

private lemma pullbackSectionAct_smul {Y' Y : Scheme.{0}} (π : Y' ⟶ Y) (σ : Y' ⟶ Y') (hσ : σ ≫ π = π) (M : Y.Modules) (U : Y.Opens) (V : Y'.Opens) (hV : V = π ⁻¹ᵁ U) (r : Γ(Y', V)) (t : Γ((Scheme.Modules.pullback π).obj M, V)) :
    pullbackSectionAct π σ hσ M U V hV (r • t) = σ.appLE V V (by subst hV; intro x hx; change (σ ≫ π) x ∈ U; rwa [hσ]) r • pullbackSectionAct π σ hσ M U V hV t := by
  dsimp only [pullbackSectionAct, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]

private lemma pullbackSectionAct_smul_complex {Y' Y : Scheme.{0}} (π : Y' ⟶ Y) (sY : Y ⟶ Spec (.of ℂ)) (σ : Y' ⟶ Y') (hσ : σ ≫ π = π) (M : Y.Modules) (c : ℂ) (t : Γ((Scheme.Modules.pullback π).obj M, ⊤)) :
    letI : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩; letI : Module ℂ Γ((Scheme.Modules.pullback π).obj M, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj M) ⊤
    pullbackSectionAct π σ hσ M ⊤ ⊤ π.preimage_top.symm (c • t) = c • pullbackSectionAct π σ hσ M ⊤ ⊤ π.preimage_top.symm t := by
  let : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩; change pullbackSectionAct π σ hσ M ⊤ ⊤ π.preimage_top.symm (((Y'.baseRingToStructurePresheaf ℂ).app (op ⊤) c) • t) = _
  rw [pullbackSectionAct_smul]; congr 1; rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  have h1 := Scheme.Hom.appLE_comp_appLE σ (Y' ↘ Spec (.of ℂ)) ⊤ ⊤ ⊤ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
  have h2 : σ ≫ (Y' ↘ Spec (.of ℂ)) = Y' ↘ Spec (.of ℂ) := by change σ ≫ π ≫ sY = π ≫ sY; rw [← Category.assoc, hσ]
  simpa [h2] using congrArg (· ((Scheme.ΓSpecIso (.of ℂ)).inv c)) h1

/-- The `ℂ`-submodule of `G`-invariant global sections of `π^* ℒ` on `Y' ⟶ Y ⟶ Spec ℂ`. -/
def pullbackGlobalInvariants {Y' Y : Scheme.{0}} (π : Y' ⟶ Y) (sY : Y ⟶ Spec (.of ℂ)) {G : Type*} (σ : G → (Y' ⟶ Y')) (hσ : ∀ g, σ g ≫ π = π) (ℒ : InvertibleSheaf Y) :
    letI : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩; letI : Module ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj ℒ.obj) ⊤
    Submodule ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) :=
  letI : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩; letI : Module ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj ℒ.obj) ⊤
  { carrier := {s | ∀ g : G, pullbackSectionAct π (σ g) (hσ g) ℒ.obj ⊤ ⊤ π.preimage_top.symm s = s}, zero_mem' := fun _ ↦ map_zero _, add_mem' := fun hx hy g ↦ by rw [map_add, hx g, hy g], smul_mem' := fun c _ hs g ↦ by rw [pullbackSectionAct_smul_complex π sY (σ g) (hσ g), hs g] }

section GaloisDescent
variable {Y' Y : Scheme.{0}} [IsIntegral Y'] [IsIntegral Y] [IsNormalScheme Y] (π : Y' ⟶ Y) [IsFinite π] [IsDominant π] (sY : Y ⟶ Spec (.of ℂ))
  {G : Type*} (σ : G → (Y' ⟶ Y')) [∀ g, IsDominant (σ g)] (hσ : ∀ g, σ g ≫ π = π) (hgal : ∀ z : Y'.functionField, (∀ g : G, (σ g).functionFieldMap z = z) → ∃ w : Y.functionField, π.functionFieldMap w = z) (ℒ : InvertibleSheaf Y)

/-- Pullback `ℂ`-linear map `H⁰(Y, ℒ) →ₗ[ℂ] H⁰(Y', π^* ℒ)^G`. -/
def pullbackGlobalInvariantsMap :
    letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩; letI : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩
    letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤; letI : Module ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj ℒ.obj) ⊤
    Γ(ℒ.obj, ⊤) →ₗ[ℂ] pullbackGlobalInvariants π sY σ hσ ℒ :=
  letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩; letI : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩
  letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤; letI : Module ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj ℒ.obj) ⊤
  { toFun := fun s ↦ ⟨π.pullbackSectionsLE ℒ.obj ⊤ ⊤ π.preimage_top.ge s, fun g ↦ pullbackSectionAct_pullback π (σ g) (hσ g) ℒ.obj ⊤ ⊤ π.preimage_top.symm s⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun c s ↦ Subtype.ext <| by
      change π.pullbackSectionsLE ℒ.obj ⊤ ⊤ π.preimage_top.ge (((Y.baseRingToStructurePresheaf ℂ).app (op ⊤) c) • s) = ((Y'.baseRingToStructurePresheaf ℂ).app (op ⊤) c) • π.pullbackSectionsLE ℒ.obj ⊤ ⊤ π.preimage_top.ge s
      rw [map_smulₛₗ]; congr 1; rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply, CommRingCat.comp_apply, ← CommRingCat.comp_apply]
      exact congrArg (· ((Scheme.ΓSpecIso (.of ℂ)).inv c)) (Scheme.Hom.appLE_comp_appLE π (Y ↘ Spec (.of ℂ)) ⊤ ⊤ ⊤ (fun _ _ ↦ trivial) π.preimage_top.ge) }

omit [IsIntegral Y'] [IsIntegral Y] [IsNormalScheme Y] [IsFinite π] [IsDominant π] [∀ g, IsDominant (σ g)] in
private lemma pullbackGlobalInvariantsMap_apply (s : Γ(ℒ.obj, ⊤)) : (pullbackGlobalInvariantsMap π sY σ hσ ℒ s).1 = π.pullbackSectionsLE ℒ.obj ⊤ ⊤ π.preimage_top.ge s := rfl

include hgal in
private lemma mem_range_app_of_galois_invariant {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U] {r : Γ(Y', π ⁻¹ᵁ U)} (hr : ∀ g : G, (σ g).appLE (π ⁻¹ᵁ U) (π ⁻¹ᵁ U) (fun _ hx ↦ by change (σ g ≫ π) _ ∈ U; rwa [hσ g]) r = r) : ∃ a : Γ(Y, U), π.app U a = r := by
  have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨genericPoint Y', by rw [Scheme.Hom.mem_preimage, Scheme.Hom.genericPoint_eq_of_isDominant π]; exact Scheme.genericPoint_mem U⟩⟩
  let z : Y'.functionField := Y'.germToFunctionField (π ⁻¹ᵁ U) r
  have hz_inv (g : G) : (σ g).functionFieldMap z = z := by
    rw [show (σ g).functionFieldMap z = _ from ConcreteCategory.congr_hom (Scheme.Hom.germToFunctionField_functionFieldMap (σ g) (π ⁻¹ᵁ U)) r]
    exact (ConcreteCategory.congr_hom (Y'.presheaf.germ_res (homOfLE (fun _ hx ↦ by change (σ g ≫ π) _ ∈ U; rwa [hσ g])) (genericPoint Y') (Scheme.genericPoint_mem _)) ((σ g).app (π ⁻¹ᵁ U) r)).symm.trans (congrArg (Y'.germToFunctionField (π ⁻¹ᵁ U)) (hr g))
  obtain ⟨w, hw⟩ := hgal z hz_inv; let : Algebra Γ(Y, U) Γ(Y', π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  have h_int_w : IsIntegral Γ(Y, U) w := by
    obtain ⟨p, hp_mon, hp_eval⟩ := (π.isIntegral_app U hU) r; refine ⟨p, hp_mon, π.functionFieldMap.hom.injective ?_⟩
    have hcomm : π.functionFieldMap.hom.comp (algebraMap Γ(Y, U) Y.functionField) = (Y'.germToFunctionField (π ⁻¹ᵁ U)).hom.comp (π.app U).hom := RingHom.ext fun a ↦ ConcreteCategory.congr_hom (Scheme.Hom.germToFunctionField_functionFieldMap π U) a
    rw [map_zero, Polynomial.hom_eval₂, hcomm, hw, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  have : IsIntegrallyClosed Γ(Y, U) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU; have : IsFractionRing Γ(Y, U) Y.functionField := functionField_isFractionRing_of_isAffineOpen Y U hU
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_int_w
  exact ⟨a, Y'.germToFunctionField_injective (π ⁻¹ᵁ U) <| by rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.congr_hom (Scheme.Hom.germToFunctionField_functionFieldMap π U) a, ConcreteCategory.comp_apply]; exact (congrArg π.functionFieldMap ha).trans hw⟩

include hgal in
theorem pullbackGlobalInvariantsMap_bijective : Function.Bijective (pullbackGlobalInvariantsMap π sY σ hσ ℒ) := by
  have htriv_eq (V W : Y.Opens) (hW : IsAffineOpen W) (i : W ⟶ V) (eV : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ ℒ.obj.over V) :
      ∃ e : Γ((Scheme.Modules.pullback π).obj ℒ.obj, π ⁻¹ᵁ W) ≃ₗ[Γ(Y', π ⁻¹ᵁ W)] Γ(Y', π ⁻¹ᵁ W), ∀ (r : Γ(Y', π ⁻¹ᵁ W)) (t : Γ(ℒ.obj, W)), e (r • π.pullbackSections ℒ.obj W t) = r * π.app W (Scheme.Modules.trivializationCoordinate ℒ.obj eV i t) := by
    let : Algebra Γ(Y, W) Γ(Y', π ⁻¹ᵁ W) := (π.app W).hom.toAlgebra
    let e1 : Γ((Scheme.Modules.pullback π).obj ℒ.obj, π ⁻¹ᵁ W) ≃ₗ[Γ(Y', π ⁻¹ᵁ W)] TensorProduct Γ(Y, W) Γ(Y', π ⁻¹ᵁ W) Γ(ℒ.obj, W) := (π.pullbackSectionsEquiv ℒ.obj hW (hW.preimage π)).symm
    let e2 := (LinearEquiv.baseChange Γ(Y, W) Γ(Y', π ⁻¹ᵁ W) Γ(ℒ.obj, W) Γ(Y, W) (Scheme.Modules.trivializationCoordinate ℒ.obj eV i)).trans (TensorProduct.AlgebraTensorModule.rid Γ(Y, W) Γ(Y', π ⁻¹ᵁ W) Γ(Y', π ⁻¹ᵁ W))
    refine ⟨e1.trans e2, fun r t ↦ ?_⟩
    rw [map_smul, LinearEquiv.trans_apply, show e1 (π.pullbackSections ℒ.obj W t) = (1 : Γ(Y', π ⁻¹ᵁ W)) ⊗ₜ[Γ(Y, W)] t from π.pullbackSectionsEquiv_symm_pullbackSections ℒ.obj hW (hW.preimage π) t]
    simp only [e2, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, smul_eq_mul, Algebra.smul_def, mul_one]; rfl
  have hloc_inj (V W : Y.Opens) (hW : IsAffineOpen W) (i : W ⟶ V) (eV : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ ℒ.obj.over V) : Function.Injective (π.pullbackSections ℒ.obj W) := fun t₁ t₂ h ↦ by
    obtain ⟨e, he⟩ := htriv_eq V W hW i eV; have : IsSchemeTheoreticallyDominant π := .of_isDominant π; have h1 := he 1 t₁; have h2 := he 1 t₂; simp only [one_smul, one_mul] at h1 h2
    exact (Scheme.Modules.trivializationCoordinate ℒ.obj eV i).injective (π.app_injective W (h1.symm.trans ((congrArg e h).trans h2)))
  have hcov_aff (y : Y) : ∃ (V U : Y.Opens) (_ : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ ℒ.obj.over V), IsAffineOpen U ∧ y ∈ U ∧ U ≤ V := by
    obtain ⟨V, eV, hyV⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj y; obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hyV V.isOpen; exact ⟨V, U, eV, hU, hyU, hUV⟩
  choose V U eV hUaff hyU hUV using hcov_aff
  refine ⟨fun s₁ s₂ h ↦ ?_, fun ⟨s', hs'⟩ ↦ ?_⟩
  · refine TopCat.Sheaf.eq_of_locally_eq' ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ U ⊤ (fun y ↦ (U y).leTop) (fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyU y⟩) s₁ s₂ fun y ↦ ?_
    refine hloc_inj (V y) (U y) (hUaff y) (homOfLE (hUV y)) (eV y) ?_; rw [← Scheme.Hom.pullbackSections_restrict, ← Scheme.Hom.pullbackSections_restrict]
    exact congrArg (((Scheme.Modules.pullback π).obj ℒ.obj).presheaf.map _) (by simpa [pullbackGlobalInvariantsMap_apply] using congrArg Subtype.val h)
  · have hloc (y : Y) : ∃ t : Γ(ℒ.obj, U y), π.pullbackSections ℒ.obj (U y) t = ((Scheme.Modules.pullback π).obj ℒ.obj).presheaf.map (homOfLE le_top).op s' := by
      obtain ⟨e, he⟩ := htriv_eq (V y) (U y) (hUaff y) (homOfLE (hUV y)) (eV y); have : Nonempty (U y) := ⟨⟨y, hyU y⟩⟩
      let s'_loc : Γ((Scheme.Modules.pullback π).obj ℒ.obj, π ⁻¹ᵁ U y) := ((Scheme.Modules.pullback π).obj ℒ.obj).presheaf.map (homOfLE le_top).op s'
      let b : Γ(ℒ.obj, U y) := ℒ.obj.presheaf.map (homOfLE (hUV y)).op (Scheme.Modules.trivializationGenerator ℒ.obj (eV y))
      have hcb : Scheme.Modules.trivializationCoordinate ℒ.obj (eV y) (homOfLE (hUV y)) b = 1 :=
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator ℒ.obj (eV y) (homOfLE (hUV y))
      let r : Γ(Y', π ⁻¹ᵁ U y) := e s'_loc; have hs'_r : s'_loc = r • π.pullbackSections ℒ.obj (U y) b := e.injective (by rw [he r b, hcb, map_one, mul_one])
      have hr_inv (g : G) : (σ g).appLE (π ⁻¹ᵁ U y) (π ⁻¹ᵁ U y) (fun _ hx ↦ by change (σ g ≫ π) _ ∈ U y; rwa [hσ g]) r = r := by
        have hres : pullbackSectionAct π (σ g) (hσ g) ℒ.obj (U y) (π ⁻¹ᵁ U y) rfl s'_loc = s'_loc := by
          let Mπ := (Scheme.Modules.pullback π).obj ℒ.obj
          let s_top := (σ g).pullbackSectionsLE Mπ ⊤ ⊤ (σ g).preimage_top.ge s'
          have hp1 := Scheme.Hom.pullbackSectionsLE_map (σ g) Mπ ⊤ (π ⁻¹ᵁ U y)
            (le_top.trans (σ g).preimage_top.ge) (homOfLE (le_top : π ⁻¹ᵁ U y ≤ ⊤))
            (fun _ hx ↦ by change (σ g ≫ π) _ ∈ U y; rwa [hσ g]) s'
          have hp2 := (Scheme.Hom.presheaf_map_pullbackSectionsLE (σ g) Mπ ⊤ ⊤
            (σ g).preimage_top.ge (homOfLE (le_top : π ⁻¹ᵁ U y ≤ ⊤)) s').symm
          have hnat1 := Scheme.Modules.Hom.naturality_apply
            ((Scheme.Modules.pullbackComp (σ g) π).hom.app ℒ.obj)
            (homOfLE (le_top : π ⁻¹ᵁ U y ≤ ⊤)) s_top
          have hnat2 := Scheme.Modules.Hom.naturality_apply
            ((Scheme.Modules.pullbackCongr (hσ g)).hom.app ℒ.obj)
            (homOfLE (le_top : π ⁻¹ᵁ U y ≤ ⊤))
            (((Scheme.Modules.pullbackComp (σ g) π).hom.app ℒ.obj).app ⊤ s_top)
          have hact : ((Scheme.Modules.pullbackCongr (hσ g)).hom.app ℒ.obj).app ⊤
            (((Scheme.Modules.pullbackComp (σ g) π).hom.app ℒ.obj).app ⊤ s_top) = s' := hs' g
          exact (congrArg (fun z ↦ ((Scheme.Modules.pullbackCongr (hσ g)).hom.app ℒ.obj).app
            (π ⁻¹ᵁ U y) (((Scheme.Modules.pullbackComp (σ g) π).hom.app ℒ.obj).app (π ⁻¹ᵁ U y) z))
            (hp1.trans hp2)).trans ((congrArg (((Scheme.Modules.pullbackCongr (hσ g)).hom.app
            ℒ.obj).app (π ⁻¹ᵁ U y)) hnat1).trans (hnat2.trans (congrArg
            (Mπ.presheaf.map (homOfLE le_top).op) hact)))
        rw [hs'_r, pullbackSectionAct_smul, ← Scheme.Hom.pullbackSectionsLE_self π ℒ.obj (U y) b, pullbackSectionAct_pullback, Scheme.Hom.pullbackSectionsLE_self] at hres
        have h1 := congrArg e hres; rw [he _ b, he r b, hcb, map_one, mul_one, mul_one] at h1; exact h1
      obtain ⟨a, ha⟩ := mem_range_app_of_galois_invariant π σ hσ hgal (hUaff y) hr_inv; exact ⟨a • b, by rw [map_smulₛₗ, ha, ← hs'_r]⟩
    choose t ht using hloc
    have hcompat : TopCat.Presheaf.IsCompatible ℒ.obj.presheaf U t := fun y₁ y₂ ↦
      TopCat.Sheaf.eq_of_locally_eq' ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ (fun W : {W : Y.Opens // IsAffineOpen W ∧ W ≤ U y₁ ⊓ U y₂} ↦ W.1) (U y₁ ⊓ U y₂) (fun W ↦ homOfLE W.2.2)
        (fun x hx ↦ by obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx (U y₁ ⊓ U y₂).isOpen; exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW, hWU⟩, hxW⟩) _ _ fun W ↦ by
        refine hloc_inj (V y₁) W.1 W.2.1 (homOfLE ((W.2.2.trans inf_le_left).trans (hUV y₁))) (eV y₁) ?_
        simp only [← ConcreteCategory.comp_apply, ← ℒ.obj.presheaf.map_comp, ← op_comp, ← Scheme.Hom.pullbackSections_restrict, ht]; simp only [← ((Scheme.Modules.pullback π).obj ℒ.obj).presheaf.map_comp, ← op_comp]; rfl
    obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩ U ⊤ (fun y ↦ (U y).leTop) (fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyU y⟩) t hcompat
    refine ⟨s, Subtype.ext <| TopCat.Sheaf.eq_of_locally_eq' ⟨((Scheme.Modules.pullback π).obj ℒ.obj).presheaf, ((Scheme.Modules.pullback π).obj ℒ.obj).isSheaf⟩ (fun y ↦ π ⁻¹ᵁ U y) ⊤ (fun _ ↦ homOfLE le_top) (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨π x, hyU (π x)⟩) _ _ fun y ↦ ?_⟩
    rw [pullbackGlobalInvariantsMap_apply, Scheme.Hom.presheaf_map_pullbackSectionsLE, ← Scheme.Hom.pullbackSectionsLE_map π ℒ.obj ⊤ (π ⁻¹ᵁ U y) le_top (U y).leTop le_rfl s, hs y, Scheme.Hom.pullbackSectionsLE_self, ht y]

include hgal in
/-- **Normal-scheme finite-morphism Galois descent for `H⁰(Y', π^* ℒ)^G ≃ₗ[ℂ] H⁰(Y, ℒ)`**. -/
def galois_invariants_globalSections_equiv :
    letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩; letI : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩
    letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤; letI : Module ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj ℒ.obj) ⊤
    Γ(ℒ.obj, ⊤) ≃ₗ[ℂ] pullbackGlobalInvariants π sY σ hσ ℒ :=
  LinearEquiv.ofBijective (pullbackGlobalInvariantsMap π sY σ hσ ℒ) (pullbackGlobalInvariantsMap_bijective π sY σ hσ hgal ℒ)

include hgal in
/-- In characteristic `0` (`ℂ`), averaging over a finite group `G` splits `π.pullbackSectionsLE`. -/
theorem reynolds_retract_globalSections [Group G] [Fintype G]
    (hact_mul : ∀ (g₁ g₂ : G) (s : Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤)), pullbackSectionAct π (σ (g₁ * g₂)) (hσ (g₁ * g₂)) ℒ.obj ⊤ ⊤ π.preimage_top.symm s =
      pullbackSectionAct π (σ g₁) (hσ g₁) ℒ.obj ⊤ ⊤ π.preimage_top.symm (pullbackSectionAct π (σ g₂) (hσ g₂) ℒ.obj ⊤ ⊤ π.preimage_top.symm s)) :
    letI : Y.Over (Spec (.of ℂ)) := ⟨sY⟩; letI : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩
    letI : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤; letI : Module ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj ℒ.obj) ⊤
    ∃ R : Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) →ₗ[ℂ] Γ(ℒ.obj, ⊤), ∀ s : Γ(ℒ.obj, ⊤), R (π.pullbackSectionsLE ℒ.obj ⊤ ⊤ π.preimage_top.ge s) = s := by
  let : Y.Over (Spec (.of ℂ)) := ⟨sY⟩; let : Y'.Over (Spec (.of ℂ)) := ⟨π ≫ sY⟩
  let : Module ℂ Γ(ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ℒ.obj ⊤; let : Module ℂ Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ ((Scheme.Modules.pullback π).obj ℒ.obj) ⊤
  let eG := galois_invariants_globalSections_equiv π sY σ hσ hgal ℒ; have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let avg : Γ((Scheme.Modules.pullback π).obj ℒ.obj, ⊤) →ₗ[ℂ] pullbackGlobalInvariants π sY σ hσ ℒ :=
    { toFun := fun s ↦ ⟨(Fintype.card G : ℂ)⁻¹ • ∑ g : G, pullbackSectionAct π (σ g) (hσ g) ℒ.obj ⊤ ⊤ π.preimage_top.symm s, fun h ↦ by rw [pullbackSectionAct_smul_complex π sY (σ h) (hσ h), map_sum]; congr 1; exact (Finset.sum_congr rfl fun g _ ↦ (hact_mul h g s).symm).trans (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by change _ = _ + _; simp only [map_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c s ↦ Subtype.ext <| by change _ = c • _; simp only [pullbackSectionAct_smul_complex π sY, ← Finset.smul_sum]; exact smul_comm _ _ _ }
  refine ⟨eG.symm.toLinearMap.comp avg, fun s ↦ eG.injective <| Subtype.ext ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eG.apply_symm_apply]
  change (Fintype.card G : ℂ)⁻¹ • ∑ g : G, pullbackSectionAct π (σ g) (hσ g) ℒ.obj ⊤ ⊤ π.preimage_top.symm (π.pullbackSectionsLE ℒ.obj ⊤ ⊤ π.preimage_top.ge s) = _
  simp only [pullbackSectionAct_pullback, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]; rfl

end GaloisDescent
end CharZeroLevel2NCover
end Lib.HilbertModularForms.Geometry.Engine
