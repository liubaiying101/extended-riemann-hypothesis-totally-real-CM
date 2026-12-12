module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TwoObjEtaleComplexAux
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoPull
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeEval
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeSpan
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Two-Object Complex Fiber Determinant for `hodgeLineEtaleIso` & `hodgeIso_of_etaleIsog`

Generalizes `RMEtaleDiamondComplex.hodgeLineEtaleIso_complex_of_unif` to any étale morphism
`ψ : B₁ ⟶ B₂` between two abelian schemes over `Spec (.of ℂ)` with uniformisations `u₁, u₂`
intertwined by `Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F` (`u₁.expMap z ≫ ψ = u₂.expMap (Φ z)`):
1. `hodgeLineEtaleIso_complex_of_unif_two`:
   `(hodgeLineEtaleIso ℂ g ψ).hom ≫ (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom =
     (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫ smul (toSpecℂ ⊤ Φ.toLinearMap.det)`.
2. `hodgeIso_of_etaleIsog_pullback_complex_of_unif_two`: pullback of `hodgeIso_of_etaleIsog S g φ`
   along `x : Spec (.of ℂ) ⟶ S` intertwines the fiber complex trivializations by `Φ.toLinearMap.det`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section TwoObjComplexEvalDet

private lemma ofSection_app_left₂ {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
    (x : Γ(Y, U)) {t : Spec (.of ℂ) ⟶ X} (ht : New.LandsIn t (f ⁻¹ᵁ U))
    (htf : New.LandsIn (t ≫ f) U) :
    New.PointFn.ofSection (f.app U x) (.of ℂ) t = New.PointFn.ofSection x (.of ℂ) (t ≫ f) := by
  rw [New.PointFn.ofSection_eq ht, New.PointFn.ofSection_eq htf]; rfl

private lemma uniformisationCotangentHom_etaEtale₂_eq {F : Type} [Field F] [NumberField F]
    {B₁ B₂ : AbelianScheme (Spec (.of ℂ))} [New.AddObj B₁.toOver] [New.AddObj B₂.toOver]
    (u₁ : New.Uniformisation B₁.toOver (RMComplexSpace F))
    (u₂ : New.Uniformisation B₂.toOver (RMComplexSpace F))
    (h0₁ : B₁.zeroSection = (u₁.expMap 0).left) (h0₂ : B₂.zeroSection = (u₂.expMap 0).left)
    (ψ : B₁ ⟶ B₂) (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z : RMComplexSpace F, u₁.expMap z ≫ AbelianScheme.toOverHom ψ = u₂.expMap (Φ z))
    (hz : B₁.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B₂.zeroSection)
    (v : RMComplexSpace F) (ω : Γ(cotangentAtZero B₂, ⊤)) :
    fromUnitSpecℂ ((uniformisationCotangentHom u₁ h0₁ v).app ⊤ ((etaEtale₂ ψ hz).app ⊤ ω)) =
      fromUnitSpecℂ ((uniformisationCotangentHom u₂ h0₂ (Φ v)).app ⊤ ω) := by
  let f := (AbelianScheme.toOverHom ψ).left
  let pt : Spec (.of ℂ) := ⟨⊥, inferInstance⟩
  have hpt : ∀ x : Spec (.of ℂ), x = pt := fun x ↦
    PrimeSpectrum.ext (Ideal.eq_bot_of_prime (h := x.isPrime) x.asIdeal)
  obtain ⟨_, ⟨U₀, hU_aff, rfl⟩, hU_mem, _⟩ :=
    B₂.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (B₂.zeroSection.base pt))
      isOpen_univ
  let U₀aff : B₂.toScheme.affineOpens := ⟨U₀, hU_aff⟩
  have hU_top : B₂.zeroSection ⁻¹ᵁ (U₀aff : B₂.toScheme.Opens) = ⊤ :=
    TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ by rw [hpt x]; exact hU_mem)
  have hV : New.LandsIn B₂.zeroSection (U₀aff : B₂.toScheme.Opens) :=
    (landsIn_iff_preimage_eq_top _ _).mpr hU_top
  have hBU_top : B₁.zeroSection ⁻¹ᵁ (f ⁻¹ᵁ (U₀aff : B₂.toScheme.Opens)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hz, hU_top]
  have hspan := cotangentPullbackD_span B₂ U₀aff (𝟙 (Spec (.of ℂ))) hV B₂ (𝟙 B₂.toScheme)
    IsPullback.of_id_fst rfl
  let L₁ : Γ(cotangentAtZero B₂, ⊤) →+ ℂ :=
    fromUnitSpecℂ.toAddMonoidHom.comp
      (((uniformisationCotangentHom u₁ h0₁ v).app ⊤).hom.comp ((etaEtale₂ ψ hz).app ⊤).hom)
  let L₂ : Γ(cotangentAtZero B₂, ⊤) →+ ℂ :=
    fromUnitSpecℂ.toAddMonoidHom.comp ((uniformisationCotangentHom u₂ h0₂ (Φ v)).app ⊤).hom
  change L₁ ω = L₂ ω
  have h_mem : ω ∈ Submodule.span ℂ (Set.range fun b : Γ(B₂.toScheme, U₀aff) ↦
      (cotangentAtZero B₂).presheaf.map (eqToHom hU_top.symm).op
        (cotangentPullbackD B₂ (U₀aff : B₂.toScheme.Opens) b)) := by
    have h_eq : ∀ b : Γ(B₂.toScheme, U₀aff),
        (cotangentAtZero B₂).presheaf.map (eqToHom hU_top.symm).op
            (cotangentPullbackD B₂ (U₀aff : B₂.toScheme.Opens) b) =
          (cotangentAtZero B₂).presheaf.map
              (eqToHom (show B₂.zeroSection ⁻¹ᵁ (𝟙 B₂.toScheme ⁻¹ᵁ (U₀aff : B₂.toScheme.Opens)) = ⊤ by
                change B₂.zeroSection ⁻¹ᵁ U₀aff = ⊤; exact hU_top).symm).op
            (cotangentPullbackD B₂ (𝟙 B₂.toScheme ⁻¹ᵁ (U₀aff : B₂.toScheme.Opens))
              (Scheme.Hom.app (𝟙 B₂.toScheme) U₀aff b)) := fun _ ↦ rfl
    simpa only [h_eq, hspan] using Submodule.mem_top
  induction h_mem using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨b, rfl⟩ := hb
    dsimp only [L₁, L₂, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    erw [etaEtale₂_app_cotangent ψ hz U₀aff hU_top hBU_top b]
    rw [uniformisationCotangentHom_chart_pullback_eq_fderiv u₁ h0₁ v (f ⁻¹ᵁ U₀aff)
        ((landsIn_iff_preimage_eq_top _ _).mpr hBU_top) hBU_top (f.app U₀aff b),
      uniformisationCotangentHom_chart_pullback_eq_fderiv u₂ h0₂ (Φ v) U₀aff hV hU_top b]
    have hhol₁ := (u₁.immersive 0).1
    have hhol₂ := (u₂.immersive 0).1
    have hL0 : New.LandsIn (New.atGeneric ⇑u₁.expMap 0) (f ⁻¹ᵁ (U₀aff : B₂.toScheme.Opens)) := by
      change New.LandsIn (u₁.expMap 0).left _; rw [← h0₁]
      exact (landsIn_iff_preimage_eq_top _ _).mpr hBU_top
    have hL0' : New.LandsIn (New.atGeneric ⇑u₂.expMap 0) (U₀aff : B₂.toScheme.Opens) := by
      change New.LandsIn (u₂.expMap 0).left _; rw [← h0₂]; exact hV
    obtain ⟨hf_ev, _⟩ := hhol₁ (New.PointFn.isRegularOn_ofSection (f.app U₀aff b)) hL0
    obtain ⟨_, hg_an⟩ := hhol₂ (New.PointFn.isRegularOn_ofSection b) hL0'
    have hev : (fun z ↦ New.PointFn.ofSection (f.app U₀aff b) (.of ℂ) (u₁.expMap z).left) =ᶠ[nhds 0]
        (fun z ↦ New.PointFn.ofSection b (.of ℂ) (u₂.expMap (Φ z)).left) := by
      filter_upwards [hf_ev] with z hz_land
      change New.LandsIn (u₁.expMap z).left _ at hz_land
      have htf : New.LandsIn ((u₁.expMap z).left ≫ f) U₀aff := by
        rw [landsIn_iff_preimage_eq_top, Scheme.Hom.comp_preimage]
        exact (landsIn_iff_preimage_eq_top _ _).mp hz_land
      rw [ofSection_app_left₂ f U₀aff b hz_land htf]
      exact congrArg (New.PointFn.ofSection b (.of ℂ)) (congrArg Over.Hom.left (hΦ z))
    rw [hev.fderiv_eq]
    have hfc := fderiv_comp (0 : RMComplexSpace F) (f := Φ.toContinuousLinearMap)
      (g := fun z ↦ New.PointFn.ofSection b (.of ℂ) (u₂.expMap z).left)
      (by simpa [map_zero] using hg_an.differentiableAt) Φ.differentiableAt
    change (fderiv ℂ ((fun z ↦ New.PointFn.ofSection b (.of ℂ) (u₂.expMap z).left) ∘
      ⇑Φ.toContinuousLinearMap) 0) v = _
    rw [hfc, ContinuousLinearMap.fderiv]; simp [map_zero]
  | zero => simp [map_zero]
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx =>
    have hsmul : ∀ {M N : (Spec (.of ℂ)).Modules} (φ : M ⟶ N) (m : Γ(M, ⊤)),
        (φ.app ⊤).hom (c • m) = c • (φ.app ⊤).hom m := fun φ m ↦
      (φ.val.app (op ⊤)).hom.map_smul (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c) m
    dsimp only [L₁, L₂, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe] at hx ⊢
    rw [hsmul (etaEtale₂ ψ hz) x, hsmul (uniformisationCotangentHom u₁ h0₁ v), fromUnitSpecℂ.map_smul,
      hsmul (uniformisationCotangentHom u₂ h0₂ (Φ v)), fromUnitSpecℂ.map_smul, hx]

/-- Under `ψ : B₁ ⟶ B₂` étale lifting to `Φ`, `(hodgeLineEtaleIso ℂ g ψ).hom.hom` maps
`dzWedge u₂` to `Φ.toLinearMap.det • dzWedge u₁`. -/
lemma hodgeLineEtaleIso_dzWedge_two {F : Type} [Field F] [NumberField F]
    {B₁ B₂ : AbelianScheme (Spec (.of ℂ))} [New.AddObj B₁.toOver] [New.AddObj B₂.toOver]
    (g : ℕ) [SmoothOfRelativeDimension g B₁.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (u₁ : New.Uniformisation B₁.toOver (RMComplexSpace F))
    (u₂ : New.Uniformisation B₂.toOver (RMComplexSpace F))
    (h0₁ : B₁.zeroSection = (u₁.expMap 0).left) (h0₂ : B₂.zeroSection = (u₂.expMap 0).left)
    (ψ : B₁ ⟶ B₂) [Etale (AbelianScheme.toOverHom ψ).left]
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z : RMComplexSpace F, u₁.expMap z ≫ AbelianScheme.toOverHom ψ = u₂.expMap (Φ z)) :
    ((hodgeLineEtaleIso ℂ g ψ).hom.hom.val.app (op ⊤)) (dzWedge u₂ h0₂ g hg) =
      Φ.toLinearMap.det • dzWedge u₁ h0₁ g hg := by
  have hz : B₁.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B₂.zeroSection := by
    rw [h0₁, h0₂]; exact (congrArg Over.Hom.left (hΦ 0)).trans (by simp [map_zero])
  let _ := abelianOverSpecC B₁
  let _ := abelianOverSpecC B₂
  let e₁ := cotangentBasis u₁ h0₁ g hg
  let e₂ := cotangentBasis u₂ h0₂ g hg
  let σ : Fin g ≃ InfinitePlace F := (Fintype.equivFinOfCardEq hg).symm
  let v : Fin g → RMComplexSpace F := fun i ↦ Pi.single (σ i) 1
  let ω : Fin g → Γ(cotangentAtZero B₁, ⊤) := fun j ↦ (etaEtale₂ ψ hz).app ⊤ (e₂ j)
  have hcomm : ((hodgeLineEtaleIso ℂ g ψ).hom.hom.val.app (op ⊤)) (dzWedge u₂ h0₂ g hg) =
      (hodgeAlternatingWedge B₁ g) ω := by
    rw [← hodgeAlternatingWedge_basis u₂ h0₂ g hg]
    let W_C : (Spec (.of ℂ)).Modules ⥤ (Spec (.of ℂ)).Modules :=
      SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g
    let d₂ : W_C.obj (cotangentAtZero B₂) ⟶ (hodgeLine ℂ B₂ g).obj := (detPullbackIso ℂ B₂ g).hom
    let d₁_hom : W_C.obj (cotangentAtZero B₁) ⟶ (hodgeLine ℂ B₁ g).obj := (detPullbackIso ℂ B₁ g).hom
    let d₁_inv : (hodgeLine ℂ B₁ g).obj ⟶ W_C.obj (cotangentAtZero B₁) := (detPullbackIso ℂ B₁ g).inv
    let h_hom : (hodgeLine ℂ B₂ g).obj ⟶ (hodgeLine ℂ B₁ g).obj := (hodgeLineEtaleIso ℂ g ψ).hom.hom
    have hdet : ((d₂ ≫ h_hom).val.app (op ⊤))
        ((cotangentAtZero B₂).exteriorPowerAlternatingMap g (op ⊤) ⇑e₂) =
        (((SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).map (etaEtale₂ ψ hz) ≫
          d₁_hom).val.app (op ⊤))
        ((cotangentAtZero B₂).exteriorPowerAlternatingMap g (op ⊤) ⇑e₂) := by
      have hL : (d₂ ≫ h_hom ≫ d₁_inv) ≫ d₁_hom = d₂ ≫ h_hom := by
        rw [Category.assoc, Category.assoc,
          show d₁_inv ≫ d₁_hom = 𝟙 _ from (detPullbackIso ℂ B₁ g).inv_hom_id, Category.comp_id]
      rw [← hL]
      exact congrArg (fun k : W_C.obj (cotangentAtZero B₂) ⟶ W_C.obj (cotangentAtZero B₁) ↦
          ((k ≫ d₁_hom).val.app (op ⊤))
            ((cotangentAtZero B₂).exteriorPowerAlternatingMap g (op ⊤) ⇑e₂))
        (detPullbackIso_etale_comm₂ g ψ hz)
    dsimp only [hodgeAlternatingWedge, AlternatingMap.coe_mk]
    change (h_hom.val.app (op ⊤))
        ((d₂.val.app (op ⊤))
          ((cotangentAtZero B₂).exteriorPowerAlternatingMap g (op ⊤) ⇑e₂)) = _
    erw [hdet]
    refine congrArg (d₁_hom.val.app (op ⊤)) ?_
    erw [SheafOfModules.exteriorPowerAlternatingMap_apply,
      SheafOfModules.exteriorPower_map_val_app_mk,
      ← SheafOfModules.exteriorPowerAlternatingMap_apply]; rfl
  have halt : (hodgeAlternatingWedge B₁ g) ω = e₁.det ω • dzWedge u₁ h0₁ g hg := by
    rw [alternatingMap_eq_det_smul e₁ (hodgeAlternatingWedge B₁ g) ω, hodgeAlternatingWedge_basis]
  have hsmul_inv : ∀ (c : ℂ) (x : Γ((hodgeLine ℂ B₁ g).obj, ⊤)),
      ((rightUnitor (hodgeLine ℂ B₁ g)).inv.hom.app ⊤) (c • x) =
        c • ((rightUnitor (hodgeLine ℂ B₁ g)).inv.hom.app ⊤) x := fun c x ↦
    ((rightUnitor (hodgeLine ℂ B₁ g)).inv.hom.val.app (op ⊤)).hom.map_smul
      (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c) x
  have h_spec_eq : ∀ c : ℂ, toSpecℂ ⊤ c =
      Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c := fun c ↦ by
    have h_id : (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
      change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 (Spec (CommRingCat.of ℂ))
      rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id]
    dsimp only [toSpecℂ]
    rw [Scheme.Modules.baseRingToGlobalSections_apply, h_id,
      show (homOfLE (le_top : ⊤ ≤ ⊤)).op = 𝟙 (op (⊤ : (Spec (.of ℂ)).Opens)) from rfl]
    simp
  have hdet_eq : e₁.det ω = Φ.toLinearMap.det := by
    have heval_base := hodgeLinePowComplexEval_dzWedge g hg u₁ h0₁
    have heval1 := hodgeLinePowComplexEval_hodgeAlternatingWedge g hg u₁ h0₁ ω
    have h_ev_alt : (hodgeLinePowComplexEval u₁ h0₁ g hg 1)
        (((rightUnitor (hodgeLine ℂ B₁ g)).inv.hom.app ⊤) ((hodgeAlternatingWedge B₁ g) ω)) =
        e₁.det ω := by
      rw [halt, hsmul_inv, _root_.map_smul, smul_eq_mul, heval_base, mul_one]
    rw [← h_ev_alt, heval1]
    let A : Matrix (Fin g) (Fin g) ℂ :=
      Matrix.of fun i j ↦ fromUnitSpecℂ ((uniformisationCotangentHom u₂ h0₂ (v i)).app ⊤ (e₂ j))
    let M : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i k ↦ Φ (v i) (σ k)
    have hA_det : A.det = 1 := by
      have hb := hodgeLinePowComplexEval_hodgeAlternatingWedge g hg u₂ h0₂ ⇑e₂
      rw [hodgeAlternatingWedge_basis, hodgeLinePowComplexEval_dzWedge g hg u₂ h0₂] at hb
      exact hb.symm
    have hM_eq : (Matrix.of fun i j ↦
        fromUnitSpecℂ ((uniformisationCotangentHom u₁ h0₁ (v i)).app ⊤ (ω j))) = M * A := by
      ext i j
      rw [Matrix.mul_apply, Matrix.of_apply,
        uniformisationCotangentHom_etaEtale₂_eq u₁ u₂ h0₁ h0₂ ψ Φ hΦ hz]
      have hdecomp : Φ (v i) = ∑ k : Fin g, Φ (v i) (σ k) • v k := by
        ext p; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.single_apply]
        rw [Finset.sum_eq_single (σ.symm p)]
        · simp
        · intro k _ hk
          have hne : p ≠ σ k := fun h ↦ hk (σ.symm_apply_eq.mpr h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      let L : RMComplexSpace F →+ ℂ :=
        { toFun := fun w ↦ fromUnitSpecℂ ((uniformisationCotangentHom u₂ h0₂ w).app ⊤ (e₂ j))
          map_zero' := by
            have h0v : (0 : RMComplexSpace F) = (0 : ℂ) • (0 : RMComplexSpace F) :=
              (zero_smul ℂ _).symm
            have h0_hom : uniformisationCotangentHom u₂ h0₂ 0 = 0 := by
              have h := congrArg (uniformisationCotangentHom u₂ h0₂) h0v
              rw [uniformisationCotangentHom_smul, map_zero,
                Scheme.Modules.globalSectionsSmul_zero, Limits.comp_zero] at h; exact h
            have h0_val : (uniformisationCotangentHom u₂ h0₂ 0).app ⊤ (e₂ j) = 0 := by
              rw [h0_hom]; rfl
            rw [h0_val, map_zero]
          map_add' := fun w₁ w₂ ↦ by rw [uniformisationCotangentHom_add]; simp [map_add] }
      have hL_smul : ∀ (c : ℂ) (w : RMComplexSpace F), L (c • w) = c * L w := fun c w ↦ by
        change fromUnitSpecℂ ((uniformisationCotangentHom u₂ h0₂ (c • w)).app ⊤ (e₂ j)) = _
        rw [uniformisationCotangentHom_smul]
        have h_act :
            ((uniformisationCotangentHom u₂ h0₂ w ≫
              (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)).app ⊤) (e₂ j) =
            c • ((uniformisationCotangentHom u₂ h0₂ w).app ⊤ (e₂ j)) := by
          change (((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)).app ⊤)
            ((uniformisationCotangentHom u₂ h0₂ w).app ⊤ (e₂ j)) = _
          rw [Scheme.Modules.globalSectionsSmul_app,
            show ((Spec (.of ℂ)).presheaf.map (TopologicalSpace.Opens.leTop ⊤).op)
              (toSpecℂ ⊤ c) = Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c by
              rw [h_spec_eq c, Subsingleton.elim (TopologicalSpace.Opens.leTop ⊤).op (𝟙 _),
                CategoryTheory.Functor.map_id]; simp]
          rfl
        rw [h_act, _root_.map_smul, smul_eq_mul]; rfl
      change L (Φ (v i)) = _
      rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [M]; rw [hL_smul, Matrix.of_apply]; rfl
    rw [hM_eq, Matrix.det_mul, hA_det, mul_one]
    let bF : Module.Basis (Fin g) ℂ (RMComplexSpace F) :=
      (Pi.basisFun ℂ (InfinitePlace F)).reindex σ.symm
    have hM_mat : M = (LinearMap.toMatrix bF bF Φ.toLinearMap)ᵀ := by
      ext i k; simp [M, LinearMap.toMatrix_apply, bF, v]
    rw [hM_mat, Matrix.det_transpose, LinearMap.det_toMatrix]
  rw [hcomm, halt, hdet_eq]

/-- **Two-object étale Hodge complex determinant:** if `ψ : B₁ ⟶ B₂` is an étale morphism of
abelian schemes over `Spec (.of ℂ)` lifting along `u₁, u₂` to `Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F`,
then `hodgeLineEtaleIso ℂ g ψ` intertwines `(hodgeLineComplexIso u₁).symm` and
`(hodgeLineComplexIso u₂).symm` by `Φ.toLinearMap.det`. -/
theorem hodgeLineEtaleIso_complex_of_unif_two {F : Type} [Field F] [NumberField F]
    {B₁ B₂ : AbelianScheme (Spec (.of ℂ))} [New.AddObj B₁.toOver] [New.AddObj B₂.toOver]
    (g : ℕ) [SmoothOfRelativeDimension g B₁.toOver.hom] [SmoothOfRelativeDimension g B₂.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (u₁ : New.Uniformisation B₁.toOver (RMComplexSpace F))
    (u₂ : New.Uniformisation B₂.toOver (RMComplexSpace F))
    (h0₁ : B₁.zeroSection = (u₁.expMap 0).left) (h0₂ : B₂.zeroSection = (u₂.expMap 0).left)
    (ψ : B₁ ⟶ B₂) [Etale (AbelianScheme.toOverHom ψ).left]
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z : RMComplexSpace F, u₁.expMap z ≫ AbelianScheme.toOverHom ψ = u₂.expMap (Φ z)) :
    (hodgeLineEtaleIso ℂ g ψ).hom ≫ (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom =
      (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫
        ObjectProperty.homMk
          ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det)) := by
  have h_unit_ext : ∀ {L : InvertibleSheaf (Spec (.of ℂ))}
      (f₁ f₂ : SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf ⟶ L.obj),
      f₁.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) = f₂.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) →
      f₁ = f₂ := fun {L} f₁ f₂ h ↦
    L.obj.unitHomEquivTop.injective (by
      rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]; exact h)
  have hfwd : (hodgeLineComplexIso u₂ h0₂ g hg).hom ≫ (hodgeLineEtaleIso ℂ g ψ).hom =
      ObjectProperty.homMk
        ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det)) ≫
        (hodgeLineComplexIso u₁ h0₁ g hg).hom := by
    apply ObjectProperty.hom_ext
    refine h_unit_ext _ _ ?_
    have h1_eval : ∀ {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver]
        [SmoothOfRelativeDimension g B.toOver.hom]
        (u : New.Uniformisation B.toOver (RMComplexSpace F)) (h0 : B.zeroSection = (u.expMap 0).left),
        (hodgeLineComplexIso u h0 g hg).hom.hom.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) =
          dzWedge u h0 g hg := fun u h0 ↦ by
      dsimp only [hodgeLineComplexIso, hodgeLineTrivMor]
      erw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
      have hsec : (((hodgeLine ℂ _ g).obj.sectionsEquivTop).symm (dzWedge u h0 g hg)).eval (op ⊤) =
          dzWedge u h0 g hg :=
        ((hodgeLine ℂ _ g).obj.sectionsEquivTop_apply _).symm.trans
          ((hodgeLine ℂ _ g).obj.sectionsEquivTop.apply_symm_apply _)
      change (1 : Γ(Spec (.of ℂ), ⊤)) •
          (((hodgeLine ℂ _ g).obj.sectionsEquivTop).symm (dzWedge u h0 g hg)).eval (op ⊤) = _
      rw [hsec]; erw [one_smul]
    have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
        (toSpecℂ ⊤ Φ.toLinearMap.det) = toSpecℂ ⊤ Φ.toLinearMap.det := by
      rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
        (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
    have hL : ((hodgeLineComplexIso u₂ h0₂ g hg).hom.hom ≫
        (hodgeLineEtaleIso ℂ g ψ).hom.hom).val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) =
        Φ.toLinearMap.det • dzWedge u₁ h0₁ g hg := by
      change (hodgeLineEtaleIso ℂ g ψ).hom.hom.val.app (op ⊤)
          ((hodgeLineComplexIso u₂ h0₂ g hg).hom.hom.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤))) = _
      rw [h1_eval u₂ h0₂]
      exact hodgeLineEtaleIso_dzWedge_two g hg u₁ u₂ h0₁ h0₂ ψ Φ hΦ
    have hR : ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det) ≫
        (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom).val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) =
        Φ.toLinearMap.det • dzWedge u₁ h0₁ g hg := by
      let oneU : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) := (1 : Γ(Spec (.of ℂ), ⊤))
      change (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom.app ⊤
          (((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det)).app ⊤
            oneU) = _
      rw [Scheme.Modules.globalSectionsSmul_app]
      change (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom.app ⊤
          ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
            (toSpecℂ ⊤ Φ.toLinearMap.det)) • oneU) = _
      rw [hmap, ← baseRingToGlobalSections_specC,
        (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom.app_smul,
        Scheme.Modules.base_smul_globalSections]
      congr 1
      exact h1_eval u₁ h0₁
    exact hL.trans hR.symm
  calc (hodgeLineEtaleIso ℂ g ψ).hom ≫ (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom
      = (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫
          ((hodgeLineComplexIso u₂ h0₂ g hg).hom ≫ (hodgeLineEtaleIso ℂ g ψ).hom) ≫
          (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom := by
        simp only [Iso.symm_hom, Iso.inv_hom_id_assoc, Category.assoc]
    _ = (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫
          ObjectProperty.homMk
            ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det)) := by
        simp only [hfwd, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Pullback of `hodgeIso_of_etaleIsog S g φ` for any étale `φ : A₁ ⟶ A₂` over `S` to a complex
point `x : Spec (.of ℂ) ⟶ S` intertwines the fiber complex trivializations by `Φ.toLinearMap.det`. -/
theorem hodgeIso_of_etaleIsog_pullback_complex_of_unif_two {F : Type} [Field F] [NumberField F]
    {S : Scheme.{0}} {A₁ A₂ : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A₁.toOver.hom] [SmoothOfRelativeDimension g A₂.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (φ : A₁ ⟶ A₂) [Etale (AbelianScheme.toOverHom φ).left]
    (x : Spec (.of ℂ) ⟶ S)
    [New.AddObj (A₁.baseChange x).toOver] [New.AddObj (A₂.baseChange x).toOver]
    (u₁ : New.Uniformisation (A₁.baseChange x).toOver (RMComplexSpace F))
    (u₂ : New.Uniformisation (A₂.baseChange x).toOver (RMComplexSpace F))
    (h0₁ : (A₁.baseChange x).zeroSection = (u₁.expMap 0).left)
    (h0₂ : (A₂.baseChange x).zeroSection = (u₂.expMap 0).left)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z : RMComplexSpace F,
      u₁.expMap z ≫ AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor x).map φ) =
        u₂.expMap (Φ z)) :
    have := smooth_baseChange A₁ g x
    have := smooth_baseChange A₂ g x
    (InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog S g φ).hom ≫
        (globalHodgeLinePullbackIso S A₁ g ℂ x).hom ≫
        (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom =
      (globalHodgeLinePullbackIso S A₂ g ℂ x).hom ≫
        (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫
        ObjectProperty.homMk
          ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det)) := by
  have := smooth_baseChange A₁ g x
  have := smooth_baseChange A₂ g x
  have hEt : Etale (AbelianScheme.toOverHom ((AbelianScheme.baseChangeFunctor x).map φ)).left :=
    etale_baseChangeFunctor_map φ x
  rw [hodgeIso_of_etaleIsog_pullback_spec S g φ ℂ x]
  dsimp only [localGlobalHodgeEtaleIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  exact @hodgeLineEtaleIso_complex_of_unif_two F _ _ _ _ _ _ g _ _ hg u₁ u₂ h0₁ h0₂
    ((AbelianScheme.baseChangeFunctor x).map φ) hEt Φ hΦ

end TwoObjComplexEvalDet

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
