module

public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaLattice
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondComplexAux
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeSpan
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCTools
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeEval
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Complex Fiber Evaluation of `hodgeLineEtaleIso` via Uniformisation

Over `Spec (.of ℂ)`, proves `hodgeLineEtaleIso_complex_of_unif`: if an étale endomorphism
`ψ : B ⟶ B` lifts along a uniformisation `u : Uniformisation B.toOver (RMComplexSpace F)` to
`Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F` (`u.expMap z ≫ ψ = u.expMap (Φ z)`), then
`(hodgeLineEtaleIso ℂ g ψ).hom.hom =
  (hodgeLine ℂ B g).obj.globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section ComplexEvalDet

private lemma ofSection_app_left {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
    (x : Γ(Y, U)) {t : Spec (.of ℂ) ⟶ X} (ht : New.LandsIn t (f ⁻¹ᵁ U))
    (htf : New.LandsIn (t ≫ f) U) :
    New.PointFn.ofSection (f.app U x) (.of ℂ) t = New.PointFn.ofSection x (.of ℂ) (t ≫ f) := by
  rw [New.PointFn.ofSection_eq ht, New.PointFn.ofSection_eq htf]; rfl

private lemma uniformisationCotangentHom_etaEtale_eq {F : Type} [Field F] [NumberField F]
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver]
    (u : New.Uniformisation B.toOver (RMComplexSpace F))
    (h0 : B.zeroSection = (u.expMap 0).left)
    (ψ : B ⟶ B) (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z : RMComplexSpace F, u.expMap z ≫ AbelianScheme.toOverHom ψ = u.expMap (Φ z))
    (hz : B.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B.zeroSection)
    (v : RMComplexSpace F) (ω : Γ(cotangentAtZero B, ⊤)) :
    fromUnitSpecℂ ((uniformisationCotangentHom u h0 v).app ⊤ ((etaEtale ψ hz).app ⊤ ω)) =
      fromUnitSpecℂ ((uniformisationCotangentHom u h0 (Φ v)).app ⊤ ω) := by
  let f := (AbelianScheme.toOverHom ψ).left
  let pt : Spec (.of ℂ) := ⟨⊥, inferInstance⟩
  have hpt : ∀ x : Spec (.of ℂ), x = pt := fun x ↦
    PrimeSpectrum.ext (Ideal.eq_bot_of_prime (h := x.isPrime) x.asIdeal)
  obtain ⟨_, ⟨U₀, hU_aff, rfl⟩, hU_mem, _⟩ :=
    B.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (B.zeroSection.base pt))
      isOpen_univ
  let U₀aff : B.toScheme.affineOpens := ⟨U₀, hU_aff⟩
  have hU_top : B.zeroSection ⁻¹ᵁ (U₀aff : B.toScheme.Opens) = ⊤ :=
    TopologicalSpace.Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ by rw [hpt x]; exact hU_mem)
  have hV : New.LandsIn B.zeroSection (U₀aff : B.toScheme.Opens) :=
    (landsIn_iff_preimage_eq_top _ _).mpr hU_top
  have hBU_top : B.zeroSection ⁻¹ᵁ (f ⁻¹ᵁ (U₀aff : B.toScheme.Opens)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hz, hU_top]
  have hspan := cotangentPullbackD_span B U₀aff (𝟙 (Spec (.of ℂ))) hV B (𝟙 B.toScheme)
    IsPullback.of_id_fst rfl
  let L₁ : Γ(cotangentAtZero B, ⊤) →+ ℂ :=
    fromUnitSpecℂ.toAddMonoidHom.comp
      (((uniformisationCotangentHom u h0 v).app ⊤).hom.comp ((etaEtale ψ hz).app ⊤).hom)
  let L₂ : Γ(cotangentAtZero B, ⊤) →+ ℂ :=
    fromUnitSpecℂ.toAddMonoidHom.comp ((uniformisationCotangentHom u h0 (Φ v)).app ⊤).hom
  change L₁ ω = L₂ ω
  have h_mem : ω ∈ Submodule.span ℂ (Set.range fun b : Γ(B.toScheme, U₀aff) ↦
      (cotangentAtZero B).presheaf.map (eqToHom hU_top.symm).op
        (cotangentPullbackD B (U₀aff : B.toScheme.Opens) b)) := by
    have h_eq : ∀ b : Γ(B.toScheme, U₀aff),
        (cotangentAtZero B).presheaf.map (eqToHom hU_top.symm).op
            (cotangentPullbackD B (U₀aff : B.toScheme.Opens) b) =
          (cotangentAtZero B).presheaf.map
              (eqToHom (show B.zeroSection ⁻¹ᵁ (𝟙 B.toScheme ⁻¹ᵁ (U₀aff : B.toScheme.Opens)) = ⊤ by
                change B.zeroSection ⁻¹ᵁ U₀aff = ⊤; exact hU_top).symm).op
            (cotangentPullbackD B (𝟙 B.toScheme ⁻¹ᵁ (U₀aff : B.toScheme.Opens))
              (Scheme.Hom.app (𝟙 B.toScheme) U₀aff b)) := fun _ ↦ rfl
    simpa only [h_eq, hspan] using Submodule.mem_top
  induction h_mem using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨b, rfl⟩ := hb
    dsimp only [L₁, L₂, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    erw [etaEtale_app_cotangent ψ hz U₀aff hU_top hBU_top b]
    rw [uniformisationCotangentHom_chart_pullback_eq_fderiv u h0 v (f ⁻¹ᵁ U₀aff)
        ((landsIn_iff_preimage_eq_top _ _).mpr hBU_top) hBU_top (f.app U₀aff b),
      uniformisationCotangentHom_chart_pullback_eq_fderiv u h0 (Φ v) U₀aff hV hU_top b]
    have hhol := (u.immersive 0).1
    have hL0 : New.LandsIn (New.atGeneric ⇑u.expMap 0) (f ⁻¹ᵁ (U₀aff : B.toScheme.Opens)) := by
      change New.LandsIn (u.expMap 0).left _; rw [← h0]
      exact (landsIn_iff_preimage_eq_top _ _).mpr hBU_top
    have hL0' : New.LandsIn (New.atGeneric ⇑u.expMap 0) (U₀aff : B.toScheme.Opens) := by
      change New.LandsIn (u.expMap 0).left _; rw [← h0]; exact hV
    obtain ⟨hf_ev, _⟩ := hhol (New.PointFn.isRegularOn_ofSection (f.app U₀aff b)) hL0
    obtain ⟨_, hg_an⟩ := hhol (New.PointFn.isRegularOn_ofSection b) hL0'
    have hev : (fun z ↦ New.PointFn.ofSection (f.app U₀aff b) (.of ℂ) (u.expMap z).left) =ᶠ[nhds 0]
        (fun z ↦ New.PointFn.ofSection b (.of ℂ) (u.expMap (Φ z)).left) := by
      filter_upwards [hf_ev] with z hz_land
      change New.LandsIn (u.expMap z).left _ at hz_land
      have htf : New.LandsIn ((u.expMap z).left ≫ f) U₀aff := by
        rw [landsIn_iff_preimage_eq_top, Scheme.Hom.comp_preimage]
        exact (landsIn_iff_preimage_eq_top _ _).mp hz_land
      rw [ofSection_app_left f U₀aff b hz_land htf]
      exact congrArg (New.PointFn.ofSection b (.of ℂ)) (congrArg Over.Hom.left (hΦ z))
    rw [hev.fderiv_eq]
    have hfc := fderiv_comp (0 : RMComplexSpace F) (f := Φ.toContinuousLinearMap)
      (g := fun z ↦ New.PointFn.ofSection b (.of ℂ) (u.expMap z).left)
      (by simpa [map_zero] using hg_an.differentiableAt) Φ.differentiableAt
    change (fderiv ℂ ((fun z ↦ New.PointFn.ofSection b (.of ℂ) (u.expMap z).left) ∘
      ⇑Φ.toContinuousLinearMap) 0) v = _
    rw [hfc, ContinuousLinearMap.fderiv]; simp [map_zero]
  | zero => simp [map_zero]
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx =>
    have hsmul : ∀ {M N : (Spec (.of ℂ)).Modules} (φ : M ⟶ N) (m : Γ(M, ⊤)),
        (φ.app ⊤).hom (c • m) = c • (φ.app ⊤).hom m := fun φ m ↦
      (φ.val.app (op ⊤)).hom.map_smul (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c) m
    dsimp only [L₁, L₂, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe] at hx ⊢
    rw [hsmul (etaEtale ψ hz) x, hsmul (uniformisationCotangentHom u h0 v), fromUnitSpecℂ.map_smul,
      hsmul (uniformisationCotangentHom u h0 (Φ v)), fromUnitSpecℂ.map_smul, hx]

lemma hodgeLineEtaleIso_complex_of_unif {F : Type} [Field F] [NumberField F]
    {B : AbelianScheme (Spec (.of ℂ))} [New.AddObj B.toOver]
    (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (hg : Fintype.card (NumberField.InfinitePlace F) = g)
    (u : New.Uniformisation B.toOver (RMComplexSpace F))
    (h0 : B.zeroSection = (u.expMap 0).left)
    (ψ : B ⟶ B) [Etale (AbelianScheme.toOverHom ψ).left]
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ : ∀ z : RMComplexSpace F, u.expMap z ≫ AbelianScheme.toOverHom ψ = u.expMap (Φ z)) :
    (hodgeLineEtaleIso ℂ g ψ).hom.hom =
      (hodgeLine ℂ B g).obj.globalSectionsSmul (toSpecℂ ⊤ Φ.toLinearMap.det) := by
  have hz : B.zeroSection ≫ (AbelianScheme.toOverHom ψ).left = B.zeroSection := by
    rw [h0]; exact (congrArg Over.Hom.left (hΦ 0)).trans (by simp [map_zero])
  let _ := abelianOverSpecC B
  obtain ⟨r, hr⟩ :=
    (Scheme.Modules.globalSectionsAction_bijective (hodgeLine ℂ B g).obj).2
      { asHom := (hodgeLineEtaleIso ℂ g ψ).hom.hom }
  have hr' : (hodgeLine ℂ B g).obj.globalSectionsSmul r = (hodgeLineEtaleIso ℂ g ψ).hom.hom := by
    simpa [Scheme.Modules.globalSectionsAction_apply] using congrArg (·.asHom) hr
  suffices hr_eq : r = toSpecℂ ⊤ Φ.toLinearMap.det by rw [← hr', hr_eq]
  let e := cotangentBasis u h0 g hg
  let σ : Fin g ≃ NumberField.InfinitePlace F := (Fintype.equivFinOfCardEq hg).symm
  let v : Fin g → RMComplexSpace F := fun i ↦ Pi.single (σ i) 1
  let ω : Fin g → Γ(cotangentAtZero B, ⊤) := fun j ↦ (etaEtale ψ hz).app ⊤ (e j)
  have hcomm : ((hodgeLineEtaleIso ℂ g ψ).hom.hom.val.app (op ⊤)) (dzWedge u h0 g hg) =
      (hodgeAlternatingWedge B g) ω := by
    rw [← hodgeAlternatingWedge_basis u h0 g hg]
    let W_C : (Spec (.of ℂ)).Modules ⥤ (Spec (.of ℂ)).Modules :=
      SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g
    let d_hom : W_C.obj (cotangentAtZero B) ⟶ (hodgeLine ℂ B g).obj := (detPullbackIso ℂ B g).hom
    let d_inv : (hodgeLine ℂ B g).obj ⟶ W_C.obj (cotangentAtZero B) := (detPullbackIso ℂ B g).inv
    let h_hom : (hodgeLine ℂ B g).obj ⟶ (hodgeLine ℂ B g).obj := (hodgeLineEtaleIso ℂ g ψ).hom.hom
    have hdet : ((d_hom ≫ h_hom).val.app (op ⊤))
        ((cotangentAtZero B).exteriorPowerAlternatingMap g (op ⊤) ⇑e) =
        (((SheafOfModules.exteriorPower (Spec (.of ℂ)).sheaf g).map (etaEtale ψ hz) ≫
          d_hom).val.app (op ⊤))
        ((cotangentAtZero B).exteriorPowerAlternatingMap g (op ⊤) ⇑e) := by
      have hL : (d_hom ≫ h_hom ≫ d_inv) ≫ d_hom = d_hom ≫ h_hom := by
        rw [Category.assoc, Category.assoc,
          show d_inv ≫ d_hom = 𝟙 _ from (detPullbackIso ℂ B g).inv_hom_id, Category.comp_id]
      rw [← hL]
      exact congrArg (fun k : W_C.obj (cotangentAtZero B) ⟶ W_C.obj (cotangentAtZero B) ↦
          ((k ≫ d_hom).val.app (op ⊤))
            ((cotangentAtZero B).exteriorPowerAlternatingMap g (op ⊤) ⇑e))
        (detPullbackIso_etale_comm g ψ hz)
    dsimp only [hodgeAlternatingWedge, AlternatingMap.coe_mk]
    change (h_hom.val.app (op ⊤))
        ((d_hom.val.app (op ⊤))
          ((cotangentAtZero B).exteriorPowerAlternatingMap g (op ⊤) ⇑e)) = _
    erw [hdet]
    refine congrArg (d_hom.val.app (op ⊤)) ?_
    erw [SheafOfModules.exteriorPowerAlternatingMap_apply,
      SheafOfModules.exteriorPower_map_val_app_mk,
      ← SheafOfModules.exteriorPowerAlternatingMap_apply]; rfl
  have heval_base := hodgeLinePowComplexEval_dzWedge g hg u h0
  have heval1 := hodgeLinePowComplexEval_hodgeAlternatingWedge g hg u h0 ω
  have halt : (hodgeAlternatingWedge B g) ω = e.det ω • dzWedge u h0 g hg := by
    rw [alternatingMap_eq_det_smul e (hodgeAlternatingWedge B g) ω, hodgeAlternatingWedge_basis]
  have hsmul_inv : ∀ (c : ℂ) (x : Γ((hodgeLine ℂ B g).obj, ⊤)),
      ((rightUnitor (hodgeLine ℂ B g)).inv.hom.app ⊤) (c • x) =
        c • ((rightUnitor (hodgeLine ℂ B g)).inv.hom.app ⊤) x := fun c x ↦
    ((rightUnitor (hodgeLine ℂ B g)).inv.hom.val.app (op ⊤)).hom.map_smul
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
  have hdet_eq : e.det ω = Φ.toLinearMap.det := by
    have h_ev_alt : (hodgeLinePowComplexEval u h0 g hg 1)
        (((rightUnitor (hodgeLine ℂ B g)).inv.hom.app ⊤) ((hodgeAlternatingWedge B g) ω)) =
        e.det ω := by
      rw [halt, hsmul_inv, _root_.map_smul, smul_eq_mul, heval_base, mul_one]
    rw [← h_ev_alt, heval1]
    let A : Matrix (Fin g) (Fin g) ℂ :=
      Matrix.of fun i j ↦ fromUnitSpecℂ ((uniformisationCotangentHom u h0 (v i)).app ⊤ (e j))
    let M : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i k ↦ Φ (v i) (σ k)
    have hA_det : A.det = 1 := by
      have hb := hodgeLinePowComplexEval_hodgeAlternatingWedge g hg u h0 ⇑e
      rw [hodgeAlternatingWedge_basis, heval_base] at hb; exact hb.symm
    have hM_eq : (Matrix.of fun i j ↦
        fromUnitSpecℂ ((uniformisationCotangentHom u h0 (v i)).app ⊤ (ω j))) = M * A := by
      ext i j
      rw [Matrix.mul_apply, Matrix.of_apply, uniformisationCotangentHom_etaEtale_eq u h0 ψ Φ hΦ hz]
      have hdecomp : Φ (v i) = ∑ k : Fin g, Φ (v i) (σ k) • v k := by
        ext p; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.single_apply]
        rw [Finset.sum_eq_single (σ.symm p)]
        · simp
        · intro k _ hk
          have hne : p ≠ σ k := fun h ↦ hk (σ.symm_apply_eq.mpr h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      let L : RMComplexSpace F →+ ℂ :=
        { toFun := fun w ↦ fromUnitSpecℂ ((uniformisationCotangentHom u h0 w).app ⊤ (e j))
          map_zero' := by
            have h0v : (0 : RMComplexSpace F) = (0 : ℂ) • (0 : RMComplexSpace F) :=
              (zero_smul ℂ _).symm
            have h0_hom : uniformisationCotangentHom u h0 0 = 0 := by
              have h := congrArg (uniformisationCotangentHom u h0) h0v
              rw [uniformisationCotangentHom_smul, map_zero,
                Scheme.Modules.globalSectionsSmul_zero, Limits.comp_zero] at h; exact h
            have h0_val : (uniformisationCotangentHom u h0 0).app ⊤ (e j) = 0 := by
              rw [h0_hom]; rfl
            rw [h0_val, map_zero]
          map_add' := fun w₁ w₂ ↦ by rw [uniformisationCotangentHom_add]; simp [map_add] }
      have hL_smul : ∀ (c : ℂ) (w : RMComplexSpace F), L (c • w) = c * L w := fun c w ↦ by
        change fromUnitSpecℂ ((uniformisationCotangentHom u h0 (c • w)).app ⊤ (e j)) = _
        rw [uniformisationCotangentHom_smul]
        have h_act :
            ((uniformisationCotangentHom u h0 w ≫
              (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)).app ⊤) (e j) =
            c • ((uniformisationCotangentHom u h0 w).app ⊤ (e j)) := by
          change (((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)).app ⊤)
            ((uniformisationCotangentHom u h0 w).app ⊤ (e j)) = _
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
      dsimp only [M]
      rw [hL_smul, Matrix.of_apply]
      rfl
    rw [hM_eq, Matrix.det_mul, hA_det, mul_one]
    let bF : Module.Basis (Fin g) ℂ (RMComplexSpace F) :=
      (Pi.basisFun ℂ (NumberField.InfinitePlace F)).reindex σ.symm
    have hM_mat : M = (LinearMap.toMatrix bF bF Φ.toLinearMap)ᵀ := by
      ext i k; simp [M, LinearMap.toMatrix_apply, bF, v]
    rw [hM_mat, Matrix.det_transpose, LinearMap.det_toMatrix]
  have hr_eq_inv : r = toSpecℂ ⊤ ((Scheme.ΓSpecIso (.of ℂ)).hom.hom r) := by
    have h1 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id r
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_id, RingHom.id_apply] at h1
    dsimp only [toSpecℂ]
    change _ = ((Spec (.of ℂ)).presheaf.map _).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom _)
    rw [show (Spec (.of ℂ)).presheaf.map (homOfLE (le_top : ⊤ ≤ ⊤)).op = 𝟙 _ by
      exact (Spec (.of ℂ)).presheaf.map_id (op ⊤)]
    exact h1.symm
  have hr_act : ((hodgeLine ℂ B g).obj.globalSectionsSmul r).val.app (op ⊤) (dzWedge u h0 g hg) =
      ((Scheme.ΓSpecIso (.of ℂ)).hom.hom r) • dzWedge u h0 g hg := by
    have hr_b : r = Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ))
        ((Scheme.ΓSpecIso (.of ℂ)).hom.hom r) := by
      conv_lhs => rw [hr_eq_inv, h_spec_eq]
    conv_lhs => rw [hr_b]
    change (((hodgeLine ℂ B g).obj.globalSectionsSmul _).app ⊤) (dzWedge u h0 g hg) = _
    rw [Scheme.Modules.globalSectionsSmul_app,
      show TopologicalSpace.Opens.leTop (⊤ : (Spec (.of ℂ)).Opens) = 𝟙 ⊤ from rfl,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  have hact_dz : ((Scheme.ΓSpecIso (.of ℂ)).hom.hom r) • dzWedge u h0 g hg =
      e.det ω • dzWedge u h0 g hg := by rw [← hr_act, ← halt, ← hcomm, ← hr']
  have h1 := congrArg (fun s ↦ (hodgeLinePowComplexEval u h0 g hg 1)
      (((rightUnitor (hodgeLine ℂ B g)).inv.hom.app ⊤) s)) hact_dz
  rw [hsmul_inv, hsmul_inv, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul,
    heval_base, mul_one, mul_one] at h1
  rw [hr_eq_inv, h1, hdet_eq]

end ComplexEvalDet

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
