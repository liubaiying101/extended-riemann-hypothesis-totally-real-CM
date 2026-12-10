module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.HodgeLocalDet
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentChartPullback
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentMinor
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.MinorGenerates
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Chart Hodge Minor Generation at a Local Stalk

Bridges `CotangentMinor` to `RMConcreteFamily` at any `η : U_f` via `q = U_f.fromSpecStalk η`:
`transport_open_hodge_section_gen` (over arbitrary `R'`), `exists_minor_generates_at_localPoint`
(projective chart minor generation), and `exists_rmHodge_minor_generates_at_stalk`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section GenTransport

/-- Transport a local section of `hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g` on
`W ⊆ Spec (.of Γ(S, V))` to `globalHodgeLine S A g` on `hV.fromSpec ''ᵁ W`, compatibly with
pullback along `f = φ ≫ hV.fromSpec : Spec (.of R') ⟶ S` for any commutative ring `R'`. -/
theorem transport_open_hodge_section_gen {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (V : S.Opens) (hV : IsAffineOpen V)
    (W : (Spec (.of Γ(S, V))).Opens)
    (s : haveI := smooth_baseChange A g hV.fromSpec
      Γ((hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g).obj, W)) :
    ∃ s_S : Γ((globalHodgeLine S A g).obj, hV.fromSpec ''ᵁ W),
      ∀ {R' : Type} [CommRing R'] (f : Spec (.of R') ⟶ S)
        (φ : Spec (.of R') ⟶ Spec (.of Γ(S, V)))
        (hφ : φ ≫ hV.fromSpec = f) (hW : New.LandsIn φ W),
        have := smooth_baseChange A g hV.fromSpec
        have := smooth_baseChange A g f
        (globalHodgeLinePullbackModIso S A g R' f).hom.app ⊤
          (f.pullbackSectionsLE (globalHodgeLine S A g).obj (hV.fromSpec ''ᵁ W) ⊤
            ((landsIn_iff_preimage_eq_top_gen f (hV.fromSpec ''ᵁ W)).mp (by
              rw [← hφ]; exact fun x _ ↦ ⟨φ x, hW (Set.mem_univ x), rfl⟩)).ge s_S) =
        (hodgeLinePullbackModIso A g hV.fromSpec f φ hφ).hom.app ⊤
          (φ.pullbackSectionsLE (hodgeLine Γ(S, V) (A.baseChange hV.fromSpec) g).obj W ⊤
            ((landsIn_iff_preimage_eq_top_gen φ W).mp hW).ge s) := by
  have := smooth_baseChange A g hV.fromSpec
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let M := (globalHodgeLine S A g).obj
  let e_V := globalHodgeLinePullbackModIso S A g Γ(S, V) hV.fromSpec
  let s_M : Γ(M.restrict hV.fromSpec, W) :=
    ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).inv.app M).app W (e_V.inv.app W s)
  let s_S : Γ(M, hV.fromSpec ''ᵁ W) := (M.restrictAppIso hV.fromSpec W).hom s_M
  refine ⟨s_S, fun {R'} _ f φ hφ hW ↦ ?_⟩
  subst hφ
  have := smooth_baseChange A g (φ ≫ hV.fromSpec)
  have h1 : hV.fromSpec.pullbackSectionsLE M (hV.fromSpec ''ᵁ W) W
      (hV.fromSpec.preimage_image_eq W).ge s_S = e_V.inv.app W s := by
    have hr := M.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv hV.fromSpec W s_S
    rw [← hr]
    have hinv : (M.restrictAppIso hV.fromSpec W).inv s_S = s_M := by
      dsimp only [s_S]
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
    rw [hinv]
    exact congrArg (fun a : (Scheme.Modules.pullback hV.fromSpec).obj M ⟶
        (Scheme.Modules.pullback hV.fromSpec).obj M ↦ a.app W (e_V.inv.app W s))
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app M).inv_hom_id
  rw [globalHodgeLinePullbackModIso_comp S A g hV.fromSpec φ]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_comp hV.fromSpec M (hV.fromSpec ''ᵁ W) φ W
    (hV.fromSpec.preimage_image_eq W).ge ((landsIn_iff_preimage_eq_top_gen φ W).mp hW).ge s_S,
    h1, Scheme.Hom.pullbackSectionsLE_naturality]
  congr 1
  dsimp only [e_V]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

end GenTransport

section LocalPointMinor

/-- **P4 (chart minor generation over a local ring).** Given an abelian scheme `A` over
`Spec (.of R₀)` equipped with a projective embedding `N_A : LineBundle A ι` and a local ring point
`φ : Spec (.of R') ⟶ Spec (.of R₀)`, there exist a chart index `i₀ : ι`, an affine chart
presentation `π_alg : MvPolynomial ι R₀ →+* Γ(A, N_A.opens i₀)`, and an injective `g`-tuple
`S : Fin g → ι` whose `chartHodgeSection` pulls back to a global generator of `hodgeLine R' B g`
on `Spec (.of R')`. -/
theorem exists_minor_generates_at_localPoint {R₀ R' : Type} [CommRing R₀] [CommRing R']
    [IsLocalRing R'] (A : AbelianScheme (Spec (.of R₀))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {ι : Type} [Fintype ι]
    (N_A : New.LineBundle A.toScheme ι) (hEmb : N_A.IsProjEmbedding A.toOver.hom)
    (φ : Spec (.of R') ⟶ Spec (.of R₀)) (B : AbelianScheme (Spec (.of R')))
    [SmoothOfRelativeDimension g B.toOver.hom] (p_φ : B.toScheme ⟶ A.toScheme)
    (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    ∃ (i₀ : ι) (_hU : IsAffineOpen (N_A.opens i₀))
      (f : Fin g → Γ(A.toScheme, N_A.opens i₀)),
      New.LandsIn φ (A.zeroSection ⁻¹ᵁ N_A.opens i₀) ∧
      ∀ hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ N_A.opens i₀),
        ((Scheme.Modules.pullback φ).obj (hodgeLine R₀ A g).obj).nonvanishingLocus
          (φ.pullbackSectionsLE (hodgeLine R₀ A g).obj (A.zeroSection ⁻¹ᵁ N_A.opens i₀) ⊤
            ((landsIn_iff_preimage_eq_top_gen φ (A.zeroSection ⁻¹ᵁ N_A.opens i₀)).mp hV).ge
            (chartHodgeSection R₀ A g (N_A.opens i₀) f)) = ⊤ := by
  have hcov : ((φ ≫ A.zeroSection) (IsLocalRing.closedPoint R')) ∈ ⨆ i : ι, N_A.opens i := by
    rw [N_A.cover]; trivial
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  obtain ⟨hU, π_alg, hπ_surj, hπ_base, _⟩ := hEmb.exists_affine_chart i₀
  let U : A.toScheme.affineOpens := ⟨N_A.opens i₀, hU⟩
  have hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U.val) :=
    landsIn_specLocalRing_of_closedPoint φ hi₀
  let _ : B.toScheme.Over (Spec (.of R')) := ⟨B.toOver.hom⟩
  have _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of R')) := ‹_›
  let M_cot := (Scheme.Modules.pullback B.zeroSection).obj (B.toScheme.relativeDifferentials R')
  let _ : Module R' Γ(M_cot, ⊤) := Scheme.Modules.globalSectionsBaseModule R' (Spec (.of R')) M_cot
  let hB_top : B.zeroSection ⁻¹ᵁ (p_φ ⁻¹ᵁ U.val) = ⊤ :=
    (landsIn_iff_preimage_eq_top_gen B.zeroSection (p_φ ⁻¹ᵁ U.val)).mp
      (by rwa [New.landsIn_preimage, hz, ← New.landsIn_preimage])
  let v : ι → Γ(M_cot, ⊤) := fun j ↦
    M_cot.presheaf.map (eqToHom hB_top.symm).op
      (B.zeroSection.pullbackSections (B.toScheme.relativeDifferentials R') (p_φ ⁻¹ᵁ U.val)
        ((B.toScheme.universalDerivation R').d (X := op (p_φ ⁻¹ᵁ U.val))
          (p_φ.app U.val (π_alg (MvPolynomial.X j)))))
  have hv_span : Submodule.span R' (Set.range v) = ⊤ :=
    cotangentPullbackD_span_of_surjective A U π_alg hπ_surj hπ_base φ hV B p_φ H hz
  let E_fix := (FiniteLocallyFreeSheaf.FixedRank.pullback B.zeroSection).obj
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R' B.toScheme g)
  have hE : M_cot = E_fix.obj.obj := by
    dsimp only [M_cot, E_fix]
    rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      FiniteLocallyFreeSheaf.pullback_obj_obj,
      FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj]
  let e_M : Γ(M_cot, ⊤) ≃ₗ[R'] (moduleSpecΓFunctor (R := .of R')).obj M_cot :=
    Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv M_cot
  let M₀ := (moduleSpecΓFunctor (R := .of R')).obj M_cot
  have hFree : Module.Free R' M₀ := by
    change Module.Free R' ((moduleSpecΓFunctor (R := .of R')).obj M_cot)
    rw [hE]
    exact FiniteLocallyFreeSheaf.free_moduleSpecΓ E_fix.obj
  have hFin : Module.Finite R' M₀ := by
    change Module.Finite R' ((moduleSpecΓFunctor (R := .of R')).obj M_cot)
    rw [hE]
    exact (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E_fix.obj).1
  have hrank : Module.finrank R' M₀ = g := by
    have hr : Module.finrank R' ((moduleSpecΓFunctor (R := .of R')).obj M_cot) =
        E_fix.obj.rank (IsLocalRing.closedPoint R') := by
      have hFree_E : Module.Free R' ((moduleSpecΓFunctor (R := .of R')).obj E_fix.obj.obj) :=
        FiniteLocallyFreeSheaf.free_moduleSpecΓ E_fix.obj
      rw [hE]
      exact FiniteLocallyFreeSheaf.finrank_moduleSpecΓ E_fix.obj (IsLocalRing.closedPoint R')
    exact hr.trans ((FiniteLocallyFreeSheaf.isConstantRank_iff E_fix.obj g).mp E_fix.property
      (IsLocalRing.closedPoint R'))
  let v₀ : ι → M₀ := fun j ↦ e_M (v j)
  have hv₀_span : Submodule.span R' (Set.range v₀) = ⊤ := by
    change Submodule.span R' (Set.range (e_M.toLinearMap ∘ v)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hv_span, Submodule.map_top,
      LinearMap.range_eq_top.mpr e_M.surjective]
  obtain ⟨S, _, hli₀, hspan₀⟩ :=
    exists_basis_subfamily_of_span_eq_top hrank v₀ hv₀_span
  have hli : LinearIndependent R' (v ∘ S) := by
    have hcomp : v ∘ S = e_M.symm.toLinearMap ∘ (v₀ ∘ S) := by
      funext k; simp [v₀]
    rw [hcomp]
    exact hli₀.map' e_M.symm.toLinearMap e_M.symm.ker
  have hspan : Submodule.span R' (Set.range (v ∘ S)) = ⊤ := by
    have hcomp : v ∘ S = e_M.symm.toLinearMap ∘ (v₀ ∘ S) := by
      funext k; simp [v₀]
    rw [hcomp, Set.range_comp, ← Submodule.map_span, hspan₀, Submodule.map_top,
      LinearMap.range_eq_top.mpr e_M.symm.surjective]
  have hnv_B := nonvanishingLocus_detPullbackIso_of_isBasis B g (v ∘ S) hli hspan
  let f : Fin g → Γ(A.toScheme, U.val) := fun k ↦ π_alg (MvPolynomial.X (S k))
  refine ⟨i₀, hU, f, hV, fun hV' ↦ ?_⟩
  let iso_mod : (Scheme.Modules.pullback φ).obj (hodgeLine R₀ A g).obj ≅
      (hodgeLine R' B g).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R₀ A g)).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso (hodgeLineMapIso g φ p_φ H hz)
  have hpb := pullback_chartHodgeSection_gen A g U.val f φ hV' B p_φ H hz
  rw [← Scheme.Modules.nonvanishingLocus_hom_app iso_mod]
  change ((hodgeLine R' B g).obj).nonvanishingLocus (Scheme.Modules.Hom.app iso_mod.hom ⊤ _) = ⊤
  rw [hpb]
  exact hnv_B

end LocalPointMinor

section RMStalkMinor

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

private theorem exists_rmHodge_minor_generates_at_stalk_aux
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    [Fintype (RMLevelIndex P e (r * r * n))]
    (g : ℕ) [SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom]
    {U_f : Scheme.{0}} (ι_f : U_f ⟶ X.U_ab.toScheme) (η : U_f) :
    ∃ (V : X.U_ab.toScheme.Opens) (hV : IsAffineOpen V)
      (W_V : (Spec (.of Γ(X.U_ab.toScheme, V))).Opens)
      (s_S : Γ((globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g).obj,
        hV.fromSpec ''ᵁ W_V))
      (s_V : Γ((@hodgeLine Γ(X.U_ab.toScheme, V) _
        ((rmAbelianScheme X).baseChange hV.fromSpec) g
        (smooth_baseChange (rmAbelianScheme X) g hV.fromSpec)).obj, W_V)),
      η ∈ ι_f ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V) ∧
      (∀ {R' : Type} [CommRing R'] (f : Spec (.of R') ⟶ X.U_ab.toScheme)
        (φ : Spec (.of R') ⟶ Spec (.of Γ(X.U_ab.toScheme, V)))
        (hφ : φ ≫ hV.fromSpec = f) (hW : New.LandsIn φ W_V),
        have := smooth_baseChange (rmAbelianScheme X) g hV.fromSpec
        have := smooth_baseChange (rmAbelianScheme X) g f
        (globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X) g R' f).hom.app ⊤
          (f.pullbackSectionsLE (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g).obj
            (hV.fromSpec ''ᵁ W_V) ⊤
            ((landsIn_iff_preimage_eq_top_gen f (hV.fromSpec ''ᵁ W_V)).mp (by
              rw [← hφ]; exact fun x _ ↦ ⟨φ x, hW (Set.mem_univ x), rfl⟩)).ge s_S) =
        (hodgeLinePullbackModIso (rmAbelianScheme X) g hV.fromSpec f φ hφ).hom.app ⊤
          (φ.pullbackSectionsLE (@hodgeLine Γ(X.U_ab.toScheme, V) _
            ((rmAbelianScheme X).baseChange hV.fromSpec) g
            (smooth_baseChange (rmAbelianScheme X) g hV.fromSpec)).obj W_V ⊤
            ((landsIn_iff_preimage_eq_top_gen φ W_V).mp hW).ge s_V)) ∧
      (∀ (W₀ : U_f.Opens), η ∈ W₀ → (hW₀ : W₀ ≤ ι_f ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V)) →
        η ∈ ((InvertibleSheaf.pullback ι_f).obj
            (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)).obj.nonvanishingLocus
          (ι_f.pullbackSectionsLE (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g).obj
            (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S)) ∧
      (∀ (W₀ : U_f.Opens), η ∈ W₀ → (hW₀ : W₀ ≤ ι_f ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V)) →
        ∀ (s_glob : Γ(((InvertibleSheaf.pullback ι_f).obj
            (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)).obj, ⊤)),
          ((InvertibleSheaf.pullback ι_f).obj
              (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)).obj.presheaf.map W₀.leTop.op
            s_glob = ι_f.pullbackSectionsLE
              (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g).obj
              (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S →
          η ∈ ((InvertibleSheaf.pullback ι_f).obj
            (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g)).obj.nonvanishingLocus s_glob) := by
  let L_gl := globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) g
  let R' := U_f.presheaf.stalk η
  let q : Spec (.of R') ⟶ U_f := U_f.fromSpecStalk η
  have hq_pt : q (IsLocalRing.closedPoint R') = η := Scheme.fromSpecStalk_closedPoint (x := η)
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, _⟩ := X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (ι_f η)) isOpen_univ
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have h_lands : New.LandsIn (q ≫ ι_f) V := landsIn_specLocalRing_of_closedPoint (q ≫ ι_f) (by
    change ι_f (q (IsLocalRing.closedPoint R')) ∈ V; rwa [hq_pt])
  obtain ⟨t', ht'⟩ := h_lands.exists_lift
  let φ : Spec (.of R') ⟶ Spec (.of Γ(X.U_ab.toScheme, V)) := t' ≫ hV.isoSpec.hom
  have hφ : φ ≫ hV.fromSpec = q ≫ ι_f := by
    dsimp only [φ]
    rw [Category.assoc, hV.isoSpec_hom_fromSpec]
    exact ht'
  let A_V : AbelianScheme (Spec (.of Γ(X.U_ab.toScheme, V))) :=
    (rmAbelianScheme X).baseChange hV.fromSpec
  have inst_AV : SmoothOfRelativeDimension g A_V.toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) g hV.fromSpec
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange hV.fromSpec).toOver.hom :=
    inst_AV
  let j_V : A_V.toScheme ⟶ (rmAbelianScheme X).toScheme :=
    Limits.pullback.fst (rmAbelianScheme X).toOver.hom hV.fromSpec
  let N_V := X.N_U.pull j_V
  have hEmb_V : N_V.IsProjEmbedding A_V.toOver.hom :=
    X.embeds.of_isPullback (IsPullback.of_hasPullback (rmAbelianScheme X).toOver.hom hV.fromSpec)
  let B := (rmAbelianScheme X).baseChange (q ≫ ι_f)
  have inst_B : SmoothOfRelativeDimension g B.toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) g (q ≫ ι_f)
  let p_φ := baseChangeLift (rmAbelianScheme X) hV.fromSpec (q ≫ ι_f) φ hφ
  have H := isPullback_baseChangeLift (rmAbelianScheme X) hV.fromSpec (q ≫ ι_f) φ hφ
  have hz := zeroSection_baseChangeLift (rmAbelianScheme X) hV.fromSpec (q ≫ ι_f) φ hφ
  obtain ⟨i₀, _, f, hV_chart, hnv_chart⟩ :=
    @exists_minor_generates_at_localPoint Γ(X.U_ab.toScheme, V) R' _ _ _ A_V g inst_AV _ _
      N_V hEmb_V φ B inst_B p_φ H hz
  let W_V := A_V.zeroSection ⁻¹ᵁ N_V.opens i₀
  let s_V := chartHodgeSection Γ(X.U_ab.toScheme, V) A_V g (N_V.opens i₀) f
  obtain ⟨s_S, hs_S⟩ := transport_open_hodge_section_gen (rmAbelianScheme X) g V hV W_V s_V
  have hloc_fn : ∀ (W₀ : U_f.Opens), η ∈ W₀ → (hW₀ : W₀ ≤ ι_f ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V)) →
      η ∈ ((InvertibleSheaf.pullback ι_f).obj L_gl).obj.nonvanishingLocus
        (ι_f.pullbackSectionsLE L_gl.obj (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S) := by
    intro W₀ hηW₀ hW₀
    have hV'_top : ⊤ ≤ (q ≫ ι_f) ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V) :=
      ((landsIn_iff_preimage_eq_top_gen (q ≫ ι_f) (hV.fromSpec ''ᵁ W_V)).mp (by
        rw [← hφ]; exact fun x _ ↦ ⟨φ x, hV_chart (Set.mem_univ x), rfl⟩)).ge
    have hW₀_q : ⊤ ≤ q ⁻¹ᵁ W₀ := ((landsIn_iff_preimage_eq_top_gen q W₀).mp
      (landsIn_specLocalRing_of_closedPoint q (by rwa [hq_pt]))).ge
    have h_qi_top : ((Scheme.Modules.pullback (q ≫ ι_f)).obj L_gl.obj).nonvanishingLocus
        ((q ≫ ι_f).pullbackSectionsLE L_gl.obj (hV.fromSpec ''ᵁ W_V) ⊤ hV'_top s_S) = ⊤ := by
      have h_tr := hs_S (q ≫ ι_f) φ hφ hV_chart
      let iso_V : (Scheme.Modules.pullback φ).obj
            (@hodgeLine Γ(X.U_ab.toScheme, V) _ A_V g inst_AV).obj ≅
          (hodgeLine R' B g).obj :=
        hodgeLinePullbackModIso (rmAbelianScheme X) g hV.fromSpec (q ≫ ι_f) φ hφ
      change _ = iso_V.hom.app ⊤ (φ.pullbackSectionsLE
          (@hodgeLine Γ(X.U_ab.toScheme, V) _ A_V g inst_AV).obj W_V ⊤
          ((landsIn_iff_preimage_eq_top_gen φ W_V).mp hV_chart).ge
          (chartHodgeSection Γ(X.U_ab.toScheme, V) A_V g (N_V.opens i₀) f)) at h_tr
      rw [← Scheme.Modules.nonvanishingLocus_hom_app
          (globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X) g R' (q ≫ ι_f)),
        h_tr, Scheme.Modules.nonvanishingLocus_hom_app iso_V]
      exact hnv_chart hV_chart
    have h_comp :
        ((Scheme.Modules.pullback q).obj
          ((InvertibleSheaf.pullback ι_f).obj L_gl).obj).nonvanishingLocus
          (q.pullbackSectionsLE ((InvertibleSheaf.pullback ι_f).obj L_gl).obj W₀ ⊤
            hW₀_q (ι_f.pullbackSectionsLE L_gl.obj (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S)) = ⊤ := by
      have h_pb := Scheme.Hom.pullbackSectionsLE_comp ι_f L_gl.obj
        (hV.fromSpec ''ᵁ W_V) q W₀ hW₀ hW₀_q s_S
      let comp_iso : (Scheme.Modules.pullback q).obj
            ((InvertibleSheaf.pullback ι_f).obj L_gl).obj ≅
          (Scheme.Modules.pullback (q ≫ ι_f)).obj L_gl.obj :=
        (Scheme.Modules.pullbackComp q ι_f).app L_gl.obj
      rw [← Scheme.Modules.nonvanishingLocus_hom_app comp_iso]
      have happ_eq : Scheme.Modules.Hom.app comp_iso.hom ⊤
            (q.pullbackSectionsLE ((InvertibleSheaf.pullback ι_f).obj L_gl).obj W₀ ⊤
              hW₀_q (ι_f.pullbackSectionsLE L_gl.obj (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S)) =
          (q ≫ ι_f).pullbackSectionsLE L_gl.obj (hV.fromSpec ''ᵁ W_V) ⊤ hV'_top s_S := by
        refine (congrArg (comp_iso.hom.app ⊤) h_pb.symm).trans ?_
        change (comp_iso.hom.app ⊤) ((comp_iso.inv.app ⊤) _) = _
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, comp_iso.inv_hom_id,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      rw [happ_eq]
      exact h_qi_top
    have hq_pre : ⊤ ⊓ q ⁻¹ᵁ (((InvertibleSheaf.pullback ι_f).obj L_gl).obj.nonvanishingLocus
        (ι_f.pullbackSectionsLE L_gl.obj (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S)) = ⊤ :=
      (q.nonvanishingLocus_pullbackSectionsLE hW₀_q _).symm.trans h_comp
    have hq_mem : (IsLocalRing.closedPoint R' : Spec (.of R')) ∈ ⊤ ⊓
        q ⁻¹ᵁ (((InvertibleSheaf.pullback ι_f).obj L_gl).obj.nonvanishingLocus
          (ι_f.pullbackSectionsLE L_gl.obj (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S)) := by
      rw [hq_pre]; trivial
    rw [← hq_pt]
    exact hq_mem.2
  refine ⟨V, hV, W_V, s_S, s_V, ?_, hs_S, hloc_fn, ?_⟩
  · have hφ_pt : φ (IsLocalRing.closedPoint R') ∈ W_V := hV_chart (Set.mem_univ _)
    have hpt : hV.fromSpec (φ (IsLocalRing.closedPoint R')) = ι_f η := by
      change (φ ≫ hV.fromSpec) (IsLocalRing.closedPoint R') = ι_f η
      rw [hφ]; change ι_f (q (IsLocalRing.closedPoint R')) = _; rw [hq_pt]
    change ι_f η ∈ hV.fromSpec ''ᵁ W_V
    rw [← hpt]
    exact ⟨φ (IsLocalRing.closedPoint R'), hφ_pt, rfl⟩
  · intro W₀ hηW₀ hW₀ s_glob hres
    have hloc := hloc_fn W₀ hηW₀ hW₀
    rw [← hres, Scheme.Modules.nonvanishingLocus_map] at hloc
    exact hloc.2

/-- **P4 (Hodge chart minor generation at a stalk of `U_f`).**
For any morphism `ι_f : U_f ⟶ X.U_ab.toScheme` and any point `η : U_f`, there exist an affine open
`V ⊆ X.U_ab`, a chart open `W_V ⊆ Spec (.of Γ(X.U_ab, V))`, an open neighborhood `V' = hV.fromSpec ''ᵁ W_V`,
and a local section `s_S : Γ((rmHodgeLine X).obj, V')` such that:
1. `s_S` pulls back to `chartHodgeSection` on `A_V` along every morphism factoring through `hV.fromSpec`;
2. `η ∈ ι_f ⁻¹ᵁ V'`, and `s_S` pulled back to `U_f` generates `(ι_f^* rmHodgeLine X)` at `η`;
3. ANY global section `s_glob : Γ((ι_f^* rmHodgeLine X).obj, ⊤)` agreeing with `ι_f^* s_S` on some
   open neighborhood `W₀ ≤ ι_f ⁻¹ᵁ V'` of `η` satisfies `η ∈ (ι_f^* rmHodgeLine X).obj.nonvanishingLocus s_glob`. -/
theorem exists_rmHodge_minor_generates_at_stalk (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    [Fintype (RMLevelIndex P e (r * r * n))]
    {U_f : Scheme.{0}} (ι_f : U_f ⟶ X.U_ab.toScheme) (η : U_f) :
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
      X.relDim
    ∃ (V : X.U_ab.toScheme.Opens) (hV : IsAffineOpen V)
      (W_V : (Spec (.of Γ(X.U_ab.toScheme, V))).Opens)
      (s_S : Γ((rmHodgeLine X).obj, hV.fromSpec ''ᵁ W_V))
      (s_V : Γ((@hodgeLine Γ(X.U_ab.toScheme, V) _
        ((rmAbelianScheme X).baseChange hV.fromSpec) (Module.finrank ℚ F)
        (smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) hV.fromSpec)).obj, W_V)),
      η ∈ ι_f ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V) ∧
      (∀ {R' : Type} [CommRing R'] (f : Spec (.of R') ⟶ X.U_ab.toScheme)
        (φ : Spec (.of R') ⟶ Spec (.of Γ(X.U_ab.toScheme, V)))
        (hφ : φ ≫ hV.fromSpec = f) (hW : New.LandsIn φ W_V),
        haveI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) hV.fromSpec
        haveI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) f
        (globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
          (Module.finrank ℚ F) R' f).hom.app ⊤
          (f.pullbackSectionsLE (rmHodgeLine X).obj (hV.fromSpec ''ᵁ W_V) ⊤
            ((landsIn_iff_preimage_eq_top_gen f (hV.fromSpec ''ᵁ W_V)).mp (by
              rw [← hφ]; exact fun x _ ↦ ⟨φ x, hW (Set.mem_univ x), rfl⟩)).ge s_S) =
        (hodgeLinePullbackModIso (rmAbelianScheme X) (Module.finrank ℚ F) hV.fromSpec f φ hφ).hom.app ⊤
          (φ.pullbackSectionsLE (@hodgeLine Γ(X.U_ab.toScheme, V) _
            ((rmAbelianScheme X).baseChange hV.fromSpec) (Module.finrank ℚ F)
            (smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) hV.fromSpec)).obj W_V ⊤
            ((landsIn_iff_preimage_eq_top_gen φ W_V).mp hW).ge s_V)) ∧
      (∀ (W₀ : U_f.Opens), η ∈ W₀ → (hW₀ : W₀ ≤ ι_f ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V)) →
        η ∈ ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus
          (ι_f.pullbackSectionsLE (rmHodgeLine X).obj (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S)) ∧
      (∀ (W₀ : U_f.Opens), η ∈ W₀ → (hW₀ : W₀ ≤ ι_f ⁻¹ᵁ (hV.fromSpec ''ᵁ W_V)) →
        ∀ (s_glob : Γ(((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj, ⊤)),
          ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.presheaf.map W₀.leTop.op
            s_glob = ι_f.pullbackSectionsLE (rmHodgeLine X).obj (hV.fromSpec ''ᵁ W_V) W₀ hW₀ s_S →
          η ∈ ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus s_glob) := by
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  exact exists_rmHodge_minor_generates_at_stalk_aux X (Module.finrank ℚ F) ι_f η

end RMStalkMinor

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
