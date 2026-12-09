module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorFamily
public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentMinor
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.MinorGenerates
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Stalk Generation and Coordinate Sign (`MinorEval`)

1. `exists_globalMinor_nonvanishing_at_point`: proves `η ∈ nonvanishingLocus (globalMinor i₂)` for
   `ctx : RMChartMinorCtx X ι_f`.
2. `rmCoordSign`, `rmCoordSign_sq`: permutation sign relating `Fintype.equivFinOfCardEq` and
   `rmPlaceEquiv F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section AbstractChartMinor

private lemma exists_chart_minor_nonvanishing_at_localPoint
    {R₀ R' : Type} [CommRing R₀] [CommRing R'] [IsLocalRing R']
    (A : AbelianScheme (Spec (.of R₀))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    {ι : Type} [Fintype ι] (U : A.toScheme.affineOpens)
    (π_alg : MvPolynomial ι R₀ →+* Γ(A.toScheme, U.val))
    (hπ_surj : Function.Surjective π_alg)
    (hπ_base : Spec.map (CommRingCat.ofHom (π_alg.comp MvPolynomial.C)) = U.2.fromSpec ≫ A.toOver.hom)
    (φ : Spec (.of R') ⟶ Spec (.of R₀)) (hV : New.LandsIn φ (A.zeroSection ⁻¹ᵁ U.val))
    (B : AbelianScheme (Spec (.of R'))) [SmoothOfRelativeDimension g B.toOver.hom]
    (p_φ : B.toScheme ⟶ A.toScheme) (H : IsPullback p_φ B.toOver.hom A.toOver.hom φ)
    (hz : B.zeroSection ≫ p_φ = φ ≫ A.zeroSection) :
    ∃ S : Fin g → ι,
      ((Scheme.Modules.pullback φ).obj (hodgeLine R₀ A g).obj).nonvanishingLocus
        (φ.pullbackSectionsLE (hodgeLine R₀ A g).obj (A.zeroSection ⁻¹ᵁ U.val) ⊤
          ((landsIn_iff_preimage_eq_top_gen φ (A.zeroSection ⁻¹ᵁ U.val)).mp hV).ge
          (chartHodgeSection R₀ A g U.val (fun k ↦ π_alg (MvPolynomial.X (S k))))) = ⊤ := by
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
    rw [hE]; exact FiniteLocallyFreeSheaf.free_moduleSpecΓ E_fix.obj
  have hFin : Module.Finite R' M₀ := by
    change Module.Finite R' ((moduleSpecΓFunctor (R := .of R')).obj M_cot)
    rw [hE]; exact (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E_fix.obj).1
  have hrank : Module.finrank R' M₀ = g := by
    have hr : Module.finrank R' ((moduleSpecΓFunctor (R := .of R')).obj M_cot) =
        E_fix.obj.rank (IsLocalRing.closedPoint R') := by
      have _ := FiniteLocallyFreeSheaf.free_moduleSpecΓ E_fix.obj
      rw [hE]; exact FiniteLocallyFreeSheaf.finrank_moduleSpecΓ E_fix.obj (IsLocalRing.closedPoint R')
    exact hr.trans ((FiniteLocallyFreeSheaf.isConstantRank_iff E_fix.obj g).mp E_fix.property
      (IsLocalRing.closedPoint R'))
  let v₀ : ι → M₀ := fun j ↦ e_M (v j)
  have hv₀_span : Submodule.span R' (Set.range v₀) = ⊤ := by
    change Submodule.span R' (Set.range (e_M.toLinearMap ∘ v)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hv_span, Submodule.map_top,
      LinearMap.range_eq_top.mpr e_M.surjective]
  obtain ⟨S, _, hli₀, hspan₀⟩ := exists_basis_subfamily_of_span_eq_top hrank v₀ hv₀_span
  have hli : LinearIndependent R' (v ∘ S) := by
    have hcomp : v ∘ S = e_M.symm.toLinearMap ∘ (v₀ ∘ S) := by funext k; simp [v₀]
    rw [hcomp]; exact hli₀.map' e_M.symm.toLinearMap e_M.symm.ker
  have hspan : Submodule.span R' (Set.range (v ∘ S)) = ⊤ := by
    have hcomp : v ∘ S = e_M.symm.toLinearMap ∘ (v₀ ∘ S) := by funext k; simp [v₀]
    rw [hcomp, Set.range_comp, ← Submodule.map_span, hspan₀, Submodule.map_top,
      LinearMap.range_eq_top.mpr e_M.symm.surjective]
  have hnv_B := nonvanishingLocus_detPullbackIso_of_isBasis B g (v ∘ S) hli hspan
  let f : Fin g → Γ(A.toScheme, U.val) := fun k ↦ π_alg (MvPolynomial.X (S k))
  refine ⟨S, ?_⟩
  let iso_mod : (Scheme.Modules.pullback φ).obj (hodgeLine R₀ A g).obj ≅ (hodgeLine R' B g).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj φ (hodgeLine R₀ A g)).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso (hodgeLineMapIso g φ p_φ H hz)
  have hpb := pullback_chartHodgeSection_gen A g U.val f φ hV B p_φ H hz
  rw [← Scheme.Modules.nonvanishingLocus_hom_app iso_mod]
  change ((hodgeLine R' B g).obj).nonvanishingLocus (Scheme.Modules.Hom.app iso_mod.hom ⊤ _) = ⊤
  rw [hpb]
  exact hnv_B

private lemma nonvanishing_of_iso_eq {Y : Scheme.{0}} {M₁ M₂ N : Y.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M₁]
    [hN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N]
    {e₁ : M₁ ≅ N} {e₂ : M₂ ≅ N} {x₁ : Γ(M₁, ⊤)} {x₂ : Γ(M₂, ⊤)}
    (h : e₁.hom.app ⊤ x₁ = e₂.hom.app ⊤ x₂)
    (hx₂ : have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M₂ :=
        CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso e₂.symm hN
      M₂.nonvanishingLocus x₂ = ⊤) :
    M₁.nonvanishingLocus x₁ = ⊤ := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M₂ :=
    CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso e₂.symm hN
  rw [← Scheme.Modules.nonvanishingLocus_hom_app e₁, h,
    Scheme.Modules.nonvanishingLocus_hom_app e₂]
  exact hx₂

end AbstractChartMinor

namespace RMChartMinorCtx

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
  {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
  {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)

/-- **P4 for `globalMinor`:** at any local point `η : U_f` (e.g. `η_{(ϖ)}`), there exists a
`g`-tuple `i₂` whose `globalMinor i₂` generates `ι_f^* (rmHodgeLine X)` at `η`. -/
theorem exists_globalMinor_nonvanishing_at_point [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (η : U_f) :
    ∃ i₂ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n),
      η ∈ ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus
        (ctx.globalMinor i₂) := by
  classical
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := ctx.instSmooth_A_V
  let : Fintype (RMLevelIndex (P.t cl) e_pol (r * r * n)) := Fintype.ofFinite _
  let R' := U_f.presheaf.stalk η
  let q : Spec (.of R') ⟶ U_f := U_f.fromSpecStalk η
  have hq_pt : q (IsLocalRing.closedPoint R') = η := Scheme.fromSpecStalk_closedPoint (x := η)
  obtain ⟨t', ht'⟩ := (landsIn_specLocalRing_of_closedPoint (q ≫ ι_f) (by
    change ι_f (q (IsLocalRing.closedPoint R')) ∈ ctx.V; rw [hq_pt]
    exact ctx.hι_V (Set.mem_univ η))).exists_lift
  let φ : Spec (.of R') ⟶ Spec (.of Γ(X.U_ab.toScheme, ctx.V)) := t' ≫ ctx.hV.isoSpec.hom
  have hφ : φ ≫ ctx.hV.fromSpec = q ≫ ι_f := by
    dsimp only [φ]; rw [Category.assoc, ctx.hV.isoSpec_hom_fromSpec]; exact ht'
  let B := (rmAbelianScheme X).baseChange (q ≫ ι_f)
  have inst_B : SmoothOfRelativeDimension (Module.finrank ℚ F) B.toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (q ≫ ι_f)
  let p_φ := baseChangeLift (rmAbelianScheme X) ctx.hV.fromSpec (q ≫ ι_f) φ hφ
  have H := isPullback_baseChangeLift (rmAbelianScheme X) ctx.hV.fromSpec (q ≫ ι_f) φ hφ
  have hz := zeroSection_baseChangeLift (rmAbelianScheme X) ctx.hV.fromSpec (q ≫ ι_f) φ hφ
  have hW_V : New.LandsIn φ ctx.W_V := by
    intro p _
    have hw : ctx.A_V.zeroSection ≫ ctx.j_V = ctx.hV.fromSpec ≫ (rmAbelianScheme X).zeroSection := by
      dsimp only [RMChartMinorCtx.A_V, RMChartMinorCtx.j_V]
      erw [AbelianScheme.zeroSection_baseChange (rmAbelianScheme X) ctx.hV.fromSpec]
      exact Limits.pullback.lift_fst _ _ _
    change ctx.j_V (ctx.A_V.zeroSection (φ p)) ∈ X.N_U.opens ctx.m₀
    have hpt := congrArg (fun f : Spec (.of R') ⟶ (rmAbelianScheme X).toScheme ↦ f p)
      (show φ ≫ ctx.A_V.zeroSection ≫ ctx.j_V = (q ≫ ι_f) ≫ (rmAbelianScheme X).zeroSection by
        rw [hw, ← Category.assoc, hφ])
    change ctx.j_V (ctx.A_V.zeroSection (φ p)) = (rmAbelianScheme X).zeroSection (ι_f (q p)) at hpt
    rw [hpt]
    change ι_f (q p) ∈ (rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens ctx.m₀
    rw [rmZeroSection_preimage_opens_eq X ctx.m₀]
    exact ctx.hι_m₀ (Set.mem_univ (q p))
  obtain ⟨S, hnv_chart⟩ := exists_chart_minor_nonvanishing_at_localPoint ctx.A_V (Module.finrank ℚ F)
    ⟨ctx.N_V.opens ctx.m₀, ctx.hU_aff⟩ ctx.π_V ctx.hπ_surj ctx.hπ_base φ hW_V B p_φ H hz
  have hV'_top : ⊤ ≤ (q ≫ ι_f) ⁻¹ᵁ ctx.V' :=
    ((landsIn_iff_preimage_eq_top_gen (q ≫ ι_f) ctx.V').mp (by
      rw [← hφ]; exact fun x _ ↦ ⟨φ x, hW_V (Set.mem_univ x), rfl⟩)).ge
  have h_qi_top : ((Scheme.Modules.pullback (q ≫ ι_f)).obj (rmHodgeLine X).obj).nonvanishingLocus
      ((q ≫ ι_f).pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤ hV'_top (ctx.localMinor S)) = ⊤ := by
    refine nonvanishing_of_iso_eq (ctx.localMinor_spec S (q ≫ ι_f) φ hφ hW_V) ?_
    dsimp only [RMChartMinorCtx.W_V, RMChartMinorCtx.chartMinorV]
    exact hnv_chart
  let eq_i : ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj ≅
      (Scheme.Modules.pullback ι_f).obj (rmHodgeLine X).obj :=
    eqToIso (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj ι_f (rmHodgeLine X))
  let comp_iso := (Scheme.Modules.pullback q).mapIso eq_i ≪≫
    (Scheme.Modules.pullbackComp q ι_f).app (rmHodgeLine X).obj
  have hq_top : (⊤ : (Spec (.of R')).Opens) ≤ q ⁻¹ᵁ ⊤ := le_top
  have h_pb := Scheme.Hom.pullbackSectionsLE_comp ι_f (rmHodgeLine X).obj ctx.V' q ⊤
    ctx.htop_V' hq_top (ctx.localMinor S)
  have h_comp : ((Scheme.Modules.pullback q).obj
      ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj).nonvanishingLocus
      (q.pullbackSectionsLE _ ⊤ ⊤ hq_top (ctx.globalMinor S)) = ⊤ := by
    rw [← Scheme.Modules.nonvanishingLocus_hom_app comp_iso]
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality q _ ⊤ ⊤ hq_top eq_i.inv
      (ι_f.pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤ ctx.htop_V' (ctx.localMinor S))
    have h_eq1 : ((Scheme.Modules.pullback q).map eq_i.hom).app ⊤
          (q.pullbackSectionsLE _ ⊤ ⊤ hq_top (ctx.globalMinor S)) =
        q.pullbackSectionsLE _ ⊤ ⊤ hq_top
          (ι_f.pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤ ctx.htop_V' (ctx.localMinor S)) := by
      change ((Scheme.Modules.pullback q).map eq_i.hom).app ⊤
          (q.pullbackSectionsLE _ ⊤ ⊤ hq_top (eq_i.inv.app ⊤ _)) = _
      rw [← hnat, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← Functor.map_comp, eq_i.inv_hom_id, CategoryTheory.Functor.map_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have happ_eq : Scheme.Modules.Hom.app comp_iso.hom ⊤
          (q.pullbackSectionsLE _ ⊤ ⊤ hq_top (ctx.globalMinor S)) =
        (q ≫ ι_f).pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤ hV'_top (ctx.localMinor S) := by
      change (((Scheme.Modules.pullbackComp q ι_f).app (rmHodgeLine X).obj).hom.app ⊤)
          (((Scheme.Modules.pullback q).map eq_i.hom).app ⊤ _) = _
      rw [h_eq1]
      refine (congrArg (((Scheme.Modules.pullbackComp q ι_f).app (rmHodgeLine X).obj).hom.app ⊤)
        h_pb.symm).trans ?_
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← CategoryTheory.Iso.app_inv, Iso.inv_hom_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    rw [happ_eq]; exact h_qi_top
  have hq_pre : ⊤ ⊓ q ⁻¹ᵁ (((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus
      (ctx.globalMinor S)) = ⊤ :=
    (q.nonvanishingLocus_pullbackSectionsLE le_top (ctx.globalMinor S)).symm.trans h_comp
  refine ⟨S, ?_⟩
  have hq_mem : IsLocalRing.closedPoint R' ∈ ⊤ ⊓ q ⁻¹ᵁ
      (((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine X)).obj.nonvanishingLocus
        (ctx.globalMinor S)) := by rw [hq_pre]; trivial
  rw [← hq_pt]; exact hq_mem.2

/-- Sign permutation relating `(Fintype.equivFinOfCardEq (rmCardInfinitePlace F)).symm`
and `rmPlaceEquiv F`. -/
def rmCoordSign (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] : ℤ :=
  Equiv.Perm.sign
    (((Fintype.equivFinOfCardEq (rmCardInfinitePlace F)).symm).symm.trans (rmPlaceEquiv F))

lemma rmCoordSign_sq (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    (rmCoordSign F : ℂ) ^ 2 = 1 := by
  dsimp only [rmCoordSign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign
    (((Fintype.equivFinOfCardEq (rmCardInfinitePlace F)).symm).symm.trans (rmPlaceEquiv F))) with
    h | h <;> rw [h] <;> norm_num

end RMChartMinorCtx

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
