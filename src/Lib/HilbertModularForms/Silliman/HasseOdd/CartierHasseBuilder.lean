module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSpecCoherence
public import Lib.HilbertModularForms.Geometry.Engine.RMHasseGlobalInstance
public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import Lib.HilbertModularForms.Silliman.HasseOdd.HasseSpecialFiber
import Mathlib.Tactic.HaveI

/-!
# Universal RM Hodge Bundle on `U_unr` and Special-Fiber Pullback

Constructs:
1. Universal RM abelian scheme `rmAbelianSchemeUnr pkg` and Hodge determinant bundle
   `rmHodgeBundleUnr pkg := globalHodgeLine pkg.U_unr.toScheme (rmAbelianSchemeUnr pkg) g` on
   `pkg.U_unr.toScheme`, plus special-fiber pullbacks `rmAbelianSchemeSfU_k pkg` and
   `rmHodgeBundleSfU_k pkg`, and `(p : Γ((sfU_k pkg).toScheme, ⊤)) = 0` (`sfU_k_natCast_eq_zero`).
2. `rmHodgeBundleSfU_k_pullback_hodgeLine` on every affine open
   `Spec (.of R) ⟶ (sfU_k pkg).toScheme` via `globalHodgeLine_pullback_spec` and `hodgeLineMapIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  Limits MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.DeRham
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.HasseOdd

section ConcreteRMHodge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  {M_T m_cyc p : ℕ} [NeZero M_T] [NeZero m_cyc] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M_T m_cyc}
  {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)]
  {S : LocalCompletionSetup (M_T * m_cyc)
    (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc) p hpD}

/-- Canonical morphism `pkg.U_unr.toScheme ⟶ G.X.U_ab.toScheme` induced by `pkg.q_ab`. -/
def q_ab_unr (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    pkg.U_unr.toScheme ⟶ G.X.U_ab.toScheme :=
  pkg.q_ab ≫ Limits.pullback.fst (G.X.U_ab.ι ≫ G.C.scheme.hom) (Spec.map (CommRingCat.ofHom S.toUnr))

/-- Concrete universal RM abelian scheme on `pkg.U_unr.toScheme`. -/
def rmAbelianSchemeUnr (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    AbelianScheme pkg.U_unr.toScheme :=
  (rmAbelianScheme G.X).baseChange (q_ab_unr pkg)

instance instSmooth_rmAbelianSchemeUnr (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeUnr pkg).toOver.hom :=
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme G.X).toOver.hom :=
    G.X.relDim
  inferInstanceAs (SmoothOfRelativeDimension (Module.finrank ℚ F)
    (pullback.snd (rmAbelianScheme G.X).toOver.hom (q_ab_unr pkg)))

/-- Concrete Hodge determinant invertible sheaf `ω_U` on `pkg.U_unr.toScheme`. -/
def rmHodgeBundleUnr (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    InvertibleSheaf pkg.U_unr.toScheme :=
  globalHodgeLine pkg.U_unr.toScheme (rmAbelianSchemeUnr pkg) (Module.finrank ℚ F)

/-- Concrete special-fiber RM abelian scheme `A_k` on `(sfU_k pkg).toScheme`. -/
def rmAbelianSchemeSfU_k (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    AbelianScheme (sfU_k pkg).toScheme :=
  (rmAbelianSchemeUnr pkg).baseChange (sfU_k_hom pkg)

instance instSmooth_rmAbelianSchemeSfU_k (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeSfU_k pkg).toOver.hom :=
  inferInstanceAs (SmoothOfRelativeDimension (Module.finrank ℚ F)
    (pullback.snd (rmAbelianSchemeUnr pkg).toOver.hom (sfU_k_hom pkg)))

/-- Concrete special-fiber Hodge bundle `ω_Uk := (sfU_k_hom pkg)^* ω_U`. -/
def rmHodgeBundleSfU_k (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    InvertibleSheaf (sfU_k pkg).toScheme :=
  (InvertibleSheaf.pullback (sfU_k_hom pkg)).obj (rmHodgeBundleUnr pkg)

/-- `(p : Γ((sfU_k pkg).toScheme, ⊤)) = 0` unconditionally when `(p : S.OUnr) ∈ maximalIdeal`. -/
theorem sfU_k_natCast_eq_zero (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hp_mem : (p : S.OUnr) ∈ maximalIdeal S.OUnr) :
    (p : Γ((sfU_k pkg).toScheme, ⊤)) = 0 :=
  specialFiberOpen_natCast_eq_zero p hp_mem
    ((sfU_k pkg).ι ≫ (specialFiber S.OUnr pkg.toBase_unr).hom)

private theorem hodgeLine_baseChange_comp
    {S₀ S₁ : Scheme.{0}} (A₀ : AbelianScheme S₀) (g : ℕ)
    [SmoothOfRelativeDimension g A₀.toOver.hom] (q : S₁ ⟶ S₀)
    {R : Type} [CommRing R] (f : Spec (.of R) ⟶ S₁) :
    haveI : SmoothOfRelativeDimension g (A₀.baseChange q).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A₀.toOver.hom q))
    haveI : SmoothOfRelativeDimension g ((A₀.baseChange q).baseChange f).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g
        (pullback.snd (A₀.baseChange q).toOver.hom f))
    haveI : SmoothOfRelativeDimension g (A₀.baseChange (f ≫ q)).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A₀.toOver.hom (f ≫ q)))
    Nonempty ((hodgeLine R (A₀.baseChange (f ≫ q)) g).obj ≅
      (hodgeLine R ((A₀.baseChange q).baseChange f) g).obj) := by
  let A_q := A₀.baseChange q
  let A₁ := A₀.baseChange (f ≫ q)
  let A₂ := A_q.baseChange f
  have : SmoothOfRelativeDimension g A_q.toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A₀.toOver.hom q))
  have : SmoothOfRelativeDimension g A₁.toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A₀.toOver.hom (f ≫ q)))
  have : SmoothOfRelativeDimension g A₂.toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A_q.toOver.hom f))
  let P₁ := Limits.pullback A₀.toOver.hom (f ≫ q)
  let P₂ := Limits.pullback (Limits.pullback.snd A₀.toOver.hom q) f
  let p_A' : P₂ ⟶ P₁ :=
    pullback.lift
      (pullback.fst (pullback.snd A₀.toOver.hom q) f ≫ pullback.fst A₀.toOver.hom q)
      (pullback.snd (pullback.snd A₀.toOver.hom q) f)
      (by rw [Category.assoc, pullback.condition, pullback.condition_assoc])
  let p_inv' : P₁ ⟶ P₂ :=
    pullback.lift
      (pullback.lift (pullback.fst A₀.toOver.hom (f ≫ q))
        (pullback.snd A₀.toOver.hom (f ≫ q) ≫ f)
        (by rw [pullback.condition, Category.assoc]))
      (pullback.snd A₀.toOver.hom (f ≫ q))
      (by simp)
  have hp_inv' : p_A' ≫ p_inv' = 𝟙 P₂ := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [p_A', p_inv', Category.assoc]
      · simp [p_A', p_inv', Category.assoc, ← pullback.condition]
    · simp [p_A', p_inv']
  have hinv_p' : p_inv' ≫ p_A' = 𝟙 P₁ := by
    apply pullback.hom_ext
    · simp [p_A', p_inv', Category.assoc]
    · simp [p_A', p_inv']
  let p_A : A₂.toScheme ⟶ A₁.toScheme := p_A'
  let p_inv : A₁.toScheme ⟶ A₂.toScheme := p_inv'
  have hp_inv : p_A ≫ p_inv = 𝟙 A₂.toScheme := hp_inv'
  have hinv_p : p_inv ≫ p_A = 𝟙 A₁.toScheme := hinv_p'
  have hp_pb : IsPullback p_A A₂.toOver.hom A₁.toOver.hom (𝟙 (Spec (.of R))) :=
    ⟨⟨by erw [pullback.lift_snd]; rfl⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ p_inv)
        (fun s ↦ by rw [Category.assoc, hinv_p, Category.comp_id])
        (fun s ↦ by
          have hsnd : p_inv ≫ A₂.toOver.hom = A₁.toOver.hom := pullback.lift_snd _ _ _
          rw [Category.assoc, hsnd, s.condition, Category.comp_id])
        (fun s m hm1 _ ↦ by rw [← hm1, Category.assoc, hp_inv, Category.comp_id])⟩⟩
  have hz : A₂.zeroSection ≫ p_A = 𝟙 (Spec (.of R)) ≫ A₁.zeroSection := by
    rw [Category.id_comp]
    have hA₂ : A₂.zeroSection = pullback.lift (f ≫ A_q.zeroSection) (𝟙 (Spec (.of R)))
        (by rw [Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom,
          Category.comp_id, Category.id_comp]) :=
      AbelianScheme.zeroSection_baseChange A_q f
    have hAq : A_q.zeroSection = pullback.lift (q ≫ A₀.zeroSection) (𝟙 S₁)
        (by rw [Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom,
          Category.comp_id, Category.id_comp]) :=
      AbelianScheme.zeroSection_baseChange A₀ q
    have hA₁ : A₁.zeroSection = pullback.lift ((f ≫ q) ≫ A₀.zeroSection) (𝟙 (Spec (.of R)))
        (by rw [Category.assoc, AbelianScheme.zeroSection_comp_toOver_hom,
          Category.comp_id, Category.id_comp]) :=
      AbelianScheme.zeroSection_baseChange A₀ (f ≫ q)
    rw [hA₂, hA₁]
    dsimp only [p_A, p_A']
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, hAq, pullback.lift_fst, pullback.lift_fst, Category.assoc]
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  exact ⟨((Scheme.Modules.pullbackId (Spec (.of R))).app (hodgeLine R A₁ g).obj).symm ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj (𝟙 _) (hodgeLine R A₁ g)).symm ≪≫
    (SheafOfModules.isInvertible _).ι.mapIso
      (hodgeLineMapIso g (𝟙 (Spec (.of R))) p_A hp_pb hz)⟩

/-- Unconditional affine pullback isomorphism
`((InvertibleSheaf.pullback f).obj (rmHodgeBundleSfU_k pkg)).obj ≅ hodgeLine R ((rmAbelianSchemeSfU_k pkg).baseChange f) g`. -/
theorem rmHodgeBundleSfU_k_pullback_hodgeLine
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    {R : Type} [CommRing R] (f : Spec (.of R) ⟶ (sfU_k pkg).toScheme) :
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((rmAbelianSchemeSfU_k pkg).baseChange f).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (Module.finrank ℚ F)
        (pullback.snd (rmAbelianSchemeSfU_k pkg).toOver.hom f))
    Nonempty (((InvertibleSheaf.pullback f).obj (rmHodgeBundleSfU_k pkg)).obj ≅
      (hodgeLine R ((rmAbelianSchemeSfU_k pkg).baseChange f) (Module.finrank ℚ F)).obj) := by
  let A_U := rmAbelianSchemeUnr pkg
  let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (A_U.baseChange (f ≫ sfU_k_hom pkg)).toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g
      (pullback.snd A_U.toOver.hom (f ≫ sfU_k_hom pkg)))
  obtain ⟨e_glob⟩ := globalHodgeLine_pullback_spec pkg.U_unr.toScheme A_U g R (f ≫ sfU_k_hom pkg)
  obtain ⟨e_hl⟩ := hodgeLine_baseChange_comp A_U g (sfU_k_hom pkg) f
  let e_comp : ((InvertibleSheaf.pullback f).obj (rmHodgeBundleSfU_k pkg)).obj ≅
      ((InvertibleSheaf.pullback (f ≫ sfU_k_hom pkg)).obj (rmHodgeBundleUnr pkg)).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj f (rmHodgeBundleSfU_k pkg)) ≪≫
      (Scheme.Modules.pullback f).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj (sfU_k_hom pkg) (rmHodgeBundleUnr pkg))) ≪≫
      (Scheme.Modules.pullbackComp f (sfU_k_hom pkg)).app (rmHodgeBundleUnr pkg).obj ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj (f ≫ sfU_k_hom pkg) (rmHodgeBundleUnr pkg)).symm
  exact ⟨e_comp ≪≫ e_glob ≪≫ e_hl⟩

end ConcreteRMHodge

end Lib.HilbertModularForms.Silliman.HasseOdd
