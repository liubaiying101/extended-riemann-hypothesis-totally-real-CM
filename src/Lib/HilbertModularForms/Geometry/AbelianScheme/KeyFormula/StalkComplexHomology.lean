module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrComplexDetStep
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.StalkGeneric
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExactAux
import Mathlib.Tactic.Lemma

/-!
# Stalk Complex and Exactness of Stalks on Cochain Complexes (Link 6)

1. `stalkComplex`: turns a bounded `CochainComplex S.Modules ℕ` into `BoundedComplex (𝒪_{S,x}) N`
   at any `x : S`.
2. `baseChangeStalkComplexEquiv`: for quasicoherent terms on an integral scheme `S`, identifies
   `(stalkComplex C y).baseChange S.functionField ≃ stalkComplex C (genericPoint S)`.
3. `stalkComplexHomologyEquiv`: canonical `𝒪_{S,x}`-linear equivalence
   `(stalkComplex C x).H k ≃ₗ[𝒪_{S,x}] (H^k C)_x`, compatible with `stalkToGeneric`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Stalk Complex & Base Change to the Generic Point -/

/-- Stalk complex of a bounded cochain complex `C : CochainComplex S.Modules ℕ` at `x : S`. -/
def stalkComplex {S : Scheme.{0}} (C : CochainComplex S.Modules ℕ) (N : ℕ)
    (h0 : ∀ k, N ≤ k → IsZero (C.X k)) (x : S) :
    BoundedComplex (S.presheaf.stalk x) N where
  obj k := (C.X k).presheaf.stalk x
  d k := (C.d k (k + 1)).stalkₗ x
  d_comp_d k := by
    ext m
    change ((C.d (k + 1) (k + 2)).stalkₗ x) (((C.d k (k + 1)).stalkₗ x) m) = 0
    obtain ⟨U, hxU, s, rfl⟩ := (C.X k).presheaf.exists_germ_eq m
    rw [Hom.stalkₗ_germ, Hom.stalkₗ_germ]
    have hcomp : ((C.d k (k + 1) ≫ C.d (k + 1) (k + 2)).app U) s = 0 := by
      rw [C.d_comp_d k (k + 1) (k + 2)]; simp
    exact hcomp ▸ (map_zero ((C.X (k + 2)).presheaf.germ U x hxU).hom)
  subsingleton_ge k hk := by
    have hz : (𝟙 (C.X k) : C.X k ⟶ C.X k) = 0 := (h0 k hk).eq_of_src _ _
    refine subsingleton_of_forall_eq 0 fun m ↦ ?_
    obtain ⟨U, hxU, s, rfl⟩ := (C.X k).presheaf.exists_germ_eq m
    have hs : s = 0 := by
      have := congrArg (fun φ : C.X k ⟶ C.X k ↦ φ.app U s) hz
      simpa using this
    rw [hs, map_zero]

/-- On an integral scheme `S`, base-changing `stalkComplex C y` to `S.functionField` yields
`stalkComplex C (genericPoint S)` when every term `C.X k` is quasicoherent. -/
def baseChangeStalkComplexEquiv {S : Scheme.{0}} [IsIntegral S]
    (C : CochainComplex S.Modules ℕ) (N : ℕ) (h0 : ∀ k, N ≤ k → IsZero (C.X k))
    [∀ k, (C.X k).IsQuasicoherent] (y : S) :
    BoundedComplexEquiv ((stalkComplex C N h0 y).baseChange S.functionField)
      (stalkComplex C N h0 (genericPoint S)) where
  objEquiv k := baseChangeStalkEquiv (C.X k) y
  comm_d k z := (baseChangeStalkEquiv_naturality (C.d k (k + 1)) y z).symm

/-! ### 2. Homology Commutes with Stalks -/

lemma stalkₗ_eq_stalkMapCommRing {S : Scheme.{0}} {M N : S.Modules} (φ : M ⟶ N) (x : S)
    (m : M.presheaf.stalk x) :
    φ.stalkₗ x m = PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x φ.val m := by
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact (Hom.stalkₗ_germ φ U x hxU s).trans
    (PresheafOfModules.stalkMapCommRing_germ (S := S.sheaf.obj) x φ.val U hxU s).symm

lemma exact_stalkₗ_iCycles_g {S : Scheme.{0}} (SC : ShortComplex S.Modules) (x : S) :
    Function.Exact (SC.iCycles.stalkₗ x) (SC.g.stalkₗ x) := by
  intro y
  constructor
  · intro hy
    obtain ⟨U, hxU, e, rfl⟩ := SC.X₂.presheaf.exists_germ_eq y
    have hy' : germ SC.X₃.presheaf U x hxU (SC.g.app U e) = germ SC.X₃.presheaf U x hxU 0 := by
      rw [← Hom.stalkₗ_germ, hy, map_zero]
    obtain ⟨V, hxV, iVU, iVU', hgV⟩ := TopCat.Presheaf.germ_eq SC.X₃.presheaf x hxU hxU _ 0 hy'
    let eV : SC.X₂.val.obj (op V) := SC.X₂.val.map iVU.op e
    have hgV' : SC.g.val.app (op V) eV = 0 := by
      have hnat := congrArg (fun k ↦ k e) (SC.g.val.naturality iVU.op)
      have h0 : SC.X₃.presheaf.map iVU'.op 0 = 0 := map_zero _
      exact hnat.trans (hgV.trans h0)
    let R' := TauCeti.SheafOfModules.ringCatSheaf S.sheaf
    let F : SheafOfModules.{0} R' ⥤ ModuleCat.{0} (R'.obj.obj (op V)) :=
      SheafOfModules.forget R' ⋙ PresheafOfModules.evaluation R'.obj (op V)
    have hlim : IsLimit (F.mapCone (KernelFork.ofι SC.iCycles SC.iCycles_g)) :=
      isLimitOfPreserves F SC.cyclesIsKernel
    let A := R'.obj.obj (op V)
    let φV : ModuleCat.of A A ⟶ (parallelPair SC.g 0 ⋙ F).obj WalkingParallelPair.zero :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton A (SC.X₂.val.obj (op V)) eV)
    let cV : Cone (parallelPair SC.g 0 ⋙ F) :=
      { pt := ModuleCat.of A A
        π :=
          { app := fun j ↦ match j with
              | WalkingParallelPair.zero => φV
              | WalkingParallelPair.one => 0
            naturality := fun j k g ↦ by
              cases g with
              | id _ => simp
              | left =>
                ext
                change (0 : SC.X₃.val.obj (op V)) = (SC.g.val.app (op V)) ((1 : A) • eV)
                rw [one_smul]; exact hgV'.symm
              | right =>
                ext
                change (0 : SC.X₃.val.obj (op V)) = (0 : SC.X₂.val.obj (op V) ⟶ SC.X₃.val.obj (op V)) ((1 : A) • eV)
                rfl } }
    let liftV : ModuleCat.of A A ⟶ SC.cycles.val.obj (op V) := hlim.lift cV
    let aV : Γ(SC.cycles, V) := liftV (1 : A)
    have haV : SC.iCycles.app V aV = eV := by
      have hfacV := congrArg (fun g : ModuleCat.of A A ⟶ SC.X₂.val.obj (op V) ↦ g (1 : A))
        (hlim.fac cV WalkingParallelPair.zero)
      exact hfacV.trans (one_smul (A : Type) eV)
    refine ⟨SC.cycles.presheaf.germ V x hxV aV, ?_⟩
    exact (Hom.stalkₗ_germ SC.iCycles V x hxV aV).trans
      ((congrArg (SC.X₂.presheaf.germ V x hxV) haV).trans
        (SC.X₂.presheaf.germ_res_apply iVU x hxV e))
  · rintro ⟨a, rfl⟩
    obtain ⟨U, hxU, s, rfl⟩ := SC.cycles.presheaf.exists_germ_eq a
    rw [Hom.stalkₗ_germ, Hom.stalkₗ_germ]
    have hcomp : (SC.iCycles ≫ SC.g).app U s = 0 := by rw [SC.iCycles_g]; simp
    exact hcomp ▸ (map_zero (SC.X₃.presheaf.germ U x hxU).hom)

lemma exact_stalkₗ_toCycles_homologyπ {S : Scheme.{0}} (SC : ShortComplex S.Modules) (x : S) :
    Function.Exact (SC.toCycles.stalkₗ x) (SC.homologyπ.stalkₗ x) := by
  have hImComp : Abelian.image.ι SC.toCycles ≫ SC.homologyπ = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage SC.toCycles), ← Category.assoc,
      Abelian.image.fac, SC.toCycles_comp_homologyπ, comp_zero]
  have hSE : (ShortComplex.mk (Abelian.image.ι SC.toCycles) SC.homologyπ hImComp).ShortExact := by
    have hCok : IsColimit (CokernelCofork.ofπ SC.homologyπ hImComp) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {Z} k hk ↦ SC.homologyIsCokernel.desc (CokernelCofork.ofπ k (by
          rw [← Abelian.image.fac SC.toCycles, Category.assoc, hk, comp_zero])))
        (fun {Z} k hk ↦ SC.homologyIsCokernel.fac (CokernelCofork.ofπ k _) WalkingParallelPair.one)
        (fun {Z} k hk m hm ↦ SC.homologyIsCokernel.uniq (CokernelCofork.ofπ k _) m fun j ↦ by
          cases j with
          | zero =>
            change (SC.toCycles ≫ SC.homologyπ) ≫ m = SC.toCycles ≫ k
            rw [SC.toCycles_comp_homologyπ, zero_comp, ← Abelian.image.fac SC.toCycles,
              Category.assoc, hk, comp_zero]
          | one => exact hm)
    exact
      { exact := ShortComplex.exact_of_g_is_cokernel _ hCok
        mono_f := inferInstance
        epi_g := inferInstance }
  have hst := stalk_shortExact_of_shortExact (R := S.sheaf) hSE x
  have hEpiF : Epi (Abelian.factorThruImage SC.toCycles) := inferInstance
  have hsurj : Function.Surjective ((Abelian.factorThruImage SC.toCycles).stalkₗ x) := by
    intro u
    obtain ⟨v, hv⟩ := @surjective_stalkMapCommRing_of_epi _ S.sheaf _ _
      (Abelian.factorThruImage SC.toCycles) hEpiF x u
    exact ⟨v, (stalkₗ_eq_stalkMapCommRing _ x v).trans hv⟩
  intro y
  have hst' : (SC.homologyπ.stalkₗ x) y = 0 ↔
      y ∈ Set.range ((Abelian.image.ι SC.toCycles).stalkₗ x) := by
    refine Iff.trans ?_ ((hst.2.1 y).trans ?_)
    · rw [stalkₗ_eq_stalkMapCommRing]
      rfl
    · constructor
      · rintro ⟨u, hu⟩; exact ⟨u, (stalkₗ_eq_stalkMapCommRing _ x u).trans hu⟩
      · rintro ⟨u, hu⟩; exact ⟨u, (stalkₗ_eq_stalkMapCommRing _ x u).symm.trans hu⟩
  rw [hst']
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := hsurj u
    refine ⟨v, ?_⟩
    obtain ⟨U, hxU, s, rfl⟩ := SC.X₁.presheaf.exists_germ_eq v
    rw [Hom.stalkₗ_germ, Hom.stalkₗ_germ, Hom.stalkₗ_germ]
    have hfac := congrArg (fun φ : SC.X₁ ⟶ SC.cycles ↦ φ.app U s) (Abelian.image.fac SC.toCycles)
    exact congrArg (SC.cycles.presheaf.germ U x hxU) hfac.symm
  · rintro ⟨v, rfl⟩
    refine ⟨(Abelian.factorThruImage SC.toCycles).stalkₗ x v, ?_⟩
    obtain ⟨U, hxU, s, rfl⟩ := SC.X₁.presheaf.exists_germ_eq v
    rw [Hom.stalkₗ_germ, Hom.stalkₗ_germ, Hom.stalkₗ_germ]
    have hfac := congrArg (fun φ : SC.X₁ ⟶ SC.cycles ↦ φ.app U s) (Abelian.image.fac SC.toCycles)
    exact congrArg (SC.cycles.presheaf.germ U x hxU) hfac

lemma mono_iCycles_of_shortComplex {S : Scheme.{0}} (SC : ShortComplex S.Modules) :
    Mono SC.iCycles :=
  ⟨fun {Z} f g hfg ↦ SC.cyclesIsKernel.hom_ext fun j ↦ by
    cases j with
    | zero => exact hfg
    | one =>
      change f ≫ (SC.iCycles ≫ SC.g) = g ≫ (SC.iCycles ≫ SC.g)
      rw [SC.iCycles_g, comp_zero, comp_zero]⟩

lemma epi_homologyπ_of_shortComplex {S : Scheme.{0}} (SC : ShortComplex S.Modules) :
    Epi SC.homologyπ :=
  ⟨fun {Z} f g hfg ↦ SC.homologyIsCokernel.hom_ext fun j ↦ by
    cases j with
    | zero =>
      change (SC.toCycles ≫ SC.homologyπ) ≫ f = (SC.toCycles ≫ SC.homologyπ) ≫ g
      rw [SC.toCycles_comp_homologyπ, zero_comp, zero_comp]
    | one => exact hfg⟩

lemma injective_iCycles_stalkₗ {S : Scheme.{0}} (SC : ShortComplex S.Modules) (x : S) :
    Function.Injective (SC.iCycles.stalkₗ x) := by
  have hi := (SheafOfModules.mono_iff_forall_injective_stalkMapCommRing (R := S.sheaf) SC.iCycles).mp
    (mono_iCycles_of_shortComplex SC) x
  intro a b hab
  exact hi ((stalkₗ_eq_stalkMapCommRing SC.iCycles x a).symm.trans
    (hab.trans (stalkₗ_eq_stalkMapCommRing SC.iCycles x b)))

lemma surjective_homologyπ_stalkₗ {S : Scheme.{0}} (SC : ShortComplex S.Modules) (x : S) :
    Function.Surjective (SC.homologyπ.stalkₗ x) := by
  have hEpi : Epi SC.homologyπ := epi_homologyπ_of_shortComplex SC
  intro u
  obtain ⟨v, hv⟩ := @surjective_stalkMapCommRing_of_epi _ S.sheaf _ _ SC.homologyπ hEpi x u
  exact ⟨v, (stalkₗ_eq_stalkMapCommRing SC.homologyπ x v).trans hv⟩

/-- Canonical `𝒪_{S,x}`-linear equivalence `(SC.cycles)_x ≃ₗ ker(SC.g_x)`. -/
def shortComplexCyclesEquiv {S : Scheme.{0}} (SC : ShortComplex S.Modules) (x : S) :
    SC.cycles.presheaf.stalk x ≃ₗ[S.presheaf.stalk x] LinearMap.ker (SC.g.stalkₗ x) :=
  LinearEquiv.ofBijective
    ((SC.iCycles.stalkₗ x).codRestrict (LinearMap.ker (SC.g.stalkₗ x))
      fun c ↦ (exact_stalkₗ_iCycles_g SC x _).mpr ⟨c, rfl⟩)
    ⟨fun _ _ h ↦ injective_iCycles_stalkₗ SC x (congrArg Subtype.val h),
      fun z ↦ let ⟨c, hc⟩ := (exact_stalkₗ_iCycles_g SC x z.1).mp z.2; ⟨c, Subtype.ext hc⟩⟩

/-- Canonical `𝒪_{S,x}`-linear equivalence `ker(g_x) ⧸ range(f_x) ≃ₗ[𝒪_{S,x}] (SC.homology)_x`
for any `SC : ShortComplex S.Modules`. -/
def shortComplexStalkHomologyEquiv {S : Scheme.{0}} (SC : ShortComplex S.Modules) (x : S) :
    let Z := LinearMap.ker (SC.g.stalkₗ x)
    let B := (LinearMap.range (SC.f.stalkₗ x)).comap Z.subtype
    (Z ⧸ B) ≃ₗ[S.presheaf.stalk x] SC.homology.presheaf.stalk x := by
  let Z := LinearMap.ker (SC.g.stalkₗ x)
  let B := (LinearMap.range (SC.f.stalkₗ x)).comap Z.subtype
  let eZ := shortComplexCyclesEquiv SC x
  let φ : Z →ₗ[S.presheaf.stalk x] SC.homology.presheaf.stalk x :=
    (SC.homologyπ.stalkₗ x).comp eZ.symm.toLinearMap
  have hker : LinearMap.ker φ = B := by
    ext z
    change (SC.homologyπ.stalkₗ x) (eZ.symm z) = 0 ↔ ∃ w, (SC.f.stalkₗ x) w = z.1
    rw [exact_stalkₗ_toCycles_homologyπ SC x]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hiw : (SC.iCycles.stalkₗ x) ((SC.toCycles.stalkₗ x) w) = (SC.f.stalkₗ x) w := by
        obtain ⟨U, hxU, s, rfl⟩ := SC.X₁.presheaf.exists_germ_eq w
        rw [Hom.stalkₗ_germ, Hom.stalkₗ_germ, Hom.stalkₗ_germ]
        exact congrArg (SC.X₂.presheaf.germ U x hxU)
          (congrArg (fun ψ : SC.X₁ ⟶ SC.X₂ ↦ ψ.app U s) SC.toCycles_i)
      rw [← hiw, hw]
      exact congrArg Subtype.val (eZ.apply_symm_apply z)
    · rintro ⟨w, hw⟩
      refine ⟨w, eZ.injective (Subtype.ext ?_)⟩
      rw [eZ.apply_symm_apply]
      change (SC.iCycles.stalkₗ x) ((SC.toCycles.stalkₗ x) w) = z.1
      rw [← hw]
      obtain ⟨U, hxU, s, rfl⟩ := SC.X₁.presheaf.exists_germ_eq w
      rw [Hom.stalkₗ_germ, Hom.stalkₗ_germ, Hom.stalkₗ_germ]
      exact congrArg (SC.X₂.presheaf.germ U x hxU)
        (congrArg (fun ψ : SC.X₁ ⟶ SC.X₂ ↦ ψ.app U s) SC.toCycles_i)
  exact (Submodule.quotEquivOfEq B (LinearMap.ker φ) hker.symm).trans
    (φ.quotKerEquivOfSurjective ((surjective_homologyπ_stalkₗ SC x).comp eZ.symm.surjective))

lemma ker_sc_g_eq {S : Scheme.{0}} (C : CochainComplex S.Modules ℕ) (N : ℕ)
    (h0 : ∀ k, N ≤ k → IsZero (C.X k)) (x : S) (k : ℕ) :
    (stalkComplex C N h0 x).Z k = LinearMap.ker ((C.sc k).g.stalkₗ x) := by
  change LinearMap.ker ((C.d k (k + 1)).stalkₗ x) =
    LinearMap.ker ((C.d k ((ComplexShape.up ℕ).next k)).stalkₗ x)
  generalize h : (ComplexShape.up ℕ).next k = j
  rw [CochainComplex.next ℕ k] at h; subst h; rfl

lemma range_sc_f_eq {S : Scheme.{0}} (C : CochainComplex S.Modules ℕ) (N : ℕ)
    (h0 : ∀ k, N ≤ k → IsZero (C.X k)) (x : S) (k : ℕ) :
    (stalkComplex C N h0 x).B k = LinearMap.range ((C.sc k).f.stalkₗ x) := by
  cases k with
  | zero =>
    change (⊥ : Submodule _ _) = LinearMap.range ((C.d ((ComplexShape.up ℕ).prev 0) 0).stalkₗ x)
    generalize h : (ComplexShape.up ℕ).prev 0 = j
    rw [CochainComplex.prev_nat_zero] at h; subst h
    have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
    rw [hd0, Hom.stalkₗ_zero, LinearMap.range_zero]
  | succ k =>
    change LinearMap.range ((C.d k (k + 1)).stalkₗ x) =
      LinearMap.range ((C.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).stalkₗ x)
    generalize h : (ComplexShape.up ℕ).prev (k + 1) = j
    rw [CochainComplex.prev_nat_succ] at h; subst h; rfl

/-- Canonical `𝒪_{S,x}`-linear equivalence `(stalkComplex C N h0 x).H k ≃ₗ[𝒪_{S,x}] (H^k C)_x`. -/
def stalkComplexHomologyEquiv {S : Scheme.{0}} (C : CochainComplex S.Modules ℕ) (N : ℕ)
    (h0 : ∀ k, N ≤ k → IsZero (C.X k)) (x : S) (k : ℕ) :
    (stalkComplex C N h0 x).H k ≃ₗ[S.presheaf.stalk x]
      ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C).presheaf.stalk x := by
  let SC := C.sc k
  have hZ : (stalkComplex C N h0 x).Z k = LinearMap.ker (SC.g.stalkₗ x) := ker_sc_g_eq C N h0 x k
  have hB : (stalkComplex C N h0 x).B k = LinearMap.range (SC.f.stalkₗ x) := range_sc_f_eq C N h0 x k
  let eZ : (stalkComplex C N h0 x).Z k ≃ₗ[S.presheaf.stalk x] LinearMap.ker (SC.g.stalkₗ x) :=
    LinearEquiv.ofEq _ _ hZ
  let eQ : (stalkComplex C N h0 x).H k ≃ₗ[S.presheaf.stalk x]
      (LinearMap.ker (SC.g.stalkₗ x) ⧸ (LinearMap.range (SC.f.stalkₗ x)).comap (LinearMap.ker (SC.g.stalkₗ x)).subtype) :=
    Submodule.Quotient.equiv _ _ eZ (by
      ext z; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, BoundedComplex.BInZ]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [← hB]; exact hw
      · intro hz; refine ⟨⟨z.1, hZ.symm ▸ z.2⟩, hB.symm ▸ hz, Subtype.ext rfl⟩)
  exact eQ.trans (shortComplexStalkHomologyEquiv SC x)

/-- `stalkComplexHomologyEquiv` commutes with `stalkToGeneric` and `hLoc` on an integral scheme. -/
theorem stalkComplexHomologyEquiv_naturality {S : Scheme.{0}} [IsIntegral S]
    (C : CochainComplex S.Modules ℕ) (N : ℕ) (h0 : ∀ k, N ≤ k → IsZero (C.X k))
    [∀ k, (C.X k).IsQuasicoherent] (y : S) (k : ℕ) (z : (stalkComplex C N h0 y).H k) :
    stalkToGeneric ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C) y
        (stalkComplexHomologyEquiv C N h0 y k z) =
      stalkComplexHomologyEquiv C N h0 (genericPoint S) k
        ((baseChangeStalkComplexEquiv C N h0 y).hEquiv k
          ((stalkComplex C N h0 y).hLoc (K := S.functionField) k z)) := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let SC := C.sc k
  have hexZy := exact_stalkₗ_iCycles_g SC y
  have hm' : SC.g.stalkₗ y m = 0 := (ker_sc_g_eq C N h0 y k ▸ hm : m ∈ LinearMap.ker (SC.g.stalkₗ y))
  obtain ⟨c, hc⟩ := (hexZy m).mp hm'
  have hcη : SC.iCycles.stalkₗ (genericPoint S) (stalkToGeneric SC.cycles y c) =
      stalkToGeneric (C.X k) y m := by
    rw [← stalkToGeneric_naturality SC.iCycles y c, hc]; rfl
  have hL : stalkComplexHomologyEquiv C N h0 y k (Submodule.Quotient.mk ⟨m, hm⟩) =
      SC.homologyπ.stalkₗ y c := by
    dsimp only [stalkComplexHomologyEquiv, shortComplexStalkHomologyEquiv, LinearEquiv.trans_apply,
      Submodule.Quotient.equiv_apply]
    change SC.homologyπ.stalkₗ y ((shortComplexCyclesEquiv SC y).symm ⟨m, hm'⟩) =
      SC.homologyπ.stalkₗ y c
    congr 1
    apply injective_iCycles_stalkₗ SC y
    have h1 := congrArg Subtype.val ((shortComplexCyclesEquiv SC y).apply_symm_apply ⟨m, hm'⟩)
    exact h1.trans hc.symm
  have hR : stalkComplexHomologyEquiv C N h0 (genericPoint S) k
        ((baseChangeStalkComplexEquiv C N h0 y).hEquiv k
          ((stalkComplex C N h0 y).hLoc (K := S.functionField) k
            (Submodule.Quotient.mk ⟨m, hm⟩))) =
      SC.homologyπ.stalkₗ (genericPoint S) (stalkToGeneric SC.cycles y c) := by
    dsimp only [stalkComplexHomologyEquiv, shortComplexStalkHomologyEquiv, LinearEquiv.trans_apply,
      Submodule.Quotient.equiv_apply]
    let m' : (C.X k).presheaf.stalk y := m
    have hmη : SC.g.stalkₗ (genericPoint S) (stalkToGeneric (C.X k) y m') = 0 := by
      rw [← hcη]
      exact (exact_stalkₗ_iCycles_g SC (genericPoint S) _).mpr ⟨stalkToGeneric SC.cycles y c, rfl⟩
    have hmη_bc : SC.g.stalkₗ (genericPoint S)
        (baseChangeStalkEquiv (C.X k) y (1 ⊗ₜ[S.presheaf.stalk y] m')) = 0 := by
      rw [baseChangeStalkEquiv_tmul, one_smul]; exact hmη
    change SC.homologyπ.stalkₗ (genericPoint S)
        ((shortComplexCyclesEquiv SC (genericPoint S)).symm
          ⟨baseChangeStalkEquiv (C.X k) y (1 ⊗ₜ[S.presheaf.stalk y] m'), hmη_bc⟩) =
      SC.homologyπ.stalkₗ (genericPoint S) (stalkToGeneric SC.cycles y c)
    congr 1
    apply injective_iCycles_stalkₗ SC (genericPoint S)
    have h1 := congrArg Subtype.val
      ((shortComplexCyclesEquiv SC (genericPoint S)).apply_symm_apply
        ⟨baseChangeStalkEquiv (C.X k) y (1 ⊗ₜ[S.presheaf.stalk y] m'), hmη_bc⟩)
    refine h1.trans ?_
    change baseChangeStalkEquiv (C.X k) y (1 ⊗ₜ[S.presheaf.stalk y] m') =
      SC.iCycles.stalkₗ (genericPoint S) (stalkToGeneric SC.cycles y c)
    rw [baseChangeStalkEquiv_tmul, one_smul, hcη]
  exact (congrArg _ hL).trans ((stalkToGeneric_naturality SC.homologyπ y c).trans hR.symm)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
