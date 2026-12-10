module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

/-!
# Equivariant `I`-Fold Segre Closed Immersion

Constructs for any commutative ring `R`, coordinate type `σ`, and finite type `I` the `I`-fold
Segre closed immersion over `Spec R`:
`piSegre R I σ : (piProj R I σ).left ⟶ Proj (MvPolynomial.homogeneousSubmodule (I → σ) R)`,
proves it is a closed immersion over `Spec R`, computes preimages of standard basic opens, and
proves equivariance under permutations `e : I ≃ I`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial
  TauCeti.MvPolynomial

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section PiSegre

variable (R I σ : Type) [CommRing R] [Fintype I]

/-- The `I`-fold product `∏_{g : I} Proj R[X_s]` over `Spec R`. -/
abbrev piProj : Over (Spec (.of R)) :=
  ∏ᶜ fun _ : I ↦ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R))

variable {I σ}

/-- Standard affine chart `∏_{g : I} Spec R[X_s]_{(X_{i g})}` of `piProj R I σ`. -/
abbrev piSegreChart (i : I → σ) : Over (Spec (.of R)) :=
  ∏ᶜ fun g : I ↦ Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap R (Away (homogeneousSubmodule σ R) (X (i g))))))

lemma mem_X (s : σ) :
    (X s : MvPolynomial σ R) ∈ homogeneousSubmodule σ R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R s)

omit [Fintype I] in
lemma mem_XI (φ : I → σ) :
    (X φ : MvPolynomial (I → σ) R) ∈ homogeneousSubmodule (I → σ) R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R φ)

noncomputable def piSegreCoverF (i : I → σ) : piSegreChart R i ⟶ piProj R I σ :=
  Pi.lift fun g ↦ Pi.π _ g ≫ Over.homMk
    (Proj.awayι (homogeneousSubmodule σ R) (X (i g)) (mem_X R (i g)) one_pos)
    (Proj.awayι_toSpecCoeff _ (mem_X R (i g)) one_pos)

/-- Standard chart open `⋂_g π_g⁻¹(D₊(X_{i g}))` in `piProj R I σ`. -/
def piSegreChartOpen (i : I → σ) : (piProj R I σ).left.Opens :=
  Finset.univ.inf fun g : I ↦ ((Pi.π _ g : piProj R I σ ⟶ _).left) ⁻¹ᵁ
    Proj.basicOpen (homogeneousSubmodule σ R) (X (i g))

private lemma mem_finsetInf_opens {Z : Scheme.{0}} {α : Type*} (s : Finset α)
    (U : α → Z.Opens) (x : Z) :
    x ∈ s.inf U ↔ ∀ a ∈ s, x ∈ U a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, TopologicalSpace.Opens.mem_inf, ih]
    simp [Finset.mem_insert]

lemma mem_piSegreChartOpen_iff (i : I → σ) (x : (piProj R I σ).left) :
    x ∈ piSegreChartOpen R i ↔
      ∀ g : I, ((Pi.π _ g : piProj R I σ ⟶ _).left) x ∈
        Proj.basicOpen (homogeneousSubmodule σ R) (X (i g)) := by
  dsimp only [piSegreChartOpen]
  rw [mem_finsetInf_opens]
  simp

private lemma piSegreCoverF_mem_chartOpen (i : I → σ) (x : (piSegreChart R i).left) :
    (piSegreCoverF R i).left x ∈ piSegreChartOpen R i := by
  rw [mem_piSegreChartOpen_iff]
  intro g
  rw [← Scheme.Hom.comp_apply]
  have hcomp : (piSegreCoverF R i).left ≫ (Pi.π _ g : piProj R I σ ⟶ _).left =
      (Pi.π _ g : piSegreChart R i ⟶ _).left ≫
        Proj.awayι _ (X (i g)) (mem_X R (i g)) one_pos := by
    change ((piSegreCoverF R i) ≫ Pi.π _ g).left = _
    simp [piSegreCoverF]
  rw [hcomp, Scheme.Hom.comp_apply, ← Proj.opensRange_awayι _ (X (i g)) (mem_X R (i g)) one_pos]
  exact Set.mem_range_self _

private noncomputable def piSegreChartIsoOpen (i : I → σ) :
    (piSegreChart R i).left ≅ (piSegreChartOpen R i).toScheme :=
  let U := piSegreChartOpen R i
  let B (g : I) := Proj.basicOpen (homogeneousSubmodule σ R) (X (i g))
  let e_g (g : I) : (B g).toScheme ≅ Spec (.of (Away (homogeneousSubmodule σ R) (X (i g)))) :=
    Proj.basicOpenIsoSpec (homogeneousSubmodule σ R) (X (i g)) (mem_X R (i g)) one_pos
  let toOpen : (piSegreChart R i).left ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (piSegreCoverF R i).left (by
      rintro _ ⟨x, rfl⟩
      rw [← Scheme.Hom.coe_opensRange, SetLike.mem_coe, Scheme.Opens.opensRange_ι]
      exact piSegreCoverF_mem_chartOpen R i x)
  have hto_fac : toOpen ≫ U.ι = (piSegreCoverF R i).left :=
    IsOpenImmersion.lift_fac U.ι (piSegreCoverF R i).left _
  let legRaw (g : I) : U.toScheme ⟶ (B g).toScheme :=
    IsOpenImmersion.lift (B g).ι (U.ι ≫ (Pi.π _ g : piProj R I σ ⟶ _).left) (by
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      rw [← Scheme.Hom.coe_opensRange, SetLike.mem_coe, Scheme.Opens.opensRange_ι]
      exact (mem_piSegreChartOpen_iff R i y).mp hy g)
  have hlegRaw (g : I) : legRaw g ≫ (B g).ι =
      U.ι ≫ (Pi.π _ g : piProj R I σ ⟶ _).left :=
    IsOpenImmersion.lift_fac (B g).ι _ _
  let leg (g : I) : U.toScheme ⟶ Spec (.of (Away (homogeneousSubmodule σ R) (X (i g)))) :=
    legRaw g ≫ (e_g g).hom
  have hleg_comp (g : I) :
      leg g ≫ Proj.awayι (homogeneousSubmodule σ R) (X (i g)) (mem_X R (i g)) one_pos =
        U.ι ≫ (Pi.π _ g : piProj R I σ ⟶ _).left := by
    dsimp only [leg, e_g]
    rw [← Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc, hlegRaw g]
  let fromOpenOv : Over.mk (U.ι ≫ (piProj R I σ).hom) ⟶ piSegreChart R i :=
    Pi.lift fun g ↦ Over.homMk (leg g) (by
      dsimp only [Over.mk_hom]
      rw [← Proj.awayι_toSpecCoeff _ (mem_X R (i g)) one_pos, ← Category.assoc, hleg_comp g,
        Category.assoc]
      congr 1
      exact (Pi.π _ g : piProj R I σ ⟶ _).w)
  have hto_w : toOpen ≫ (U.ι ≫ (piProj R I σ).hom) = (piSegreChart R i).hom := by
    rw [← Category.assoc, hto_fac]; exact (piSegreCoverF R i).w
  let toOpenOv : piSegreChart R i ⟶ Over.mk (U.ι ≫ (piProj R I σ).hom) :=
    Over.homMk toOpen hto_w
  { hom := toOpen
    inv := fromOpenOv.left
    hom_inv_id := by
      change (toOpenOv ≫ fromOpenOv).left = Over.Hom.left (𝟙 (piSegreChart R i))
      refine congrArg Over.Hom.left (Pi.hom_ext _ _ fun g ↦ ?_)
      apply Over.OverMorphism.ext
      rw [Category.assoc, Category.id_comp]
      have hπ : fromOpenOv ≫ (Pi.π _ g : piSegreChart R i ⟶ _) =
          Over.homMk (leg g) (by
            dsimp only [Over.mk_hom]
            rw [← Proj.awayι_toSpecCoeff _ (mem_X R (i g)) one_pos, ← Category.assoc, hleg_comp g,
              Category.assoc]
            congr 1; exact (Pi.π _ g : piProj R I σ ⟶ _).w) := by
        simp [fromOpenOv]
      change (toOpenOv ≫ (fromOpenOv ≫ Pi.π _ g)).left = _
      rw [hπ]
      change toOpen ≫ leg g = (Pi.π _ g : piSegreChart R i ⟶ _).left
      rw [← cancel_mono (Proj.awayι (homogeneousSubmodule σ R) (X (i g)) (mem_X R (i g)) one_pos),
        Category.assoc, hleg_comp g, ← Category.assoc, hto_fac]
      change ((piSegreCoverF R i) ≫ Pi.π _ g).left = _
      simp [piSegreCoverF]
    inv_hom_id := by
      rw [← cancel_mono U.ι, Category.assoc, Category.id_comp, hto_fac]
      have hcomp : fromOpenOv ≫ piSegreCoverF R i = Over.homMk U.ι rfl := by
        apply Pi.hom_ext; intro g
        apply Over.OverMorphism.ext
        change fromOpenOv.left ≫ ((piSegreCoverF R i) ≫ Pi.π _ g).left =
          U.ι ≫ (Pi.π _ g : piProj R I σ ⟶ _).left
        simp only [piSegreCoverF, Over.comp_left, Over.homMk_left, limit.lift_π,
          Fan.mk_pt, Fan.mk_π_app]
        rw [← Category.assoc]
        have hπ : fromOpenOv.left ≫ (Pi.π _ g : piSegreChart R i ⟶ _).left = leg g := by
          change (fromOpenOv ≫ Pi.π _ g).left = _; simp [fromOpenOv]
        rw [hπ, hleg_comp g]
      exact congrArg Over.Hom.left hcomp }

private lemma piSegreChartIsoOpen_hom_ι (i : I → σ) :
    (piSegreChartIsoOpen R i).hom ≫ (piSegreChartOpen R i).ι = (piSegreCoverF R i).left :=
  IsOpenImmersion.lift_fac _ _ _

instance isOpenImmersion_piSegreCoverF (i : I → σ) :
    IsOpenImmersion (piSegreCoverF R i).left := by
  rw [← piSegreChartIsoOpen_hom_ι R i]
  infer_instance

lemma opensRange_piSegreCoverF (i : I → σ) :
    ((piSegreCoverF R i).left).opensRange = piSegreChartOpen R i := by
  apply TopologicalSpace.Opens.ext
  have h : (piSegreChartIsoOpen R i).hom.opensRange = ⊤ :=
    Scheme.Hom.opensRange_of_isIso _
  have hrange : Set.range (piSegreChartIsoOpen R i).hom.base = Set.univ := by
    rw [← Scheme.Hom.coe_opensRange, h]; rfl
  rw [Scheme.Hom.coe_opensRange, ← piSegreChartIsoOpen_hom_ι R i, Scheme.Hom.comp_base,
    TopCat.coe_comp, Set.range_comp, hrange, Set.image_univ, ← Scheme.Hom.coe_opensRange,
    Scheme.Opens.opensRange_ι]

variable (I σ) in
/-- Open affine cover of `piProj R I σ` by the standard chart products. -/
noncomputable abbrev piSegreCover : (piProj R I σ).left.OpenCover where
  I₀ := I → σ
  X i := (piSegreChart R i).left
  f i := (piSegreCoverF R i).left
  mem₀ := by
    refine ⟨fun x ↦ ?_, fun _ _ h ↦ ?_⟩
    · let idx : I → σ := fun g ↦ (TopologicalSpace.Opens.mem_iSup.mp ((Proj.iSup_basicOpen_eq_top
        (homogeneousSubmodule σ R) (X : σ → MvPolynomial σ R)
        (irrelevant_eq_span_X σ R).le).ge
        (Set.mem_univ ((Pi.π _ g : piProj R I σ ⟶ _).left x)))).choose
      have hx_open : x ∈ piSegreChartOpen R idx := by
        rw [mem_piSegreChartOpen_iff]
        intro g
        exact (TopologicalSpace.Opens.mem_iSup.mp ((Proj.iSup_basicOpen_eq_top
          (homogeneousSubmodule σ R) (X : σ → MvPolynomial σ R)
          (irrelevant_eq_span_X σ R).le).ge
            (Set.mem_univ ((Pi.π _ g : piProj R I σ ⟶ _).left x)))).choose_spec
      have hx_range : x ∈ ((piSegreCoverF R idx).left).opensRange := by
        rw [opensRange_piSegreCoverF]; exact hx_open
      obtain ⟨y, hy⟩ := hx_range
      exact ⟨_, Scheme.forget.map (piSegreCoverF R idx).left, ⟨⟨idx⟩⟩, y, hy⟩
    · rcases h with ⟨i⟩
      exact isOpenImmersion_piSegreCoverF R i

noncomputable def piSegreChartSection (i : I → σ) (φ : I → σ) :
    Γ((piSegreChart R i).left, ⊤) :=
  ∏ g : I, ((Scheme.ΓSpecIso (.of (Away (homogeneousSubmodule σ R) (X (i g))))).inv ≫
    ((Pi.π _ g : piSegreChart R i ⟶ _).left).appTop).hom (awayXRatio (i g) (φ g))

@[simp]
lemma piSegreChartSection_self (i : I → σ) :
    piSegreChartSection R i i = 1 := by
  simp [piSegreChartSection]

noncomputable def piSegreChartCoeff (i : I → σ) :
    R →+* Γ((piSegreChart R i).left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (piSegreChart R i).hom.appTop).hom

noncomputable def piSegreChartEval (i : I → σ) :
    MvPolynomial (I → σ) R →+* Γ((piSegreChart R i).left, ⊤) :=
  eval₂Hom (piSegreChartCoeff R i) (piSegreChartSection R i)

lemma piSegreChartEval_irrelevant (i : I → σ) :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (I → σ) R)).toIdeal.map
      (piSegreChartEval R i) = ⊤ := by
  rw [irrelevant_eq_span_X, Ideal.map_span, ← Set.range_comp, Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨i, by simp [piSegreChartEval]⟩

noncomputable def piSegreChartHom (i : I → σ) :
    (piSegreChart R i).left ⟶ Proj (homogeneousSubmodule (I → σ) R) :=
  Proj.fromOfGlobalSections _ (piSegreChartEval R i) (piSegreChartEval_irrelevant R i)

private lemma piSegreChartSection_rescaling {Z : Scheme.{0}} (i k : I → σ)
    (p : Z ⟶ (piSegreChart R i).left) (q : Z ⟶ (piSegreChart R k).left)
    (h : p ≫ (piSegreCover R I σ).f i = q ≫ (piSegreCover R I σ).f k) :
    ∃ c : Γ(Z, ⊤)ˣ, ∀ φ,
      q.appTop.hom (piSegreChartSection R k φ) = c * p.appTop.hom (piSegreChartSection R i φ) := by
  have hg (g : I) : ∃ c_g : Γ(Z, ⊤)ˣ, ∀ s : σ,
      ((Scheme.ΓSpecIso _).inv ≫ (q ≫ (Pi.π _ g : piSegreChart R k ⟶ _).left).appTop).hom
          (awayXRatio (k g) s) =
        c_g * ((Scheme.ΓSpecIso _).inv ≫ (p ≫ (Pi.π _ g : piSegreChart R i ⟶ _).left).appTop).hom
          (awayXRatio (i g) s) := by
    refine Proj.awayXRatio_rescaling R (i g) (k g) _ _ ?_
    have hp : (p ≫ (Pi.π _ g : piSegreChart R i ⟶ _).left) ≫
          Proj.awayι _ (X (i g)) (mem_X R (i g)) one_pos =
        p ≫ (piSegreCover R I σ).f i ≫ (Pi.π _ g : piProj R I σ ⟶ _).left := by
      rw [Category.assoc]; congr 1
      change (Pi.π _ g : piSegreChart R i ⟶ _).left ≫ _ =
        ((piSegreCoverF R i) ≫ Pi.π _ g).left
      simp [piSegreCoverF]
    have hq : (q ≫ (Pi.π _ g : piSegreChart R k ⟶ _).left) ≫
          Proj.awayι _ (X (k g)) (mem_X R (k g)) one_pos =
        q ≫ (piSegreCover R I σ).f k ≫ (Pi.π _ g : piProj R I σ ⟶ _).left := by
      rw [Category.assoc]; congr 1
      change (Pi.π _ g : piSegreChart R k ⟶ _).left ≫ _ =
        ((piSegreCoverF R k) ≫ Pi.π _ g).left
      simp [piSegreCoverF]
    have h' : p ≫ (piSegreCover R I σ).f i ≫ (Pi.π _ g : piProj R I σ ⟶ _).left =
        q ≫ (piSegreCover R I σ).f k ≫ (Pi.π _ g : piProj R I σ ⟶ _).left := by
      rw [← Category.assoc, ← Category.assoc, h]
    exact hp.trans (h'.trans hq.symm)
  choose c hc using hg
  refine ⟨∏ g : I, c g, fun φ ↦ ?_⟩
  simp only [piSegreChartSection, map_prod]
  rw [← Units.coeHom_apply, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  have hqg : q.appTop.hom (((Scheme.ΓSpecIso _).inv ≫
        ((Pi.π _ g : piSegreChart R k ⟶ _).left).appTop).hom
      (awayXRatio (k g) (φ g))) =
      ((Scheme.ΓSpecIso _).inv ≫ (q ≫ (Pi.π _ g : piSegreChart R k ⟶ _).left).appTop).hom
        (awayXRatio (k g) (φ g)) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]; rfl
  have hpg : p.appTop.hom (((Scheme.ΓSpecIso _).inv ≫
        ((Pi.π _ g : piSegreChart R i ⟶ _).left).appTop).hom
      (awayXRatio (i g) (φ g))) =
      ((Scheme.ΓSpecIso _).inv ≫ (p ≫ (Pi.π _ g : piSegreChart R i ⟶ _).left).appTop).hom
        (awayXRatio (i g) (φ g)) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]; rfl
  rw [hqg, hpg, hc g (φ g)]; rfl

lemma piSegreChartHom_compatible (i k : I → σ) :
    pullback.fst ((piSegreCover R I σ).f i) ((piSegreCover R I σ).f k) ≫
        piSegreChartHom R i =
      pullback.snd ((piSegreCover R I σ).f i) ((piSegreCover R I σ).f k) ≫
        piSegreChartHom R k := by
  let p := pullback.fst ((piSegreCover R I σ).f i) ((piSegreCover R I σ).f k)
  let q := pullback.snd ((piSegreCover R I σ).f i) ((piSegreCover R I σ).f k)
  obtain ⟨c, hc⟩ := piSegreChartSection_rescaling R i k p q pullback.condition
  have hcoeff : p.appTop.hom.comp (piSegreChartCoeff R i) =
      q.appTop.hom.comp (piSegreChartCoeff R k) := by
    have hw : p ≫ (piSegreChart R i).hom = q ≫ (piSegreChart R k).hom := by
      have hi : (piSegreCover R I σ).f i ≫ (piProj R I σ).hom = (piSegreChart R i).hom :=
        (piSegreCoverF R i).w
      have hk : (piSegreCover R I σ).f k ≫ (piProj R I σ).hom = (piSegreChart R k).hom :=
        (piSegreCoverF R k).w
      rw [← hi, ← hk, ← Category.assoc, ← Category.assoc, pullback.condition]
    exact congrArg (fun m : pullback ((piSegreCover R I σ).f i) ((piSegreCover R I σ).f k) ⟶
        Spec (.of R) ↦ ((Scheme.ΓSpecIso (.of R)).inv ≫ m.appTop).hom) hw
  have hscale : ∀ n, ∀ a ∈ homogeneousSubmodule (I → σ) R n,
      (q.appTop.hom.comp (piSegreChartEval R k)) a =
        c ^ n * (p.appTop.hom.comp (piSegreChartEval R i)) a := by
    intro n a ha
    change q.appTop.hom (eval₂ (piSegreChartCoeff R k) (piSegreChartSection R k) a) =
      c ^ n * p.appTop.hom (eval₂ (piSegreChartCoeff R i) (piSegreChartSection R i) a)
    rw [MvPolynomial.hom_eval₂ a _ q.appTop.hom, MvPolynomial.hom_eval₂ a _ p.appTop.hom, ← hcoeff]
    have hc' : (fun x ↦ q.appTop.hom (piSegreChartSection R k x)) =
        fun x ↦ c * p.appTop.hom (piSegreChartSection R i x) := funext hc
    rw [hc']
    exact ((mem_homogeneousSubmodule _ _).mp ha).eval₂_const_mul _ _ _
  dsimp only [piSegreChartHom]
  change p ≫ Proj.fromOfGlobalSections _ _ _ = q ≫ Proj.fromOfGlobalSections _ _ _
  rw [Proj.fromOfGlobalSections_naturality, Proj.fromOfGlobalSections_naturality]
  exact (TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    (homogeneousSubmodule (I → σ) R)
    (p.appTop.hom.comp (piSegreChartEval R i))
    (q.appTop.hom.comp (piSegreChartEval R k)) c hscale _).symm

variable (I σ) in
/-- The `I`-fold Segre morphism `∏_{g : I} Proj R[X_s] ⟶ Proj R[Z_φ]` over `Spec R`. -/
noncomputable def piSegre :
    (piProj R I σ).left ⟶ Proj (homogeneousSubmodule (I → σ) R) :=
  (piSegreCover R I σ).glueMorphisms (piSegreChartHom R) (piSegreChartHom_compatible R)

@[reassoc]
lemma piSegreCover_f_piSegre (i : I → σ) :
    (piSegreCover R I σ).f i ≫ piSegre R I σ = piSegreChartHom R i :=
  (piSegreCover R I σ).ι_glueMorphisms _ _ i

variable (I σ) in
/-- `piSegre` commutes with the base projections to `Spec R`. -/
@[reassoc]
theorem piSegre_toSpecCoeff :
    piSegre R I σ ≫ Proj.toSpecCoeff (homogeneousSubmodule (I → σ) R) = (piProj R I σ).hom := by
  refine (piSegreCover R I σ).hom_ext _ _ fun (i : I → σ) ↦ ?_
  rw [← Category.assoc, piSegreCover_f_piSegre]
  change piSegreChartHom R i ≫ Proj.toSpecCoeff (homogeneousSubmodule (I → σ) R) =
    (piSegreCoverF R i).left ≫ (piProj R I σ).hom
  rw [(piSegreCoverF R i).w]
  dsimp only [piSegreChartHom]
  have hspec : Proj.fromOfGlobalSections (homogeneousSubmodule (I → σ) R)
      (piSegreChartEval R i) (piSegreChartEval_irrelevant R i) =
      (piSegreChart R i).left.toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (I → σ) R)
          (piSegreChartEval R i) (by simp [piSegreChartEval]))) ≫
        Proj.awayι (homogeneousSubmodule (I → σ) R) (X i) (mem_XI R i) one_pos :=
    Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := homogeneousSubmodule (I → σ) R)
      (piSegreChartEval R i) (piSegreChartEval_irrelevant R i) one_pos (mem_XI R i)
      (by simp [piSegreChartEval])
  have hr : CommRingCat.ofHom (algebraMap R (Away (homogeneousSubmodule (I → σ) R) (X i))) ≫
      CommRingCat.ofHom (Away.lift (homogeneousSubmodule (I → σ) R)
        (piSegreChartEval R i) (by simp [piSegreChartEval])) =
      CommRingCat.ofHom (piSegreChartCoeff R i) := by
    ext r
    change Away.lift _ (piSegreChartEval R i) (by simp [piSegreChartEval])
      (algebraMap (homogeneousSubmodule (I → σ) R 0)
        (Away (homogeneousSubmodule (I → σ) R) (X i))
        (algebraMap R (homogeneousSubmodule (I → σ) R 0) r)) = _
    rw [Away.lift_algebraMap]; simp [piSegreChartEval]
  rw [hspec, Category.assoc, Category.assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp, hr]
  change (piSegreChart R i).left.toSpecΓ ≫
    Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (piSegreChart R i).hom.appTop) = _
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    ← Scheme.isoSpec_hom, Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.comp_id]

end PiSegre

end Lib.HilbertModularForms.Geometry.Engine
