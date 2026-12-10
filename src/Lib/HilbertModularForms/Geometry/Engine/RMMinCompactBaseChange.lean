module

public import Lib.HilbertModularForms.Geometry.Engine.RMBaseChangeHalfSpace
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactCodimTwo
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactOpenImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Scheme.Normal.TranscendentalSeparable
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Localization.Normal

/-!
# Complex Base Change of Normal Minimal Compactifications (`Y_O ×_{Spec O} Spec ℂ`)

Constructs the `ℂ`-base change `Y_ℂ = Y_O ×_{Spec O} Spec ℂ` of any normal proper integral scheme
`Y_O ⟶ Spec O` (`O ⊆ ℂ` a Noetherian domain) containing an open immersion `j_ab : X.U_ab ⟶ Y_O`,
and proves unconditionally:
- `IsLocallyNoetherian Y_ℂ` and `IsNormalScheme Y_ℂ` (via `FractionRing O` localization and
  `isNormalScheme_pullback_of_isTranscendentalSeparable`);
- an open immersion `rmBaseChangeOpen X ⟶ Y_ℂ` identifying `rmBaseChangeOpen X` with `U_ℂ ⊆ Y_ℂ`
  (`hU_ne` via `rmBaseChangeEta`);
- `∀ x ∉ U_ℂ, 2 ≤ Order.coheight x` from `∀ y ∉ j_ab.opensRange, 2 ≤ Order.coheight y` via
  `Flat.generalizingMap`;
- `holomorphicAt_minCompactBaseChangeEta`, `invertibleTensorZPow`, affine trivializing covers of
  `U_ℂ`, and dense trivializing open `U₀` under `IsIntegral Y_ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Order Over
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section InvertibleZPow

/-- Integer tensor power of an invertible sheaf `ω` (`ω^⊗k` for `k ≥ 0`, `(ω⁻¹)^⊗(-k)` for
`k < 0`). -/
def invertibleTensorZPow {Y : Scheme.{0}} (ω : InvertibleSheaf Y) (k : ℤ) : InvertibleSheaf Y :=
  if 0 ≤ k then TauCeti.tensorPow ω k.toNat
  else TauCeti.tensorPow (InvertibleSheaf.dual ω) (-k).toNat

@[simp]
lemma invertibleTensorZPow_ofNat {Y : Scheme.{0}} (ω : InvertibleSheaf Y) (k : ℕ) :
    invertibleTensorZPow ω (k : ℤ) = TauCeti.tensorPow ω k := by
  simp [invertibleTensorZPow]

end InvertibleZPow

section NormalFlatBaseChange

private lemma isNormalScheme_pullback_fractionRing {Y_O : Scheme.{0}} [IsNormalScheme Y_O]
    {O : Type} [CommRing O] [IsDomain O] (toBase : Y_O ⟶ Spec (.of O)) :
    IsNormalScheme
      (pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) := by
  refine isNormalScheme_pullback_of_forall_tensorProduct
    (k := O) (K := FractionRing O) (fun B _ _ hB q _ ↦ ?_) toBase
  have heq : O ⊗[O] B ≃+* B := (Algebra.TensorProduct.lid O B).toRingEquiv
  have hOB : ∀ (p : Ideal (O ⊗[O] B)) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
    RingEquiv.forall_isDomain_and_isIntegrallyClosed heq.symm hB
  exact TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization
    O⁰ (FractionRing O) hOB q

private lemma isIso_pullback_fst_comp_complex {Y_O : Scheme.{0}} {O : Type} [CommRing O]
    [IsDomain O] (toBase : Y_O ⟶ Spec (.of O)) (ιO : O →+* ℂ) (hιO : Function.Injective ιO) :
    let K := FractionRing O
    let φK : K →+* ℂ := IsFractionRing.lift hιO
    let fK : Spec (.of K) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O K))
    let fC : Spec (.of ℂ) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom φK)
    let Y_C := pullback toBase (Spec.map (CommRingCat.ofHom ιO))
    ∃ e : Y_C ≅ pullback (pullback.snd toBase fK) fC,
      e.hom ≫ pullback.fst (pullback.snd toBase fK) fC ≫ pullback.fst toBase fK =
        pullback.fst toBase (Spec.map (CommRingCat.ofHom ιO)) ∧
      e.hom ≫ pullback.snd (pullback.snd toBase fK) fC =
        pullback.snd toBase (Spec.map (CommRingCat.ofHom ιO)) := by
  intro K φK fK fC Y_C
  have hfac : Spec.map (CommRingCat.ofHom ιO) = fC ≫ fK := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
    ext x; change ιO x = φK (algebraMap O K x); exact (IsFractionRing.lift_algebraMap hιO x).symm
  let e1 : Y_C ≅ pullback toBase (fC ≫ fK) := pullback.congrHom rfl hfac
  let e2 : pullback toBase (fC ≫ fK) ≅ pullback (pullback.snd toBase fK) fC :=
    (pullbackLeftPullbackSndIso toBase fK fC).symm
  refine ⟨e1 ≪≫ e2, ?_, ?_⟩ <;> simp [e1, e2]

/-- Complex base change `Y_O ×_{Spec O} Spec ℂ` of a normal locally-finite-type scheme over an
integral domain `O ↪ ℂ` is normal and locally Noetherian. -/
theorem isNormalScheme_and_locallyNoetherian_complexBaseChange {Y_O : Scheme.{0}}
    [IsNormalScheme Y_O] {O : Type} [CommRing O] [IsDomain O] (toBase : Y_O ⟶ Spec (.of O))
    [LocallyOfFiniteType toBase] (ιO : O →+* ℂ) (hιO : Function.Injective ιO) :
    let Y_C := pullback toBase (Spec.map (CommRingCat.ofHom ιO))
    IsNormalScheme Y_C ∧ IsLocallyNoetherian Y_C := by
  let K := FractionRing O
  let algK : Algebra K ℂ := (IsFractionRing.lift hιO).toAlgebra
  have hchar : CharZero K := ⟨fun a b hab ↦ by
    have h1 : ιO (a : O) = ιO (b : O) := by
      have hlift : (IsFractionRing.lift hιO) (a : K) = (IsFractionRing.lift hιO) (b : K) :=
        congrArg (IsFractionRing.lift hιO) hab
      simpa only [← map_natCast (algebraMap O K), IsFractionRing.lift_algebraMap] using hlift
    exact Nat.cast_injective (R := ℂ) (by simpa only [map_natCast] using h1)⟩
  have hperf : PerfectField K := @PerfectField.ofCharZero K _ hchar
  have hnormK : IsNormalScheme (pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :=
    isNormalScheme_pullback_fractionRing toBase
  obtain ⟨e, _, _⟩ := isIso_pullback_fst_comp_complex toBase ιO hιO
  have hnorm_pb : IsNormalScheme (pullback (pullback.snd toBase
      (Spec.map (CommRingCat.ofHom (algebraMap O K))))
      (Spec.map (CommRingCat.ofHom (IsFractionRing.lift hιO)))) :=
    @isNormalScheme_pullback_of_isTranscendentalSeparable _ K ℂ _ _ algK inferInstance _ hnormK
  have hnorm : IsNormalScheme (pullback toBase (Spec.map (CommRingCat.ofHom ιO))) :=
    @IsNormalScheme.of_isOpenImmersion _ _ e.hom inferInstance hnorm_pb
  have hlft : LocallyOfFiniteType (pullback.snd toBase (Spec.map (CommRingCat.ofHom ιO))) :=
    inferInstance
  have hnoeth : IsLocallyNoetherian (pullback toBase (Spec.map (CommRingCat.ofHom ιO))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd toBase (Spec.map (CommRingCat.ofHom ιO)))
  exact ⟨hnorm, hnoeth⟩

/-- The canonical projection `Y_O ×_{Spec O} Spec ℂ ⟶ Y_O` is flat when `O ↪ ℂ` is injective,
hence generalizing and non-decreasing on point coheights. -/
theorem flat_pullback_fst_complex {Y_O : Scheme.{0}} {O : Type} [CommRing O] [IsDomain O]
    (toBase : Y_O ⟶ Spec (.of O)) (ιO : O →+* ℂ) (hιO : Function.Injective ιO) :
    Flat (pullback.fst toBase (Spec.map (CommRingCat.ofHom ιO))) := by
  let K := FractionRing O
  let φK : K →+* ℂ := IsFractionRing.lift hιO
  let fK : Spec (.of K) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let fC : Spec (.of ℂ) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom φK)
  have hfK : Flat fK := by
    rw [Flat.SpecMap_iff]
    change RingHom.Flat (algebraMap O K)
    rw [RingHom.Flat, toAlgebra_algebraMap]
    exact inferInstance
  have hfC : Flat fC := by
    rw [Flat.SpecMap_iff]
    exact RingHom.Flat.of_isField (Field.toIsField K) φK
  have hp1 : Flat (pullback.fst toBase fK) := inferInstance
  have hp2 : Flat (pullback.fst (pullback.snd toBase fK) fC) := inferInstance
  obtain ⟨e, he_fst, _⟩ := isIso_pullback_fst_comp_complex toBase ιO hιO
  rw [← he_fst]
  exact inferInstance

/-- Boundary codimension `≥ 2` is preserved under complex base change `Y_O ×_{Spec O} Spec ℂ`. -/
theorem two_le_coheight_complexBaseChange {Y_O : Scheme.{0}} {O : Type} [CommRing O] [IsDomain O]
    (toBase : Y_O ⟶ Spec (.of O)) (ιO : O →+* ℂ) (hιO : Function.Injective ιO) (U_O : Y_O.Opens)
    (hcodim : ∀ y ∉ U_O, 2 ≤ Order.coheight y) :
    let p := pullback.fst toBase (Spec.map (CommRingCat.ofHom ιO))
    ∀ x ∉ p ⁻¹ᵁ U_O, 2 ≤ Order.coheight x := by
  intro p x hx
  have hp_flat : Flat p := flat_pullback_fst_complex toBase ιO hιO
  have hp_gen : GeneralizingMap p := Flat.generalizingMap p
  have hle : Order.coheight (p x) ≤ Order.coheight x :=
    hp_gen.coheight_apply_le_coheight p.continuous x
  exact (hcodim (p x) hx).trans hle

end NormalFlatBaseChange

section OpenAndCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Complex base change `Y_ℂ` of a normal proper integral `O`-compactification `Y_O` containing
`X.U_ab`, together with its open locus `U_ℂ ≅ rmBaseChangeOpen X`. -/
structure RMMinCompactBaseChange (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (Y_O : Scheme.{0}) (toBase : Y_O ⟶ Spec (.of O))
    (j_ab : X.U_ab.toScheme ⟶ Y_O) [IsOpenImmersion j_ab] : Prop where
  hj_comp : j_ab ≫ toBase = X.U_ab.ι ≫ C.scheme.hom

variable {X : RMConcreteFamily P he hn hr hr1 i ιO C} {Y_O : Scheme.{0}}
  {toBase : Y_O ⟶ Spec (.of O)} {j_ab : X.U_ab.toScheme ⟶ Y_O} [IsOpenImmersion j_ab]

/-- Ambient `ℂ`-scheme `Y_O ×_{Spec O} Spec ℂ`. -/
def RMMinCompactBaseChange.Y (_B : RMMinCompactBaseChange X Y_O toBase j_ab) : Scheme.{0} :=
  pullback toBase (Spec.map (CommRingCat.ofHom ιO))

/-- Structure morphism `B.Y ⟶ Spec (.of ℂ)`. -/
def RMMinCompactBaseChange.sY (B : RMMinCompactBaseChange X Y_O toBase j_ab) :
    B.Y ⟶ Spec (.of ℂ) :=
  pullback.snd toBase (Spec.map (CommRingCat.ofHom ιO))

/-- Projection `B.Y ⟶ Y_O`. -/
def RMMinCompactBaseChange.projO (B : RMMinCompactBaseChange X Y_O toBase j_ab) : B.Y ⟶ Y_O :=
  pullback.fst toBase (Spec.map (CommRingCat.ofHom ιO))

/-- Induced open immersion `rmBaseChangeOpen X ⟶ B.Y` over `Spec (.of ℂ)`. -/
def RMMinCompactBaseChange.jℂ (B : RMMinCompactBaseChange X Y_O toBase j_ab) :
    rmBaseChangeOpen X ⟶ B.Y :=
  pullback.map (X.U_ab.ι ≫ C.scheme.hom) (Spec.map (CommRingCat.ofHom ιO))
    toBase (Spec.map (CommRingCat.ofHom ιO)) j_ab (𝟙 _) (𝟙 _)
    (by simp [B.hj_comp]) (by simp)

omit [IsDomain O] in
lemma RMMinCompactBaseChange.jℂ_isPullback (B : RMMinCompactBaseChange X Y_O toBase j_ab) :
    IsPullback B.jℂ (rmBaseChangeOpenProj X) B.projO j_ab := by
  have hcomm : B.jℂ ≫ B.projO = rmBaseChangeOpenProj X ≫ j_ab := by
    dsimp [jℂ, projO, rmBaseChangeOpenProj]; exact pullback.lift_fst _ _ _
  have hcomp_sY : B.jℂ ≫ B.sY = rmBaseChangeOpenOver X := by
    dsimp [jℂ, sY, rmBaseChangeOpenOver]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  refine IsPullback.of_right ?_ hcomm
    (IsPullback.of_hasPullback toBase (Spec.map (CommRingCat.ofHom ιO))).flip
  have houter := IsPullback.of_hasPullback (X.U_ab.ι ≫ C.scheme.hom)
    (Spec.map (CommRingCat.ofHom ιO))
  change IsPullback (B.jℂ ≫ B.sY) (rmBaseChangeOpenProj X)
    (Spec.map (CommRingCat.ofHom ιO)) (j_ab ≫ toBase)
  rw [hcomp_sY, B.hj_comp]
  exact houter.flip

instance RMMinCompactBaseChange.instOpenImmersionJℂ
    (B : RMMinCompactBaseChange X Y_O toBase j_ab) : IsOpenImmersion B.jℂ :=
  MorphismProperty.of_isPullback B.jℂ_isPullback.flip ‹IsOpenImmersion j_ab›

/-- Open abelian locus `U_ℂ = B.jℂ.opensRange ⊆ B.Y`. -/
def RMMinCompactBaseChange.U (B : RMMinCompactBaseChange X Y_O toBase j_ab) : B.Y.Opens :=
  B.jℂ.opensRange

omit [IsDomain O] in
lemma RMMinCompactBaseChange.U_eq_preimage (B : RMMinCompactBaseChange X Y_O toBase j_ab) :
    B.U = B.projO ⁻¹ᵁ j_ab.opensRange := by
  ext x
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hx ↦ ?_⟩
  · subst hu; refine ⟨rmBaseChangeOpenProj X u, ?_⟩
    exact (congrArg (fun m : rmBaseChangeOpen X ⟶ Y_O ↦ m u)
      B.jℂ_isPullback.w).symm
  · let kx := B.Y.fromSpecResidueField x
    have hrange : Set.range (kx ≫ B.projO) ⊆ Set.range j_ab := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Hom.comp_apply,
        show p = IsLocalRing.closedPoint (B.Y.residueField x) from Subsingleton.elim _ _]
      erw [Scheme.fromSpecResidueField_apply]
      exact hx
    let u_pt := IsOpenImmersion.lift j_ab (kx ≫ B.projO) hrange
    let m : Spec (B.Y.residueField x) ⟶ rmBaseChangeOpen X :=
      B.jℂ_isPullback.lift kx u_pt (by simp [u_pt, IsOpenImmersion.lift_fac])
    have hm : m ≫ B.jℂ = kx := B.jℂ_isPullback.lift_fst _ _ _
    refine ⟨m (IsLocalRing.closedPoint (B.Y.residueField x)), ?_⟩
    have hpt := congrArg (fun f : Spec (B.Y.residueField x) ⟶ B.Y ↦
      f (IsLocalRing.closedPoint (B.Y.residueField x))) hm
    change B.jℂ (m (IsLocalRing.closedPoint _)) = kx (IsLocalRing.closedPoint _) at hpt
    erw [Scheme.fromSpecResidueField_apply] at hpt
    exact hpt

/-- Canonical isomorphism `rmBaseChangeOpen X ≅ B.U.toScheme` over `Spec (.of ℂ)`. -/
def RMMinCompactBaseChange.isoU (B : RMMinCompactBaseChange X Y_O toBase j_ab) :
    rmBaseChangeOpen X ≅ B.U.toScheme :=
  IsOpenImmersion.isoOfRangeEq B.jℂ B.U.ι (by rw [Scheme.Opens.range_ι]; rfl)

omit [IsDomain O] in
@[simp]
lemma RMMinCompactBaseChange.isoU_hom_ι (B : RMMinCompactBaseChange X Y_O toBase j_ab) :
    B.isoU.hom ≫ B.U.ι = B.jℂ :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Half-space `Spec ℂ`-points `ℍ^F → B.U(ℂ)` pushed forward from `rmBaseChangeEta X`. -/
def RMMinCompactBaseChange.ηU (B : RMMinCompactBaseChange X Y_O toBase j_ab)
    (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ B.U.toScheme :=
  rmBaseChangeEta X τ ≫ B.isoU.hom

omit [IsDomain O] in
lemma RMMinCompactBaseChange.ηU_over (B : RMMinCompactBaseChange X Y_O toBase j_ab)
    (τ : HilbertHalfSpace F) : (B.ηU τ ≫ B.U.ι) ≫ B.sY = 𝟙 (Spec (.of ℂ)) := by
  rw [ηU, Category.assoc, Category.assoc, reassoc_of% B.isoU_hom_ι]
  have hj : B.jℂ ≫ B.sY = rmBaseChangeOpenOver X := by
    dsimp [jℂ, sY, rmBaseChangeOpenOver]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rw [hj, rmBaseChangeEta_over]

omit [IsDomain O] in
lemma RMMinCompactBaseChange.U_nonempty (B : RMMinCompactBaseChange X Y_O toBase j_ab) :
    (B.U : Set B.Y).Nonempty :=
  ⟨(B.ηU X.τ₀ ≫ B.U.ι) (IsLocalRing.closedPoint ℂ),
    (B.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)).2⟩

omit [IsDomain O] in
/-- Holomorphicity of regular sections on any open `W ⊆ B.Y` along `τ ↦ B.ηU τ ≫ B.U.ι`. -/
theorem RMMinCompactBaseChange.holomorphicAt_η (B : RMMinCompactBaseChange X Y_O toBase j_ab)
    (W : B.Y.Opens) (r_sec : Γ(B.Y, W)) (τ₀ : HilbertHalfSpace F)
    (hW : LandsIn (B.ηU τ₀ ≫ B.U.ι) W) :
    (∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
        LandsIn (B.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ B.U.ι) W) ∧
      AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦
        ofSection r_sec (.of ℂ) (B.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ B.U.ι))
        (fun w ↦ (τ₀ w : ℂ)) := by
  let W_base : (rmBaseChangeOpen X).Opens := B.jℂ ⁻¹ᵁ W
  let r_base : Γ(rmBaseChangeOpen X, W_base) := B.jℂ.app W r_sec
  have hW_base : LandsIn (rmBaseChangeEta X τ₀) W_base := by
    intro p hp
    have hcomp : B.jℂ (rmBaseChangeEta X τ₀ p) = (B.ηU τ₀ ≫ B.U.ι) p := by
      rw [ηU, Category.assoc, B.isoU_hom_ι]; rfl
    change B.jℂ (rmBaseChangeEta X τ₀ p) ∈ W
    rw [hcomp]
    exact hW hp
  obtain ⟨hnear, han⟩ := holomorphicAt_rmBaseChangeEta X W_base r_base τ₀ hW_base
  refine ⟨hnear.mono fun z hz p hp ↦ ?_, han.congr (hnear.mono fun z hz ↦ ?_)⟩
  · have hcomp : B.jℂ (rmBaseChangeEta X (fun w ↦ UpperHalfPlane.ofComplex (z w)) p) =
        (B.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ B.U.ι) p := by
      rw [ηU, Category.assoc, B.isoU_hom_ι]; rfl
    change (B.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ B.U.ι) p ∈ W
    rw [← hcomp]; exact hz hp
  · have heq : rmBaseChangeEta X (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ B.jℂ =
        B.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ B.U.ι := by
      rw [ηU, Category.assoc, B.isoU_hom_ι]
    dsimp only; rw [← heq]
    have hle := (ofSection_appLE B.jℂ (le_rfl : W_base ≤ B.jℂ ⁻¹ᵁ W) r_sec hz).symm
    rwa [← Scheme.Hom.app_eq_appLE] at hle

/-- Canonical affine trivializing open cover `V` of `U` for any invertible sheaf `ℒ` on `Y`. -/
def affineTrivCoverOfOpens {Y : Scheme.{0}} (U : Y.Opens) (ℒ : InvertibleSheaf Y) :
    Σ (ι : Type) (V : ι → Y.Opens),
      { _h : (∀ i, IsAffineOpen (V i)) ∧ (∀ i, V i ≤ U) ∧ (⨆ i, V i = U) //
        ∀ i, Nonempty (_root_.SheafOfModules.free (R := Y.ringCatSheaf.over (V i)) PUnit ≅
          ℒ.obj.over (V i)) } := by
  let P (V : Y.Opens) : Prop :=
    IsAffineOpen V ∧ V ≤ U ∧
      Nonempty (_root_.SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ ℒ.obj.over V)
  let ι := {V : Y.Opens // P V}
  refine ⟨ι, Subtype.val, ⟨fun i ↦ i.2.1, fun i ↦ i.2.2.1, ?_⟩, fun i ↦ i.2.2.2⟩
  refine le_antisymm (iSup_le fun i ↦ i.2.2.1) fun x hx ↦ ?_
  obtain ⟨W₀, e₀, hxW₀⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj x
  obtain ⟨V₀, hV₀_aff, hxV₀, hV₀_le⟩ :=
    exists_isAffineOpen_mem_and_subset (U := U ⊓ W₀) ⟨hx, hxW₀⟩
  let eV : _root_.SheafOfModules.free (R := Y.ringCatSheaf.over V₀) PUnit ≅ ℒ.obj.over V₀ :=
    (TauCeti.SheafOfModules.overMapFreePUnitIso (R := Y.ringCatSheaf)
      (homOfLE (hV₀_le.trans inf_le_right))).symm ≪≫
    (_root_.SheafOfModules.overMap Y.ringCatSheaf
      (homOfLE (hV₀_le.trans inf_le_right))).mapIso e₀ ≪≫
    (_root_.SheafOfModules.overFunctorMap Y.ringCatSheaf
      (homOfLE (hV₀_le.trans inf_le_right))).app ℒ.obj
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V₀, hV₀_aff, hV₀_le.trans inf_le_left, ⟨eV⟩⟩, hxV₀⟩

/-- Dense trivializing open `U₀` for `ℒ` on an integral scheme `Y` containing nonempty `U`. -/
def denseTrivOpenOfNonempty {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (U : Y.Opens)
    (hU : (U : Set Y).Nonempty) (ℒ : InvertibleSheaf Y) :
    Σ (U₀ : Y.Opens),
      { _h : Dense (U₀ : Set Y) //
        Nonempty (_root_.SheafOfModules.free
          (R := Y.ringCatSheaf.over U₀) PUnit ≅ ℒ.obj.over U₀) } :=
  let ex := Scheme.Modules.exists_mem_trivialization ℒ.obj hU.some
  let U₀ := ex.choose
  let spec := ex.choose_spec
  ⟨U₀, ⟨U₀.isOpen.dense ⟨hU.some, spec.choose_spec⟩, ⟨spec.choose⟩⟩⟩

/-- Boundary codimension `≥ 2` outside `B.U` on `B.Y` inherited from `Y_O`. -/
theorem RMMinCompactBaseChange.two_le_coheight (B : RMMinCompactBaseChange X Y_O toBase j_ab)
    (hιO : Function.Injective ιO)
    (hcodim : ∀ y ∉ j_ab.opensRange, 2 ≤ Order.coheight y) :
    ∀ x ∉ B.U, 2 ≤ Order.coheight x := by
  rw [B.U_eq_preimage]
  exact two_le_coheight_complexBaseChange toBase ιO hιO j_ab.opensRange hcodim

end OpenAndCover

section AugSpecialization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- Complex base change of the augmented normal minimal compactification `rmMinCompactAug X C_aug`
equipped with `RMAugA5Package` (`j_ab : X.U_ab ⟶ rmMinCompactAug X C_aug`, `ω_Y`). -/
theorem rmAugMinCompactBaseChange (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    {ω_U : InvertibleSheaf (rmMinCompactAugOpen X C_aug).toScheme} {m a : ℕ}
    (pkg : RMAugA5Package X C_aug ω_U m a) :
    RMMinCompactBaseChange X (rmMinCompactAug X C_aug) (rmMinCompactAugBase X C_aug) pkg.j_ab where
  hj_comp := by
    rw [rmMinCompactAugBase, ← Category.assoc, pkg.hj_ab_comp, ← Over.w (C0.proj ()),
      ← Category.assoc, rmAugNullMapToC0_comp_proj]
    exact rmAugNullMap_snd X

end AugSpecialization

end Lib.HilbertModularForms.Geometry.Engine
