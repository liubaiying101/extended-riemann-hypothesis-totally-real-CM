module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeOp
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangePair
import Lib.AlgebraicGeometry.Degeneration.ProjectiveCompactGroupExt
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeFiber
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Complex Fiber Torsion Bijection for Polarization-Range Bounds

Helper lemmas pulling back fiber line bundles, lifting torsion translations via the
parallelogram law, and identifying the `D`-torsion of `X.fiber (X.ηU X.τ₀)` with
`(Fin g → ZMod D) × (Fin g → ZMod D)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section PolRangeTorsion

lemma fiberBundle_pull_eq {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' S : Scheme} {b : S' ⟶ S} {t' : S' ⟶ X.U_ab.toScheme} {t : S ⟶ X.U_ab.toScheme} (h : b ≫ t = t') :
    (X.fiberBundle t).pull (X.fiberMap h).left = X.fiberBundle t' := by
  have hleft : (X.fiberMap h).left ≫ (X.toFamily t).left = (X.toFamily t').left :=
    congrArg CommaMorphism.left <| (isGroupBaseChange_counit (O := 𝓞 F) t).pointEquiv.apply_symm_apply
      (Over.homMk (U := (Over.map t).obj ((Over.map b).obj (X.fiber t'))) (V := X.A_U)
        (X.toFamily t').left (by simp [h, Limits.pullback.condition]))
  rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp, hleft]

private lemma rm_fiberBundle_parallelogram {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {R : Type} [CommRing R]
    (t : Spec (CommRingCat.of R) ⟶ X.U_ab.toScheme) :
    (X.fiberBundle t).picClass.ParallelogramLaw := by
  have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  simp [Pic.ParallelogramLaw, ↓ht.atPoint_picClass_pull, X.parallelogram _]

private lemma nsmul_monoid_eq {α : Type*} (M₁ M₂ : AddMonoid α)
    (h0 : @Zero.zero α M₁.toZero = @Zero.zero α M₂.toZero)
    (ha : ∀ x y : α, @HAdd.hAdd α α α (@instHAdd α M₁.toAdd) x y =
      @HAdd.hAdd α α α (@instHAdd α M₂.toAdd) x y) (k : ℕ) (x : α) :
    @HSMul.hSMul ℕ α α (@instHSMul ℕ α (@NSMul.toSMul α M₁.toNSMul)) k x =
      @HSMul.hSMul ℕ α α (@instHSMul ℕ α (@NSMul.toSMul α M₂.toNSMul)) k x := by
  induction k with
  | zero => exact (M₁.nsmul_zero x).trans (h0.trans (M₂.nsmul_zero x).symm)
  | succ k ih =>
    exact (M₁.nsmul_succ k x).trans ((ha _ _).trans
      ((congrFun (congrArg HAdd.hAdd ih) x).trans (M₂.nsmul_succ k x).symm))

lemma exists_translationLift_of_torsion {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {R : Type} [CommRing R] [IsLocalRing R]
    (t : Spec (CommRingCat.of R) ⟶ X.U_ab.toScheme) {m : ℕ}
    (z : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ X.fiber t) (hz : m • z = 0) :
    ∃ Φ : Module.End R ↥(((X.fiberBundle t).pow m).H0 R),
      IsTranslationLift ((X.fiberBundle t).pow m) z Φ := by
  have hpar := rm_fiberBundle_parallelogram X t
  have hpair : ((X.fiberBundle t).pow m).picClass.pairing (toUnit (X.fiber t) ≫ z) (𝟙 (X.fiber t)) = 0 := by
    rw [picClass_pow, hpar.nsmul_pairing_eq_pairing_nsmul]
    have hcomp : (let _ : AddMonObj (X.fiber t) := (pullbackAddObj t).toAddMonObj
        m • (toUnit (X.fiber t) ≫ z) = toUnit (X.fiber t) ≫ (m • z)) := by
      let _ : AddMonObj (X.fiber t) := (pullbackAddObj t).toAddMonObj
      rw [comp_nsmul]
    rw [hcomp, nsmul_monoid_eq _ Hom.addCommGroup.toAddMonoid]
    · rw [hz]; unfold pullbackAddObj; rw [AddMonObj.comp_zero]; simp [Pic.pairing]
    · unfold pullbackAddObj; rfl
    · intro _ _; unfold pullbackAddObj; rfl
  exact exists_isTranslationLift_iff.mpr hpair

def polRangeComplexMap {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver)
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁]
    {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
      (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
    (snf : PolRangeSNFData w) (rep : PolRangeRep w snf) (ι_F₂ : snf.F₂ →+* ℂ)
    (hspec : Spec.map (CommRingCat.ofHom ι_F₂) ≫ arcBaseMapF₁ arc E' snf.F₂ = X.ηU X.τ₀) :
    (Fin (Module.finrank ℚ F) → ZMod snf.D) × (Fin (Module.finrank ℚ F) → ZMod snf.D) →
      (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀)) :=
  fun p ↦ (rmConcreteFamily_fiberMap_isGroupBaseChange X hspec).pullSection
    ((snf.u_F₂ (xRep rep p.1 p.2) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
      𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂)))

lemma zPt_torsion_bijective {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver)
    [IsMonHom eA.hom] {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    [CompleteSpace F₁] [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
      (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
    (snf : PolRangeSNFData w) (rep : PolRangeRep w snf) (ι_F₂ : snf.F₂ →+* ℂ)
    (hspec : Spec.map (CommRingCat.ofHom ι_F₂) ≫ arcBaseMapF₁ arc E' snf.F₂ = X.ηU X.τ₀) :
    (∀ u v, snf.D • (snf.u_F₂ (xRep rep u v) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
      𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂)) = 0) ∧
    Function.Injective (polRangeComplexMap arc eA snf rep ι_F₂ hspec) ∧
    (∀ q : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀),
      snf.D • q = 0 → ∃ p, polRangeComplexMap arc eA snf rep ι_F₂ hspec p = q) := by
  classical
  let g := Module.finrank ℚ F
  have _ : NeZero snf.D := ⟨snf.hD_pos.ne'⟩
  let bF₂ := arcBaseMapF₁ arc E' snf.F₂
  let gbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hspec
  have h_pull_inj : Function.Injective gbc.pullSection := fun p q hpq ↦ by
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    let _ : GrpObj (X.fiber bF₂) := Functor.grpObjObj
    apply fieldBaseChange_pts_injective ι_F₂ (X.fiber bF₂)
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom ι_F₂) ≫ p.left = Spec.map (CommRingCat.ofHom ι_F₂) ≫ q.left
    rw [← gbc.pullSection_comp p, ← gbc.pullSection_comp q, hpq]
  have : IsMonHom (fiberGrpIso arc eA (F₁ := snf.F₂)).hom := isMonHom_fiberGrpIso arc eA
  let zPt (x : Fin g → snf.F₂ˣ) : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ :=
    snf.u_F₂ x ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
  have hz_add (x y : Fin g → snf.F₂ˣ) : zPt x + zPt y = zPt (x * y) := by
    have h := fiber_add_of_isMonHom bF₂ _ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom (𝟙_ _)
      (snf.u_F₂ x) (snf.u_F₂ y)
    rw [← map_mul] at h; exact h
  have hz_one : zPt 1 = 0 :=
    add_left_cancel (by rw [hz_add, one_mul, add_zero] : zPt 1 + zPt 1 = zPt 1 + 0)
  have hz_nsmul (x : Fin g → snf.F₂ˣ) (m : ℕ) : m • zPt x = zPt (x ^ m) := by
    induction m with
    | zero => rw [zero_smul, pow_zero, hz_one]
    | succ k ih => rw [succ_nsmul, pow_succ, ih, hz_add]
  have hz_ker (x : Fin g → snf.F₂ˣ) (hx : x ^ snf.D ∈ snf.u_F₂.ker) : snf.D • zPt x = 0 := by
    rw [hz_nsmul]; dsimp only [zPt]
    have hx1 : snf.u_F₂ (x ^ snf.D) = snf.u_F₂ 1 :=
      (MonoidHom.mem_ker.mp hx).trans snf.u_F₂.map_one.symm
    rw [hx1]; exact hz_one
  have hz_tor_rep (u v : Fin g → ZMod snf.D) : snf.D • zPt (xRep rep u v) = 0 :=
    hz_ker (xRep rep u v) (by rw [xRep_pow, snf.hu_F₂_ker]; exact Subgroup.mem_map_of_mem _ (yRep v).2)
  have hℂ_card : Nat.card {q : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // snf.D • q = 0} =
      snf.D ^ (2 * g) := by
    have hdim : Module.finrank ℂ (RMComplexSpace F) = g := by
      simp only [RMComplexSpace, Module.finrank_pi, g]
      rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
    have hcard_u := (X.u X.τ₀).card_torsion snf.hD_pos.ne'
    rw [hdim, mul_comm g 2] at hcard_u; exact hcard_u
  have hinj : Function.Injective (polRangeComplexMap arc eA snf rep ι_F₂ hspec) := fun p₁ p₂ hp ↦ by
    have hz_eq := h_pull_inj hp
    have hu_eq : snf.u_F₂ (xRep rep p₁.1 p₁.2) = snf.u_F₂ (xRep rep p₂.1 p₂.2) :=
      (cancel_mono (fiberGrpIso arc eA (F₁ := snf.F₂)).hom).1 hz_eq
    have hker_eq : (xRep rep p₁.1 p₁.2)⁻¹ * xRep rep p₂.1 p₂.2 ∈ snf.u_F₂.ker :=
      MonoidHom.mem_ker.mpr <| by
        rw [snf.u_F₂.map_mul, ← hu_eq, ← snf.u_F₂.map_mul, inv_mul_cancel, snf.u_F₂.map_one]
    exact (qRep_bijective rep).1 (Subtype.ext (QuotientGroup.eq.mpr hker_eq))
  refine ⟨hz_tor_rep, hinj, fun q hq ↦ ?_⟩
  let fℂ : (Fin g → ZMod snf.D) × (Fin g → ZMod snf.D) →
      {q : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // snf.D • q = 0} :=
    fun p ↦ ⟨polRangeComplexMap arc eA snf rep ι_F₂ hspec p,
      by change snf.D • gbc.pullSection (zPt (xRep rep p.1 p.2)) = 0; rw [← map_nsmul, hz_tor_rep, map_zero]⟩
  have hfℂ_inj : Function.Injective fℂ := fun _ _ hp ↦ hinj (congrArg Subtype.val hp)
  have : Finite {q : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // snf.D • q = 0} :=
    Nat.finite_of_card_ne_zero (hℂ_card ▸ pow_ne_zero _ snf.hD_pos.ne')
  let _ := Fintype.ofFinite {q : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X.fiber (X.ηU X.τ₀) // snf.D • q = 0}
  have hfℂ_bij : Function.Bijective fℂ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfℂ_inj, by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      ← pow_add, ← two_mul, ← Nat.card_eq_fintype_card, hℂ_card]⟩
  obtain ⟨p, hp⟩ := hfℂ_bij.2 ⟨q, hq⟩
  exact ⟨p, congrArg Subtype.val hp⟩

end PolRangeTorsion
end Lib.HilbertModularForms.Geometry.Engine
