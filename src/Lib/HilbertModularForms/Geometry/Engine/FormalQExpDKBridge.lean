module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
import Mathlib.Tactic.TypeStar

/-!
# Formal `q`-Series Rings `FormalRingQ0` ↔ Dasgupta–Kakde `QExpansion F A` Bridge

Constructs the canonical `A`-linear map `formalTupleToQExp` from component tuples of formal
`q`-series `∏_{c ∈ Cl⁺(F)} FormalQSeries F (P.t c) A` to `QExpansion F A`, and proves base-change
compatibility, unit identity (`(1, …, 1) ↦ (0, fun _ ↦ 1)`), Cauchy product compatibility with
`QExpansion.mul P`, injectivity on `U⁺`-invariant tuples, and the `FormalModuleQk` constant-term
splitting.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The chosen totally positive generator `posGenerator P 𝔪` packaged in `PosSupport (P.t λ_𝔪)`. -/
def posGeneratorSupport (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) :
    PosSupport (P.t (posGeneratorClass 𝔪)) :=
  ⟨posGenerator P 𝔪,
    by
      have hspec := (posGenerator_spec P 𝔪).2
      have hle : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) *
          (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) ≤
          (P.t (posGeneratorClass 𝔪) : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa using mul_le_mul_of_nonneg_right
          (FractionalIdeal.coeIdeal_le_one (I := 𝔪.1)) zero_le
      exact hle (hspec ▸ FractionalIdeal.mem_spanSingleton_self _ _),
    Or.inr (posGenerator_spec P 𝔪).1⟩

private theorem formalQSeries_constHom_mul_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {A : Type*} [CommRing A] (a : A) (f : FormalQSeries F M A) (ν : PosSupport M) :
    (FormalQSeries.constHom a * f).coeff ν = a * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then a else 0) * f.coeff p.2 = a * f.coeff ν
  have hmem : (PosSupport.zero M, ν) ∈ posPairs M ν :=
    FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · simp
  · rintro ⟨x, y⟩ hxy hne
    by_cases hx : x = PosSupport.zero M
    · exfalso
      apply hne
      have hsum : x.1 + y.1 = ν.1 := FormalQSeries.mem_posPairs.mp hxy
      rw [hx] at hsum
      exact Prod.ext hx (Subtype.ext (by simpa [PosSupport.zero] using hsum))
    · simp [hx]
  · intro hnot; exact (hnot hmem).elim

/-- Canonical `A`-linear projection from a `Cl⁺(F)`-tuple of formal `q`-series to DK's
`QExpansion F A`. -/
def formalTupleToQExp (P : PolarizationData F) (A : Type*) [CommRing A] :
    (∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) A) →ₗ[A] QExpansion F A where
  toFun f :=
    (fun 𝔪 ↦ (f (posGeneratorClass 𝔪)).coeff (posGeneratorSupport P 𝔪),
     fun c ↦ FormalQSeries.constCoeffHom (f c))
  map_add' _ _ := rfl
  map_smul' a f := by
    ext 𝔪
    · exact formalQSeries_constHom_mul_coeff a (f (posGeneratorClass 𝔪)) (posGeneratorSupport P 𝔪)
    · exact formalQSeries_constHom_mul_coeff a (f 𝔪) (PosSupport.zero (P.t 𝔪))

/-- Canonical `R`-algebra structure on `FormalRingQ0 M U hU R` via `constHom`. -/
instance instAlgebraFormalRingQ0 (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (R : Type*) [CommRing R] :
    Algebra R (FormalRingQ0 M U hU R) :=
  RingHom.toAlgebra
    { toFun := fun r ↦ ⟨FormalQSeries.constHom r, constHom_mem_formalRingQ0 M U hU r⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }

instance instIsScalarTowerFormalRingQ0 (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (R : Type*) [CommRing R] :
    IsScalarTower R (FormalRingQ0 M U hU R) (FormalQSeries F M R) where
  smul_assoc r c f := mul_assoc (FormalQSeries.constHom r) c.1 f

private theorem isTotallyPositive_ne_zero {x : F} (hx : NumberField.IsTotallyPositive x) :
    x ≠ 0 := fun h ↦ by
  have h1 := NumberField.isTotallyPositive_iff.mp hx (Classical.arbitrary _) (IsTotallyReal.isReal _)
  simp [h] at h1

private theorem coeff_eq_coeff_of_eq (P : PolarizationData F) {A : Type*} [CommRing A]
    {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    (f : ∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) A)
    (ν₁ : PosSupport (P.t c₁)) (ν₂ : PosSupport (P.t c₂)) (hν : ν₁.1 = ν₂.1) :
    (f c₁).coeff ν₁ = (f c₂).coeff ν₂ := by
  subst hc
  exact congrArg (f _).coeff (Subtype.ext hν)

private theorem posElem_coeff_eq_qExp (P : PolarizationData F) {A : Type*} [CommRing A]
    {f : ∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) A}
    (hf : ∀ c, f c ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl A)
    (c : NarrowClassGroup F) (ν : PosSupport (P.t c)) (hνpos : NumberField.IsTotallyPositive ν.1) :
    (f c).coeff ν = (formalTupleToQExp P A f).coeff (idealOfPosElem P c ν.1) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hν0 : ν.1 ≠ 0 := isTotallyPositive_ne_zero hνpos
  set 𝔪 := idealOfPosElem P c ν.1
  have hspec := idealOfPosElem_spec P c ν.2.1 hν0
  have hc : posGeneratorClass 𝔪 = c := by
    have hmk : NarrowClassGroup.mk0 𝔪 = c⁻¹ := by
      rw [← NarrowClassGroup.mk_mk0]
      have hunit : FractionalIdeal.mk0 F 𝔪 =
          toPrincipalIdeal (𝓞 F) F (Units.mk0 ν.1 hν0) * (P.t c)⁻¹ :=
        Units.ext (by simpa [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal] using hspec)
      rw [hunit, map_mul, map_inv, P.mk_t, ← NarrowClassGroup.mkPrincipal_apply,
        NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hνpos, one_mul]
    simp [posGeneratorClass, hmk]
  have hgen := posGenerator_spec P 𝔪
  have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ ν.1 =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (posGenerator P 𝔪) := by
    rw [hgen.2, hc, hspec, mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, mul_one]
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp
  have hu' : ((u : 𝓞 F) : F) * ν.1 = posGenerator P 𝔪 := by
    simpa [Units.smul_def, Algebra.smul_def] using hu
  have hupos : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
    rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]
    intro w hw
    have h2 := NumberField.isTotallyPositive_iff.mp hgen.1 w hw
    rw [← hu', map_mul] at h2
    exact pos_of_mul_pos_left h2 (NumberField.isTotallyPositive_iff.mp hνpos w hw).le
  have hinv := hf c ⟨u⁻¹, inv_mem hupos⟩
  have hcoeff_inv : (f c).coeff (PosSupport.smulUnit u hupos ν) = (f c).coeff ν := by
    have h1 := congrArg (fun s : FormalQSeries F (P.t c) A ↦ s.coeff ν) hinv
    change (f c).coeff (PosSupport.smulUnit (u⁻¹)⁻¹ (inv_mem (inv_mem hupos)) ν) =
      (f c).coeff ν at h1
    rwa [show PosSupport.smulUnit (u⁻¹)⁻¹ (inv_mem (inv_mem hupos)) ν =
      PosSupport.smulUnit u hupos ν from Subtype.ext (by simp [PosSupport.smulUnit])] at h1
  rw [← hcoeff_inv]
  exact coeff_eq_coeff_of_eq P hc.symm f (PosSupport.smulUnit u hupos ν)
    (posGeneratorSupport P 𝔪) hu'

theorem formalTupleToQExp_map (P : PolarizationData F) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : ∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) A) :
    formalTupleToQExp P B (fun c ↦ TateCuspData.mapFormalQSeries φ (f c)) =
      QExpansion.map φ (formalTupleToQExp P A f) := rfl

theorem formalTupleToQExp_one (P : PolarizationData F) (A : Type*) [CommRing A] :
    formalTupleToQExp P A (fun _ ↦ 1) = (0, fun _ ↦ 1) := by
  classical
  refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ map_one _)
  have hne : posGeneratorSupport P 𝔪 ≠ PosSupport.zero (P.t (posGeneratorClass 𝔪)) :=
    fun h ↦ isTotallyPositive_ne_zero (posGenerator_spec P 𝔪).1 (congrArg Subtype.val h)
  change (if posGeneratorSupport P 𝔪 = PosSupport.zero _ then (1 : A) else 0) = 0
  simp [hne]

theorem formalTupleToQExp_mul (P : PolarizationData F) (A : Type*) [CommRing A]
    (f g : ∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) A)
    (hf : ∀ c, f c ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl A)
    (hg : ∀ c, g c ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl A) :
    formalTupleToQExp P A (fun c ↦ f c * g c) =
      QExpansion.mul P (formalTupleToQExp P A f) (formalTupleToQExp P A g) := by
  classical
  refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ map_mul _ _ _)
  set c := posGeneratorClass 𝔪
  set b := posGeneratorSupport P 𝔪
  have hbpos : NumberField.IsTotallyPositive b.1 := (posGenerator_spec P 𝔪).1
  let p₀ : PosSupport (P.t c) × PosSupport (P.t c) := (PosSupport.zero (P.t c), b)
  let p₁ : PosSupport (P.t c) × PosSupport (P.t c) := (b, PosSupport.zero (P.t c))
  let sp (x : {x : F // x ∈ posSplits P 𝔪}) : PosSupport (P.t c) × PosSupport (P.t c) :=
    (⟨x.1, ((Set.Finite.mem_toFinset _).mp x.2).1,
        Or.inr ((Set.Finite.mem_toFinset _).mp x.2).2.1⟩,
     ⟨b.1 - x.1, Submodule.sub_mem _ b.2.1 ((Set.Finite.mem_toFinset _).mp x.2).1,
        Or.inr ((Set.Finite.mem_toFinset _).mp x.2).2.2⟩)
  let S : Finset (PosSupport (P.t c) × PosSupport (P.t c)) :=
    insert p₀ (insert p₁ ((posSplits P 𝔪).attach.image sp))
  have hpairs : posPairs (P.t c) b = S := by
    ext p
    simp only [FormalQSeries.mem_posPairs, S, Finset.mem_insert, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun hp ↦ ?_, ?_⟩
    · rcases p.1.2.2 with hp1 | hp1
      · exact Or.inl (Prod.ext (Subtype.ext hp1) (Subtype.ext (by simpa [hp1] using hp)))
      · rcases p.2.2.2 with hp2 | hp2
        · exact Or.inr (Or.inl (Prod.ext (Subtype.ext (by simpa [hp2] using hp)) (Subtype.ext hp2)))
        · refine Or.inr (Or.inr ⟨p.1.1, (Set.Finite.mem_toFinset _).mpr ⟨p.1.2.1, hp1, ?_⟩, ?_⟩)
          · change NumberField.IsTotallyPositive (b.1 - p.1.1)
            rwa [← hp, add_sub_cancel_left]
          · exact Prod.ext rfl (Subtype.ext (eq_sub_of_add_eq' hp).symm)
    · rintro (rfl | rfl | ⟨x, _, rfl⟩)
      · exact zero_add b.1
      · exact add_zero b.1
      · exact add_sub_cancel x b.1
  have hp₀ : p₀ ∉ insert p₁ ((posSplits P 𝔪).attach.image sp) := by
    simp only [Finset.mem_insert, Finset.mem_image, p₀, p₁, sp, Prod.ext_iff]
    rintro (⟨h, _⟩ | ⟨⟨x, hx⟩, _, h, _⟩)
    · exact isTotallyPositive_ne_zero hbpos (congrArg Subtype.val h).symm
    · exact isTotallyPositive_ne_zero ((Set.Finite.mem_toFinset _).mp hx).2.1
        (by simpa [PosSupport.zero] using congrArg Subtype.val h)
  have hp₁ : p₁ ∉ (posSplits P 𝔪).attach.image sp := by
    simp only [Finset.mem_image, p₁, sp, Prod.ext_iff]
    rintro ⟨⟨x, hx⟩, _, _, h⟩
    exact isTotallyPositive_ne_zero ((Set.Finite.mem_toFinset _).mp hx).2.2
      (by simpa [PosSupport.zero, b, posGeneratorSupport] using congrArg Subtype.val h)
  have hsp_inj : ∀ x ∈ (posSplits P 𝔪).attach, ∀ y ∈ (posSplits P 𝔪).attach,
      sp x = sp y → x = y := fun x _ y _ hxy ↦
    Subtype.ext (congrArg (fun p : PosSupport (P.t c) × PosSupport (P.t c) ↦ p.1.1) hxy)
  change ∑ p ∈ posPairs (P.t c) b, (f c).coeff p.1 * (g c).coeff p.2 = _
  rw [hpairs, Finset.sum_insert hp₀, Finset.sum_insert hp₁, Finset.sum_image hsp_inj]
  have hsum_eq :
      ∑ x ∈ (posSplits P 𝔪).attach, (f c).coeff (sp x).1 * (g c).coeff (sp x).2 =
        ∑ b₁ ∈ posSplits P 𝔪,
          (formalTupleToQExp P A f).coeff (idealOfPosElem P c b₁) *
            (formalTupleToQExp P A g).coeff (idealOfPosElem P c (b.1 - b₁)) := by
    rw [← Finset.sum_attach (posSplits P 𝔪)
      (fun b₁ ↦ (formalTupleToQExp P A f).coeff (idealOfPosElem P c b₁) *
        (formalTupleToQExp P A g).coeff (idealOfPosElem P c (b.1 - b₁)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx := (Set.Finite.mem_toFinset _).mp x.2
    rw [posElem_coeff_eq_qExp P hf c (sp x).1 hx.2.1,
      posElem_coeff_eq_qExp P hg c (sp x).2 hx.2.2]
  rw [hsum_eq, ← add_assoc]
  rfl

theorem formalTupleToQExp_injective_of_unitInvariant (P : PolarizationData F) (A : Type*)
    [CommRing A] {f : ∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) A}
    (hf : ∀ c, f c ∈ FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl A)
    (h0 : formalTupleToQExp P A f = 0) :
    f = 0 := by
  funext c
  ext ν
  rcases ν.2.2 with hν0 | hνpos
  · have hzero : ν = PosSupport.zero (P.t c) := Subtype.ext hν0
    rw [hzero]
    exact congrFun (congrArg QExpansion.const h0) c
  · rw [posElem_coeff_eq_qExp P hf c ν hνpos]
    exact congrFun (congrArg QExpansion.coeff h0) (idealOfPosElem P c ν.1)

theorem formalModuleQk_constEval_has_split (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {ε : U →* ℤˣ} {k : ℤ} (R : Type*) [CommRing R]
    (hadm : ∀ u : U, ((ε u ^ k : ℤˣ) : R) = 1) :
    ∃ s : R →ₗ[R] (FormalModuleQk M U hU ε k R).restrictScalars R,
      (formalQSeriesConstEval M R).comp
        ((FormalModuleQk M U hU ε k R).restrictScalars R).subtype ∘ₗ s = LinearMap.id := by
  refine ⟨{
    toFun := fun r ↦ ⟨FormalQSeries.constHom r, constHom_mem_formalModuleQk M U hU hadm r⟩
    map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
    map_smul' := fun r x ↦ Subtype.ext (map_mul (FormalQSeries.constHom (F := F) (M := M)) r x)
  }, LinearMap.ext fun r ↦ ?_⟩
  exact LinearMap.congr_fun (formalQSeriesConstEval_comp_split M R) r

end Lib.HilbertModularForms.Geometry.Engine
