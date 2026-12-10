module

public import Lib.AlgebraicGeometry.Degeneration.FormalTorusLift
public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicLaurent
import Mathlib.Tactic.Lemma

/-!
# Formal Torus Lift Transition Compatibility and Nilpotent Surjectivity

Establishes compatibility of the formal torus lift tower `U_n ⟶ 𝒜` with the localized coordinate
ring maps `Spec (Localization.Away (unitTorusIntToTrunc hϖ n h)) ⟶ U_n`, and shows that basic
open containment at level `0` propagates to every thickening level `n`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers

/-- Iterated truncation quotient `V / (ϖ^{n+1}) →+* V / (ϖ)` down to level `0`. -/
def truncToZero {V : Type} [CommRing V] (ϖ : V) : (n : ℕ) → TruncRing ϖ n →+* TruncRing ϖ 0
  | 0 => RingHom.id _
  | n + 1 => (truncToZero ϖ n).comp (truncFactor ϖ n)

lemma truncToZero_comp_mk {V : Type} [CommRing V] (ϖ : V) :
    ∀ n (v : V), truncToZero ϖ n (Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) v) =
      Ideal.Quotient.mk (Ideal.span ({ϖ ^ 1} : Set V)) v
  | 0, _ => rfl
  | n + 1, v => by
    change truncToZero ϖ n ((truncFactor ϖ n) (Ideal.Quotient.mk _ v)) = _
    rw [show (truncFactor ϖ n) (Ideal.Quotient.mk _ v) =
      Ideal.Quotient.mk (Ideal.span ({ϖ ^ (n + 1)} : Set V)) v
      from DFunLike.congr_fun (truncFactor_comp_mk ϖ n) v]
    exact truncToZero_comp_mk ϖ n v

lemma truncToZero_surjective {V : Type} [CommRing V] (ϖ : V) (n : ℕ) :
    Function.Surjective (truncToZero ϖ n) := by
  intro y
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ v, truncToZero_comp_mk ϖ n v⟩

lemma isNilpotent_of_truncToZero_eq_zero {V : Type} [CommRing V] (ϖ : V) (n : ℕ)
    {x : TruncRing ϖ n} (hx : truncToZero ϖ n x = 0) : IsNilpotent x := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncToZero_comp_mk, Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  refine ⟨n + 1, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨r ^ (n + 1), by ring⟩

lemma monoidAlgebra_truncToZero_surjective {V : Type} [CommRing V] (ϖ : V) (g n : ℕ) :
    Function.Surjective
      (MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncToZero ϖ n)) := by
  classical
  intro p
  let eqv : MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ)) ≃ₗ[TruncRing ϖ n]
      (Multiplicative (Fin g →₀ ℤ) →₀ TruncRing ϖ n) :=
    MonoidAlgebra.coeffLinearEquiv (TruncRing ϖ n)
  let f : Multiplicative (Fin g →₀ ℤ) →₀ TruncRing ϖ n :=
    (MonoidAlgebra.coeffLinearEquiv (TruncRing ϖ 0) p).mapRange
      (fun c ↦ if c = 0 then 0 else Classical.choose (truncToZero_surjective ϖ n c)) (by simp)
  refine ⟨eqv.symm f, ?_⟩
  ext m
  rw [MonoidAlgebra.coeff_mapRingHom]
  change truncToZero ϖ n (if p.coeff m = 0 then 0 else Classical.choose (truncToZero_surjective ϖ n (p.coeff m))) = p.coeff m
  split_ifs with hm
  · rw [map_zero]; exact hm.symm
  · exact Classical.choose_spec (truncToZero_surjective ϖ n _)

lemma isNilpotent_of_monoidAlgebra_truncToZero_eq_zero {V : Type} [CommRing V] (ϖ : V) (g n : ℕ)
    {x : MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))}
    (hx : MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncToZero ϖ n) x = 0) :
    IsNilpotent x := by
  classical
  let fp := MonoidAlgebra.coeffLinearEquiv (TruncRing ϖ n) x
  have hsum : x = ∑ m ∈ fp.support, MonoidAlgebra.single m (x.coeff m) := by
    ext a
    have hcoe (s : Finset (Multiplicative (Fin g →₀ ℤ)))
        (f : Multiplicative (Fin g →₀ ℤ) → (Multiplicative (Fin g →₀ ℤ) →₀ TruncRing ϖ n)) :
        (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
      induction s using Finset.induction_on <;> simp [*]
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, hcoe, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with ha
    · rfl
    · exact Finsupp.notMem_support_iff.mp ha
  rw [hsum]
  refine Finset.sum_induction (fun m ↦ MonoidAlgebra.single m (x.coeff m)) IsNilpotent
    (fun _ _ ha hb ↦ Commute.isNilpotent_add (Commute.all _ _) ha hb) IsNilpotent.zero fun m _ ↦ ?_
  have hm : truncToZero ϖ n (x.coeff m) = 0 := by
    have := congrArg (fun p : MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ)) ↦ p.coeff m) hx
    simpa [MonoidAlgebra.coeff_mapRingHom] using this
  obtain ⟨k, hk⟩ := isNilpotent_of_truncToZero_eq_zero ϖ n hm
  refine ⟨k, ?_⟩
  rw [MonoidAlgebra.single_pow, hk, MonoidAlgebra.single_zero]

lemma specMap_surjective_of_surjective_nilpotentKer {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hsurj : Function.Surjective φ) (hnil : ∀ r, φ r = 0 → IsNilpotent r) :
    Function.Surjective (Spec.map (CommRingCat.ofHom φ)) := by
  intro p
  have hker : RingHom.ker φ ≤ p.asIdeal := fun r hr ↦ by
    obtain ⟨k, hk⟩ := hnil r hr
    exact p.isPrime.mem_of_pow_mem k (by rw [hk]; exact p.asIdeal.zero_mem)
  let q : Ideal S := Ideal.map φ p.asIdeal
  have hcomap : Ideal.comap φ q = p.asIdeal :=
    le_antisymm (fun r hr ↦ by
      rw [Ideal.mem_comap] at hr
      obtain ⟨t, ht, htr⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp hr
      have hsub : r - t ∈ RingHom.ker φ := by rw [RingHom.mem_ker, map_sub, htr, sub_self]
      simpa using add_mem (hker hsub) ht) Ideal.le_comap_map
  have hq : q.IsPrime := by
    refine ⟨fun htop ↦ p.isPrime.ne_top ?_, fun {a b} hab ↦ ?_⟩
    · rw [← hcomap, htop]; rfl
    · obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      rw [← map_mul] at hab
      have hmem : a' * b' ∈ Ideal.comap φ q := hab
      rw [hcomap] at hmem
      rcases p.isPrime.mem_or_mem hmem with ha | hb
      · exact Or.inl (Ideal.mem_map_of_mem φ ha)
      · exact Or.inr (Ideal.mem_map_of_mem φ hb)
  exact ⟨⟨q, hq⟩, PrimeSpectrum.ext (by
    change Ideal.comap φ q = p.asIdeal
    exact hcomap)⟩

end Helpers

section TorusCover

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
  {E : Type} [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ}
  (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] [Smooth 𝒜.hom]
  (ϖ : V) (hϖ : Irreducible ϖ)
  (j : (TauCeti.SplitTorus.groupScheme (IsLocalRing.ResidueField V) (Fin g)).X ⟶
    (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj 𝒜)
  [IsOpenImmersion j.left] [IsMonHom j]

/-- Canonical morphism `U_n ⟶ 𝒜` from the `n`-th lifted torus open subscheme into `𝒜.left`. -/
def torusOpenLiftInclToA (n : ℕ) : (torusOpenLift 𝒜 ϖ hϖ j n).left ⟶ 𝒜.left :=
  (torusOpenLiftIncl 𝒜 ϖ hϖ j n).left ≫
    Limits.pullback.fst 𝒜.hom (Spec.algebraMap V (TruncRing ϖ n))

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Smooth 𝒜.hom] [GrpObj 𝒜] [IsMonHom j] in
lemma torusOpenLiftInclToA_w (n : ℕ) :
    torusOpenLiftInclToA 𝒜 ϖ hϖ j n ≫ 𝒜.hom =
      (torusOpenLift 𝒜 ϖ hϖ j n).hom ≫ Spec.algebraMap V (TruncRing ϖ n) := by
  dsimp only [torusOpenLiftInclToA]
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ Spec.algebraMap V (TruncRing ϖ n)) (torusOpenLiftIncl 𝒜 ϖ hϖ j n).w

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Smooth 𝒜.hom] in
lemma torusOpenLiftStepMap_comp_inclToA (n : ℕ) :
    torusOpenLiftStepMap 𝒜 ϖ hϖ j n ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j (n + 1) =
      torusOpenLiftInclToA 𝒜 ϖ hϖ j n := by
  dsimp only [torusOpenLiftInclToA]
  rw [← Category.assoc, torusOpenLiftStepMap_comp_incl, Category.assoc, Category.assoc]
  congr 1
  exact Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ 𝒜

/-- Iterated step morphism `U_0 ⟶ U_n`. -/
def torusOpenLiftStep0 : (n : ℕ) →
    (torusOpenLift 𝒜 ϖ hϖ j 0).left ⟶ (torusOpenLift 𝒜 ϖ hϖ j n).left
  | 0 => 𝟙 _
  | n + 1 => torusOpenLiftStep0 n ≫ torusOpenLiftStepMap 𝒜 ϖ hϖ j n

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Smooth 𝒜.hom] in
lemma torusOpenLiftStep0_comp_inclToA :
    ∀ n, torusOpenLiftStep0 𝒜 ϖ hϖ j n ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n =
      torusOpenLiftInclToA 𝒜 ϖ hϖ j 0
  | 0 => Category.id_comp _
  | n + 1 => by
    rw [torusOpenLiftStep0, Category.assoc, torusOpenLiftStepMap_comp_inclToA,
      torusOpenLiftStep0_comp_inclToA]

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] in
lemma torusOpenLiftStep0_appTop_coordRingEquiv :
    ∀ n b, (formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0
      ((torusOpenLiftStep0 𝒜 ϖ hϖ j n).appTop b) =
      MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncToZero ϖ n)
        ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n b)
  | 0, b => by
    change (formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0
      (Scheme.Hom.appTop (𝟙 (torusOpenLift 𝒜 ϖ hϖ j 0).left) b) = _
    rw [Scheme.Hom.id_appTop, truncToZero, MonoidAlgebra.mapRingHom_id]
    rfl
  | n + 1, b => by
    rw [torusOpenLiftStep0, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      torusOpenLiftStep0_appTop_coordRingEquiv n,
      (formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv_compat n b, truncToZero,
      ← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp]

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] in
lemma torusOpenLiftStep0_surjective (n : ℕ) :
    Function.Surjective (torusOpenLiftStep0 𝒜 ϖ hϖ j n) := by
  let s := torusOpenLiftStep0 𝒜 ϖ hϖ j n
  have hs_spec : s = (torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.hom ≫
      Spec.map s.appTop ≫ (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv := by
    have hnat := Scheme.toSpecΓ_naturality s
    simp only [← Scheme.isoSpec_hom] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let e0 : CommRingCat.of (MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ))) ⟶
      Γ((torusOpenLift 𝒜 ϖ hϖ j 0).left, ⊤) :=
    CommRingCat.ofHom ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm.toRingHom
  let en : Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤) ⟶
      CommRingCat.of (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))) :=
    CommRingCat.ofHom ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).toRingHom
  let mid : CommRingCat.of (MonoidAlgebra (TruncRing ϖ n) (Multiplicative (Fin g →₀ ℤ))) ⟶
      CommRingCat.of (MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ))) :=
    CommRingCat.ofHom (MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncToZero ϖ n))
  have hs_ring : s.appTop = en ≫ mid ≫ e0 := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro b
    have this := congrArg ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm
      (torusOpenLiftStep0_appTop_coordRingEquiv 𝒜 ϖ hϖ j n b)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  have hmid : Function.Surjective (Spec.map mid) :=
    specMap_surjective_of_surjective_nilpotentKer _
      (monoidAlgebra_truncToZero_surjective ϖ g n)
      (fun _ hx ↦ isNilpotent_of_monoidAlgebra_truncToZero_eq_zero ϖ g n hx)
  have hiso0 : Function.Surjective (torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.hom :=
    ((torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.schemeIsoToHomeo).surjective
  have hison : Function.Surjective (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv :=
    ((torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.symm.schemeIsoToHomeo).surjective
  have surj_of_inv {A B : CommRingCat} (f : A ⟶ B) (g : B ⟶ A) (hfg : f ≫ g = 𝟙 A) :
      Function.Surjective (Spec.map f) := by
    have hcomp : Spec.map g ≫ Spec.map f = 𝟙 _ := by rw [← Spec.map_comp, hfg, Spec.map_id]
    intro y; exact ⟨Spec.map g y, by rw [← Scheme.Hom.comp_apply, hcomp]; simp⟩
  have he0 : Function.Surjective (Spec.map e0) :=
    surj_of_inv e0 (CommRingCat.ofHom ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).toRingHom)
      (CommRingCat.hom_ext (RingHom.ext fun x ↦ ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).apply_symm_apply x))
  have hen : Function.Surjective (Spec.map en) :=
    surj_of_inv en (CommRingCat.ofHom ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).symm.toRingHom)
      (CommRingCat.hom_ext (RingHom.ext fun x ↦ ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).symm_apply_apply x))
  change Function.Surjective s
  rw [hs_spec, hs_ring, Spec.map_comp, Spec.map_comp]
  exact hison.comp (hen.comp (hmid.comp (he0.comp hiso0)))

/-- Canonical map `Spec (Localization.Away (unitTorusIntToTrunc hϖ n h)) ⟶ U_n`. -/
def torusAwayMap (n : ℕ) (h : UnitTorusInt V E g) :
    Spec (CommRingCat.of (Localization.Away (unitTorusIntToTrunc hϖ n h))) ⟶
      (torusOpenLift 𝒜 ϖ hϖ j n).left :=
  Spec.map (CommRingCat.ofHom ((algebraMap _
    (Localization.Away (unitTorusIntToTrunc hϖ n h))).comp
    ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).toRingHom)) ≫
    (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv

lemma torusAwayMap_compat (n : ℕ) (h : UnitTorusInt V E g) :
    Spec.map (CommRingCat.ofHom (laurentTruncFactor hϖ n h).toRingHom) ≫
      torusAwayMap 𝒜 ϖ hϖ j (n + 1) h =
      torusAwayMap 𝒜 ϖ hϖ j n h ≫ torusOpenLiftStepMap 𝒜 ϖ hϖ j n := by
  dsimp only [torusAwayMap]
  rw [← Category.assoc, ← Spec.map_comp]
  let f₁ : Γ((torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left, ⊤) ⟶
      CommRingCat.of (Localization.Away (unitTorusIntToTrunc hϖ (n + 1) h)) :=
    CommRingCat.ofHom ((algebraMap _ _).comp
      ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv (n + 1)).toRingHom)
  let f₀ : Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤) ⟶
      CommRingCat.of (Localization.Away (unitTorusIntToTrunc hϖ n h)) :=
    CommRingCat.ofHom ((algebraMap _ _).comp
      ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).toRingHom)
  have hring : f₁ ≫ CommRingCat.ofHom (laurentTruncFactor hϖ n h).toRingHom =
      (torusOpenLiftStepMap 𝒜 ϖ hϖ j n).appTop ≫ f₀ := by
    apply CommRingCat.hom_ext; ext b
    change laurentTruncFactor hϖ n h
      (algebraMap _ _ ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv (n + 1) b)) =
      algebraMap _ _ ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n
        ((torusOpenLiftStepMap 𝒜 ϖ hϖ j n).appTop b))
    rw [(formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv_compat n b]
    dsimp [laurentTruncFactor]
    rw [IsLocalization.Away.lift_eq]; rfl
  rw [Category.assoc]
  change Spec.map (f₁ ≫ CommRingCat.ofHom (laurentTruncFactor hϖ n h).toRingHom) ≫ _ =
    Spec.map f₀ ≫ _
  rw [hring, Spec.map_comp, Category.assoc]
  congr 1
  have hnat := Scheme.toSpecΓ_naturality (torusOpenLiftStepMap 𝒜 ϖ hϖ j n)
  simp only [← Scheme.isoSpec_hom] at hnat
  calc Spec.map (torusOpenLiftStepMap 𝒜 ϖ hϖ j n).appTop ≫ (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left.isoSpec.inv
      = (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv ≫
          ((torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.hom ≫ Spec.map (torusOpenLiftStepMap 𝒜 ϖ hϖ j n).appTop) ≫
          (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left.isoSpec.inv := by simp [Category.assoc]
    _ = (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv ≫
          ((torusOpenLiftStepMap 𝒜 ϖ hϖ j n) ≫ (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left.isoSpec.hom) ≫
          (torusOpenLift 𝒜 ϖ hϖ j (n + 1)).left.isoSpec.inv := by rw [← hnat]
    _ = (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.inv ≫ torusOpenLiftStepMap 𝒜 ϖ hϖ j n := by simp [Category.assoc]

private lemma mapRingHom_truncToZero_unitTorusIntToTrunc {ϖ : V} (hϖ : Irreducible ϖ)
    {g : ℕ} (n : ℕ) (h : UnitTorusInt V E g) :
    MonoidAlgebra.mapRingHom (Multiplicative (Fin g →₀ ℤ)) (truncToZero ϖ n)
      (unitTorusIntToTrunc hϖ n h) = unitTorusIntToTrunc hϖ 0 h := by
  induction n with
  | zero => simp [truncToZero]
  | succ k ih =>
    rw [truncToZero, MonoidAlgebra.mapRingHom_comp, RingHom.comp_apply,
      truncFactor_comp_unitTorusIntToTrunc, ih]

lemma range_torusAwayMap_subset_of_zero {h : UnitTorusInt V E g} {W : 𝒜.left.Opens}
    (hW0 : Set.range (torusAwayMap 𝒜 ϖ hϖ j 0 h ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j 0) ⊆ W) (n : ℕ) :
    Set.range (torusAwayMap 𝒜 ϖ hϖ j n h ≫ torusOpenLiftInclToA 𝒜 ϖ hϖ j n) ⊆ W := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Hom.comp_apply]
  obtain ⟨y₀, hy₀⟩ := torusOpenLiftStep0_surjective 𝒜 ϖ hϖ j n (torusAwayMap 𝒜 ϖ hϖ j n h x)
  let φn : Γ((torusOpenLift 𝒜 ϖ hϖ j n).left, ⊤) ⟶
      CommRingCat.of (Localization.Away (unitTorusIntToTrunc hϖ n h)) :=
    CommRingCat.ofHom ((algebraMap _ _).comp
      ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).toRingHom)
  have hcomp : Spec.map φn x =
      (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.hom (torusOpenLiftStep0 𝒜 ϖ hϖ j n y₀) := by
    have this := congrArg (torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.hom hy₀
    dsimp only [torusAwayMap] at this
    rw [← Scheme.Hom.comp_apply (torusOpenLiftStep0 𝒜 ϖ hϖ j n),
      ← Scheme.Hom.comp_apply (Spec.map _ ≫ _), Category.assoc,
      Iso.inv_hom_id, Category.comp_id] at this
    exact this.symm
  have hnonmem : ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).symm
      (unitTorusIntToTrunc hϖ n h) ∉
      ((torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.hom (torusOpenLiftStep0 𝒜 ϖ hϖ j n y₀)).asIdeal := by
    rw [← hcomp]
    intro hm
    have hm' := Ideal.mem_comap.mp hm
    have hunit : IsUnit (φn.hom (((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).symm
        (unitTorusIntToTrunc hϖ n h))) := by
      change IsUnit (algebraMap _ (Localization.Away (unitTorusIntToTrunc hϖ n h))
        (((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n)
          (((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).symm (unitTorusIntToTrunc hϖ n h))))
      rw [AlgEquiv.apply_symm_apply]
      exact IsLocalization.Away.algebraMap_isUnit _
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm' hunit)
  have hnonmem0 : ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm
      (unitTorusIntToTrunc hϖ 0 h) ∉
      ((torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.hom y₀).asIdeal := by
    intro hm0; apply hnonmem
    have hnat := Scheme.toSpecΓ_naturality (torusOpenLiftStep0 𝒜 ϖ hϖ j n)
    have hp0 : ((torusOpenLift 𝒜 ϖ hϖ j n).left.isoSpec.hom (torusOpenLiftStep0 𝒜 ϖ hϖ j n y₀)).asIdeal =
        Ideal.comap (torusOpenLiftStep0 𝒜 ϖ hϖ j n).appTop.hom
          ((torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.hom y₀).asIdeal :=
      congrArg (fun f ↦ (f y₀).asIdeal) hnat
    rw [hp0, Ideal.mem_comap]
    have hcompat : (torusOpenLiftStep0 𝒜 ϖ hϖ j n).appTop
        (((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv n).symm (unitTorusIntToTrunc hϖ n h)) =
        ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm (unitTorusIntToTrunc hϖ 0 h) := by
      apply ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).injective
      rw [torusOpenLiftStep0_appTop_coordRingEquiv, AlgEquiv.apply_symm_apply,
        mapRingHom_truncToZero_unitTorusIntToTrunc, AlgEquiv.apply_symm_apply]
    simpa [hcompat] using hm0
  let q₀ := (torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.hom y₀
  let q₁ : PrimeSpectrum (MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ))) :=
    PrimeSpectrum.comap ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm.toRingHom q₀
  have hq₁ : unitTorusIntToTrunc hϖ 0 h ∉ q₁.asIdeal := by
    change ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm (unitTorusIntToTrunc hϖ 0 h) ∉ q₀.asIdeal
    exact hnonmem0
  obtain ⟨x₀, hx₀⟩ := (PrimeSpectrum.localization_away_comap_range
    (Localization.Away (unitTorusIntToTrunc hϖ 0 h)) (unitTorusIntToTrunc hϖ 0 h)).ge hq₁
  let x₀' : Spec (CommRingCat.of (Localization.Away (unitTorusIntToTrunc hϖ 0 h))) := x₀
  have hx₀' : torusAwayMap 𝒜 ϖ hϖ j 0 h x₀' = y₀ := by
    have hspec : Spec.map (CommRingCat.ofHom
        ((algebraMap _ (Localization.Away (unitTorusIntToTrunc hϖ 0 h))).comp
          ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).toRingHom)) x₀' = q₀ := by
      apply PrimeSpectrum.ext
      ext a
      change a ∈ Ideal.comap ((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).toRingHom
        (Ideal.comap (algebraMap _ _) x₀.asIdeal) ↔ a ∈ q₀.asIdeal
      have hx0_ideal : Ideal.comap (algebraMap _ _) x₀.asIdeal = q₁.asIdeal :=
        congrArg PrimeSpectrum.asIdeal hx₀
      rw [hx0_ideal]
      change (((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0).symm
        (((formalTorusLift 𝒜 ϖ hϖ j).coordRingEquiv 0) a)) ∈ q₀.asIdeal ↔ a ∈ q₀.asIdeal
      rw [AlgEquiv.symm_apply_apply]
    have hinv := congrArg (torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.inv hspec
    rw [← Scheme.Hom.comp_apply] at hinv
    change torusAwayMap 𝒜 ϖ hϖ j 0 h x₀' =
      ((torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.hom ≫
        (torusOpenLift 𝒜 ϖ hϖ j 0).left.isoSpec.inv) y₀ at hinv
    rw [Iso.hom_inv_id] at hinv
    exact hinv
  rw [← hy₀, ← hx₀', ← Scheme.Hom.comp_apply, torusOpenLiftStep0_comp_inclToA]
  exact hW0 ⟨x₀', rfl⟩

end TorusCover

end Lib.AlgebraicGeometry.Degeneration
