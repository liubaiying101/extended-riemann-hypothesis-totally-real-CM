module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FlatBaseChangeRPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineStalk
public import Mathlib.RingTheory.Henselian
import Lib.HilbertModularForms.Silliman.ConstTerm.LocalTensorFactor
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Stalk Tensor Models Along `Spec (extRing E R) ⟶ Spec E.O'` Over Sections

Combines stalk localization with local factorization over DVRs at any point `y'` of `Y_{R'}`
lying over a section `sec : Spec E.O' ⟶ Y`:

1. `henselianLocalRing_unramifiedPadicExt`: `HenselianLocalRing E.O'`.
2. `isReduced_fractionRing_tensor_extRing`: `IsReduced (FractionRing E.O' ⊗[E.O'] extRing E R)`.
3. `dvr_prime_eq_bot_or_maximalIdeal` & `section_stalk_split`: residue-field surjectivity at both
   the closed (char `p`) and generic (char `0`) points of a section.
4. `exists_pullback_stalk_tensorModel`: finite free `E.O'`-order tensor model at every point `y'`
   of `Y_{R'}` lying over a section of `Y ⟶ Spec E.O'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing

section ExtRingProperties

variable {p : ℕ} [Fact p.Prime]

/-- `E.O'` is a Henselian local ring (finite local algebra over the complete DVR `ℤ_[p]`). -/
theorem henselianLocalRing_unramifiedPadicExt (E : UnramifiedPadicExt p) :
    HenselianLocalRing E.O' := by
  have : HenselianLocalRing ℤ_[p] := TauCeti.IsAdicComplete.henselianLocalRing ℤ_[p]
  exact TauCeti.HenselianLocalRing.of_isIntegral ℤ_[p] E.O'

/-- `algebraMap ℤ_[p] E.O'` is injective (split by the Galois trace retraction `E.πO`). -/
theorem algebraMap_padic_unramifiedPadicExt_injective (E : UnramifiedPadicExt p) :
    Function.Injective (algebraMap ℤ_[p] E.O') := by
  refine Function.LeftInverse.injective (g := E.πO) fun c ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, map_smul, E.hπO_one, smul_eq_mul, mul_one]

/-- The generic fibre `FractionRing E.O' ⊗[E.O'] extRing E R` is reduced. -/
theorem isReduced_fractionRing_tensor_extRing (E : UnramifiedPadicExt p)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] :
    IsReduced (FractionRing E.O' ⊗[E.O'] extRing E R) := by
  let K := FractionRing E.O'
  have hinjO : Function.Injective (algebraMap ℤ_[p] E.O') :=
    algebraMap_padic_unramifiedPadicExt_injective E
  have hinjK : Function.Injective ((algebraMap E.O' K).comp (algebraMap ℤ_[p] E.O')) :=
    (IsFractionRing.injective E.O' K).comp hinjO
  have hmaps : ∀ c : nonZeroDivisors ℤ_[p],
      IsUnit (((algebraMap E.O' K).comp (algebraMap ℤ_[p] E.O')) c) := fun c ↦
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinjK).mpr (nonZeroDivisors.ne_zero c.2))
  let φQ : ℚ_[p] →+* K := IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) hmaps
  let _ : Algebra ℚ_[p] K := φQ.toAlgebra
  have htower : IsScalarTower ℤ_[p] ℚ_[p] K :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change (algebraMap E.O' K) (algebraMap ℤ_[p] E.O' c) = φQ (algebraMap ℤ_[p] ℚ_[p] c)
      exact (IsLocalization.lift_eq hmaps c).symm
  have halg : Algebra.IsAlgebraic ℚ_[p] K := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := E.O') x
    have hO_alg (u : E.O') : IsAlgebraic ℚ_[p] (algebraMap E.O' K u) := by
      have hint : IsIntegral ℤ_[p] u := Algebra.IsIntegral.isIntegral u
      have hint' : IsIntegral ℤ_[p] (algebraMap E.O' K u) :=
        hint.map (IsScalarTower.toAlgHom ℤ_[p] E.O' K)
      exact (hint'.tower_top (R := ℤ_[p]) (A := ℚ_[p])).isAlgebraic
    rw [div_eq_mul_inv]
    exact (hO_alg a).mul (hO_alg d).inv
  have : Algebra.IsSeparable ℚ_[p] K := inferInstance
  have : IsReduced (ℤ_[p] ⊗[ℤ_[p]] R) :=
    isReduced_of_injective (Algebra.TensorProduct.lid ℤ_[p] R)
      (Algebra.TensorProduct.lid ℤ_[p] R).injective
  have : IsReduced (ℚ_[p] ⊗[ℤ_[p]] R) :=
    TauCeti.isReduced_tensorProduct_of_isLocalization (nonZeroDivisors ℤ_[p]) ℚ_[p] R
  have : IsReduced (K ⊗[ℤ_[p]] R) :=
    TauCeti.isReduced_tensorProduct_of_isReduced_of_isSeparable ℤ_[p] (E := ℚ_[p]) (F := K) R
  let eComm : extRing E R ≃ₐ[E.O'] (E.O' ⊗[ℤ_[p]] R) :=
    { (Algebra.TensorProduct.comm ℤ_[p] R E.O').toRingEquiv with commutes' := fun _ ↦ rfl }
  let e : K ⊗[E.O'] extRing E R ≃ₐ[K] K ⊗[ℤ_[p]] R :=
    (Algebra.TensorProduct.congr AlgEquiv.refl eComm).trans
      (Algebra.TensorProduct.cancelBaseChange ℤ_[p] E.O' K K R)
  exact isReduced_of_injective e e.injective

end ExtRingProperties

section SectionStalks

/-- Every prime ideal of a discrete valuation ring is either `⊥` or `maximalIdeal`. -/
theorem dvr_prime_eq_bot_or_maximalIdeal {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (x : PrimeSpectrum O) :
    x.asIdeal = ⊥ ∨ x.asIdeal = maximalIdeal O := by
  by_cases hbot : x.asIdeal = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hne : ∃ a ∈ x.asIdeal, a ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (le_antisymm (fun a ha ↦ Ideal.mem_bot.mpr (h a ha)) bot_le)
    obtain ⟨a, ha, ha0⟩ := hne
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hϖ
    have hpow : ϖ ^ n ∈ x.asIdeal := by
      obtain ⟨u, hu⟩ := hn
      rw [← hu]
      exact x.asIdeal.mul_mem_right _ ha
    have hmem : ϖ ∈ x.asIdeal := x.isPrime.mem_of_pow_mem n hpow
    have hle : maximalIdeal O ≤ x.asIdeal := by
      rw [hϖ.maximalIdeal_eq]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    exact ((maximalIdeal.isMaximal O).eq_of_le x.isPrime.ne_top hle).symm

/-- For a section `sec : Spec O ⟶ Y` of `s : Y ⟶ Spec O`, the stalk map `s.stalkMap (sec x)` is
a split-injective local hom with surjective residue-field map, and agrees with `toStalkO s (sec x)`
through `StructureSheaf.toStalk O x`. -/
theorem section_stalk_split {O : Type} [CommRing O] {Y : Scheme.{0}}
    (s : Y ⟶ Spec (.of O)) (sec : Spec (.of O) ⟶ Y) (hsec : sec ≫ s = 𝟙 (Spec (.of O)))
    (x : ↥(Spec (.of O))) :
    ∃ f : (Spec (.of O)).presheaf.stalk x →+* Y.presheaf.stalk (sec.base x),
      IsLocalHom f ∧
      Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (Y.presheaf.stalk (sec.base x)))).comp f) ∧
      f.comp (StructureSheaf.toStalk O x).hom = toStalkO s (sec.base x) := by
  have hsx : s.base (sec.base x) = x :=
    congrArg (fun h : Spec (.of O) ⟶ Spec (.of O) ↦ h.base x) hsec
  let iso : (Spec (.of O)).presheaf.stalk x ≅ (Spec (.of O)).presheaf.stalk (s.base (sec.base x)) :=
    (Spec (.of O)).presheaf.stalkCongr (.of_eq hsx.symm)
  let fHom : (Spec (.of O)).presheaf.stalk x ⟶ Y.presheaf.stalk (sec.base x) :=
    iso.hom ≫ s.stalkMap (sec.base x)
  have hcomp : fHom ≫ sec.stalkMap x = 𝟙 ((Spec (.of O)).presheaf.stalk x) := by
    have hst_id : ∀ (g : Spec (.of O) ⟶ Spec (.of O)) (hg : g = 𝟙 (Spec (.of O))),
        ((Spec (.of O)).presheaf.stalkCongr
          (.of_eq (congrArg (fun h : Spec (.of O) ⟶ Spec (.of O) ↦ h.base x) hg).symm)).hom ≫
          g.stalkMap x = 𝟙 ((Spec (.of O)).presheaf.stalk x) := by
      rintro _ rfl
      refine (congrArg (· ≫ Scheme.Hom.stalkMap (𝟙 (Spec (.of O))) x) ?_).trans
        (by rw [Category.id_comp, Scheme.Hom.stalkMap_id])
      apply TopCat.Presheaf.stalk_hom_ext; intro U hxU
      exact (TopCat.Presheaf.germ_stalkSpecializes _ hxU specializes_rfl).trans
        (Category.comp_id _).symm
    dsimp [fHom]
    rw [Category.assoc, ← Scheme.Hom.stalkMap_comp sec s x]
    exact hst_id (sec ≫ s) hsec
  have hf_loc : IsLocalHom fHom.hom :=
    RingHom.isLocalHom_comp (s.stalkMap (sec.base x)).hom iso.hom.hom
  have hg_loc : IsLocalHom (sec.stalkMap x).hom := inferInstance
  have hsurj : Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (Y.presheaf.stalk (sec.base x)))).comp fHom.hom) := by
    let _ : Field (Y.presheaf.stalk (sec.base x) ⧸ maximalIdeal (Y.presheaf.stalk (sec.base x))) :=
      Ideal.Quotient.field _
    have : Nontrivial ((Spec (.of O)).presheaf.stalk x ⧸
        maximalIdeal ((Spec (.of O)).presheaf.stalk x)) :=
      Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal _).ne_top
    let fBar : ((Spec (.of O)).presheaf.stalk x ⧸ maximalIdeal _) →+*
        (Y.presheaf.stalk (sec.base x) ⧸ maximalIdeal _) :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp fHom.hom) fun a ha ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
          exact fun hu ↦ ha ((isUnit_map_iff fHom.hom a).mp hu))
    let gBar : (Y.presheaf.stalk (sec.base x) ⧸ maximalIdeal _) →+*
        ((Spec (.of O)).presheaf.stalk x ⧸ maximalIdeal _) :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (sec.stalkMap x).hom) fun a ha ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
          exact fun hu ↦ ha ((isUnit_map_iff (sec.stalkMap x).hom a).mp hu))
    have hgf (z : (Spec (.of O)).presheaf.stalk x ⧸ maximalIdeal _) : gBar (fBar z) = z := by
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk _ ((fHom ≫ sec.stalkMap x) u) = _
      rw [hcomp]; rfl
    intro w
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (gBar w)
    refine ⟨u, ?_⟩
    change fBar (Ideal.Quotient.mk _ u) = w
    rw [hu]
    exact gBar.injective (hgf (gBar w))
  have htoStalk : fHom.hom.comp (StructureSheaf.toStalk O x).hom = toStalkO s (sec.base x) := by
    ext c
    change (s.stalkMap (sec.base x)).hom (iso.hom ((StructureSheaf.toStalk O x).hom c)) =
      (Y.presheaf.germ ⊤ (sec.base x) (Opens.mem_top _)).hom
        (((Scheme.ΓSpecIso (.of O)).inv ≫ s.appTop).hom c)
    have hgerm : (StructureSheaf.toStalk O x).hom c =
        ((Spec (.of O)).presheaf.germ ⊤ x (Opens.mem_top x)).hom
          ((Scheme.ΓSpecIso (.of O)).inv.hom c) := rfl
    have hiso : iso.hom (((Spec (.of O)).presheaf.germ ⊤ x (Opens.mem_top x)).hom
          ((Scheme.ΓSpecIso (.of O)).inv.hom c)) =
        ((Spec (.of O)).presheaf.germ ⊤ (s.base (sec.base x)) (Opens.mem_top _)).hom
          ((Scheme.ΓSpecIso (.of O)).inv.hom c) := by
      change ((Spec (.of O)).presheaf.germ ⊤ x (Opens.mem_top x) ≫
        (Spec (.of O)).presheaf.stalkSpecializes
          (show s.base (sec.base x) ⤳ x from hsx.symm ▸ specializes_rfl))
        ((Scheme.ΓSpecIso (.of O)).inv.hom c) = _
      rw [TopCat.Presheaf.germ_stalkSpecializes]
    rw [hgerm, hiso]
    exact Scheme.Hom.germ_stalkMap_apply s ⊤ (sec.base x) (Opens.mem_top _)
      ((Scheme.ΓSpecIso (.of O)).inv.hom c)
  exact ⟨fHom.hom, hf_loc, hsurj, htoStalk⟩

end SectionStalks

section PullbackTensorModel

variable {p : ℕ} [Fact p.Prime]

/-- **Main R2 theorem (`(TM1)`):** At every point `y'` of `Y_{extRing E R}` lying over a section
`sec : Spec E.O' ⟶ Y` of `s : Y ⟶ Spec E.O'`, the stalk `𝒪_{Y', y'}` carries a finite free
`E.O'`-order tensor model `𝒪_{Y, p y'} ⊗[E.O'] B ≃ₐ 𝒪_{Y', y'}` compatible with `stalkTensorHom`. -/
theorem exists_pullback_stalk_tensorModel (E : UnramifiedPadicExt p)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    {Y : Scheme.{0}} (s : Y ⟶ Spec (.of E.O'))
    (sec : Spec (.of E.O') ⟶ Y) (hsec : sec ≫ s = 𝟙 (Spec (.of E.O')))
    (y' : ↥(bcScheme s (extRing E R)))
    (hy' : (bcFst s (extRing E R)).base y' ∈ Set.range sec.base) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra E.O' B) (_ : Module.Finite E.O' B)
      (_ : Module.Free E.O' B) (π : extRing E R →ₐ[E.O'] B)
      (e : letI := stalkAlgebraO s ((bcFst s (extRing E R)).base y')
           letI := stalkMapAlgebra (bcFst s (extRing E R)) y'
           (Y.presheaf.stalk ((bcFst s (extRing E R)).base y')) ⊗[E.O'] B
             ≃ₐ[Y.presheaf.stalk ((bcFst s (extRing E R)).base y')]
               (bcScheme s (extRing E R)).presheaf.stalk y'),
      letI := stalkAlgebraO s ((bcFst s (extRing E R)).base y')
      letI := stalkMapAlgebra (bcFst s (extRing E R)) y'
      ∀ (a : Y.presheaf.stalk ((bcFst s (extRing E R)).base y')) (r : extRing E R),
        e (a ⊗ₜ[E.O'] π r) = stalkTensorHom s y' (a ⊗ₜ[E.O'] r) := by
  let R' := extRing E R
  let p_bc := bcFst s R'
  let y : Y := p_bc.base y'
  let _ := stalkAlgebraO s y
  let _ := stalkMapAlgebra p_bc y'
  have hLocStalk := isLocalization_stalk_tensorProduct (R' := R') s y'
  have hp_loc : IsLocalHom (algebraMap (Y.presheaf.stalk y) ((bcScheme s R').presheaf.stalk y')) := by
    rw [stalkMapAlgebra_algebraMap_eq]; exact inferInstance
  obtain ⟨x, hx⟩ := hy'
  obtain ⟨f, hf_loc, hsurj_f, hf_O⟩ := section_stalk_split s sec hsec x
  let eY : Y.presheaf.stalk (sec.base x) ≅ Y.presheaf.stalk y := Y.presheaf.stalkCongr (.of_eq hx)
  let f' : (Spec (.of E.O')).presheaf.stalk x →+* Y.presheaf.stalk y := eY.hom.hom.comp f
  have hf'_loc : IsLocalHom f' := RingHom.isLocalHom_comp eY.hom.hom f
  have hsurj_f' : Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (Y.presheaf.stalk y))).comp f') := by
    intro w
    have hmap : maximalIdeal (Y.presheaf.stalk y) =
        (maximalIdeal (Y.presheaf.stalk (sec.base x))).map
          eY.commRingCatIsoToRingEquiv.toRingHom := by
      ext a
      rw [Ideal.mem_map_iff_of_surjective eY.commRingCatIsoToRingEquiv.toRingHom
        eY.commRingCatIsoToRingEquiv.surjective]
      simp only [mem_maximalIdeal, mem_nonunits_iff]
      refine ⟨fun ha ↦ ⟨eY.inv.hom a, fun hu ↦ ha ((isUnit_map_iff eY.inv.hom a).mp hu), ?_⟩, ?_⟩
      · exact congrArg (fun g : Y.presheaf.stalk y ⟶ _ ↦ g.hom a) eY.inv_hom_id
      · rintro ⟨b, hb, rfl⟩; exact fun hu ↦ hb ((isUnit_map_iff eY.hom.hom b).mp hu)
    let eRes : Y.presheaf.stalk (sec.base x) ⧸ maximalIdeal _ ≃+*
        Y.presheaf.stalk y ⧸ maximalIdeal _ :=
      Ideal.quotientEquiv _ _ eY.commRingCatIsoToRingEquiv hmap
    obtain ⟨u, hu⟩ := hsurj_f (eRes.symm w)
    refine ⟨u, ?_⟩
    have h1 := congrArg eRes hu
    rw [eRes.apply_symm_apply] at h1
    exact h1
  have hf'_O : f'.comp (StructureSheaf.toStalk E.O' x).hom = toStalkO s y := by
    ext c
    change eY.hom.hom (f ((StructureSheaf.toStalk E.O' x).hom c)) = toStalkO s y c
    rw [show f ((StructureSheaf.toStalk E.O' x).hom c) = toStalkO s (sec.base x) c from
      RingHom.congr_fun hf_O c]
    change (Y.presheaf.germ ⊤ (sec.base x) (Opens.mem_top _) ≫
      Y.presheaf.stalkSpecializes (show y ⤳ sec.base x from hx.symm ▸ specializes_rfl))
      (toGlobalO s c) = _
    rw [TopCat.Presheaf.germ_stalkSpecializes]; rfl
  -- Transport `f'` to `Localization.AtPrime x'.asIdeal` via `StructureSheaf.stalkIso` (diamond-free).
  let x' : PrimeSpectrum E.O' := x
  let eS : Localization.AtPrime x'.asIdeal ≃+* (Spec (.of E.O')).presheaf.stalk x :=
    (StructureSheaf.stalkIso E.O' x').toRingEquiv
  let fLoc : Localization.AtPrime x'.asIdeal →+* Y.presheaf.stalk y := f'.comp eS.toRingHom
  have hsurj_fLoc : Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (Y.presheaf.stalk y))).comp fLoc) :=
    hsurj_f'.comp eS.surjective
  have hfLoc_O : fLoc.comp (algebraMap E.O' (Localization.AtPrime x'.asIdeal)) = toStalkO s y := by
    ext c
    change f' (StructureSheaf.stalkIso E.O' x' (algebraMap E.O' _ c)) = toStalkO s y c
    rw [(StructureSheaf.stalkIso E.O' x').commutes]
    exact RingHom.congr_fun hf'_O c
  rcases dvr_prime_eq_bot_or_maximalIdeal x' with hbot | hmax
  · -- Char `0` point: `Localization.AtPrime ⊥ ≃ FractionRing E.O'`.
    have hprim : x'.asIdeal.primeCompl = nonZeroDivisors E.O' := by
      ext c
      change c ∉ x'.asIdeal ↔ c ∈ nonZeroDivisors E.O'
      rw [hbot, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    have hLocFrac : IsLocalization (nonZeroDivisors E.O') (Localization.AtPrime x'.asIdeal) :=
      hprim ▸ Localization.isLocalization
    let eK : FractionRing E.O' ≃ₐ[E.O'] Localization.AtPrime x'.asIdeal :=
      IsLocalization.algEquiv (nonZeroDivisors E.O') _ _
    let _ : Algebra (FractionRing E.O') (Y.presheaf.stalk y) := (fLoc.comp eK.toRingHom).toAlgebra
    have : IsScalarTower E.O' (FractionRing E.O') (Y.presheaf.stalk y) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        change toStalkO s y c = fLoc (eK (algebraMap E.O' (FractionRing E.O') c))
        rw [eK.commutes]
        exact (RingHom.congr_fun hfLoc_O c).symm
    have hsurjK : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (Y.presheaf.stalk y))).comp
        (algebraMap (FractionRing E.O') (Y.presheaf.stalk y))) :=
      hsurj_fLoc.comp eK.surjective
    have : IsReduced (FractionRing E.O' ⊗[E.O'] R') :=
      isReduced_fractionRing_tensor_extRing E R
    exact exists_generic_factor_tensorModel (O := E.O') (R' := R')
      (A := Y.presheaf.stalk y) (A' := (bcScheme s R').presheaf.stalk y')
      hsurjK (stalkTensorHom s y') hLocStalk
  · -- Char `p` point: `E.O' ≃ Localization.AtPrime 𝔪`.
    have : HenselianLocalRing E.O' := henselianLocalRing_unramifiedPadicExt E
    have hbijO : Function.Bijective (algebraMap E.O' (Localization.AtPrime x'.asIdeal)) := by
      have hunits (u : x'.asIdeal.primeCompl) : IsUnit (u : E.O') := by
        have hmem : (u : E.O') ∉ maximalIdeal E.O' := hmax ▸ u.2
        exact notMem_maximalIdeal.mp hmem
      refine ⟨fun a b hab ↦ ?_, fun z ↦ ?_⟩
      · obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := x'.asIdeal.primeCompl) hab
        exact (hunits u).mul_left_cancel hu
      · obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj x'.asIdeal.primeCompl z
        obtain ⟨w, hw⟩ := hunits u
        refine ⟨a * (w⁻¹ : E.O'ˣ), ?_⟩
        have hmul : algebraMap E.O' (Localization.AtPrime x'.asIdeal) (a * (w⁻¹ : E.O'ˣ)) *
            algebraMap E.O' (Localization.AtPrime x'.asIdeal) u.1 =
            z * algebraMap E.O' (Localization.AtPrime x'.asIdeal) u.1 := by
          rw [← map_mul, mul_assoc, show (w⁻¹ : E.O'ˣ) * (u : E.O') = 1 by
            rw [← hw, Units.inv_mul], mul_one]
          exact hau.symm
        exact (IsLocalization.map_units (Localization.AtPrime x'.asIdeal) u).mul_right_cancel hmul
    have hO_loc : IsLocalHom (algebraMap E.O' (Y.presheaf.stalk y)) := by
      change IsLocalHom (toStalkO s y)
      rw [← hfLoc_O]
      have hloc_eS : IsLocalHom eS.toRingHom :=
        ⟨fun a ha ↦ by
          obtain ⟨u, hu⟩ := ha
          have hu' : (u : _) = eS a := hu
          exact isUnit_iff_exists_inv.mpr ⟨eS.symm (u⁻¹ : _), eS.injective (by
            rw [map_mul, map_one, eS.apply_symm_apply, ← hu', Units.mul_inv])⟩⟩
      have hloc_fLoc : IsLocalHom fLoc := RingHom.isLocalHom_comp f' eS.toRingHom
      have hbij_loc : IsLocalHom (algebraMap E.O' (Localization.AtPrime x'.asIdeal)) :=
        ⟨fun a ha ↦ by
          obtain ⟨u, hu⟩ := ha
          obtain ⟨b, hb⟩ := hbijO.2 (u⁻¹ : _)
          exact isUnit_iff_exists_inv.mpr ⟨b, hbijO.1 (by
            rw [map_mul, map_one, hb, ← hu, Units.mul_inv])⟩⟩
      exact RingHom.isLocalHom_comp fLoc (algebraMap E.O' (Localization.AtPrime x'.asIdeal))
    have hsurjO : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (Y.presheaf.stalk y))).comp
        (algebraMap E.O' (Y.presheaf.stalk y))) := by
      change Function.Surjective ((Ideal.Quotient.mk _).comp (toStalkO s y))
      rw [← hfLoc_O]
      exact hsurj_fLoc.comp hbijO.2
    exact exists_henselian_factor_tensorModel (O := E.O') (R' := R')
      (A := Y.presheaf.stalk y) (A' := (bcScheme s R').presheaf.stalk y')
      hsurjO (stalkTensorHom s y') hLocStalk

end PullbackTensorModel

end Lib.HilbertModularForms.Silliman.ConstTerm
