module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
public import Lib.Shimura.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.Product
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.SpecialFiber.LinearEquivalence
import TauCeti.AlgebraicGeometry.SpecialFiber.Picard
import TauCeti.AlgebraicGeometry.SpecialFiber.Reduced

/-!
# Picard Group Extension and Parallelogram Law Lifting over a DVR

Provides Parts 1–3 of the DVR abelian-scheme Picard infrastructure:
1. Regularity, Noetherianity, and integrality of smooth/abelian schemes over a DVR `V'`;
2. Bijectivity of `Pic(Y) → Pic(Y_{E'})` parameterized by `IsRegularLocalRing => UFD`;
3. Injectivity of `newPicToLineBundleClass`, lifting `New.LineBundle` from `A_{E'}` to finite-cover
   `New.LineBundle 𝒜 (Fin m)`, and extending `ParallelogramLaw` from `A_{E'}` to `𝒜`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  IsLocalRing Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open scoped CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AbelianScheme

section RegularNoetherianIntegral
universe u
variable {V' : Type u} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']

theorem isRegular_of_smooth_dvr {Y : Scheme.{u}} (f : Y ⟶ Spec (.of V')) [Smooth f] :
    TauCeti.AlgebraicGeometry.IsRegular Y :=
  have : IsDedekindDomain V' := inferInstance; have : IsRegularRing (CommRingCat.of V') := inferInstance
  TauCeti.AlgebraicGeometry.IsRegular.of_smooth f

theorem isRegularLocalRing_stalk_of_smooth_dvr {Y : Scheme.{u}} (f : Y ⟶ Spec (.of V'))
    [Smooth f] (y : Y) : IsRegularLocalRing (Y.presheaf.stalk y) :=
  (isRegular_of_smooth_dvr f).isRegularLocalRing_stalk y

theorem isNoetherian_of_smooth_of_quasiCompact_dvr {Y : Scheme.{u}} (f : Y ⟶ Spec (.of V'))
    [Smooth f] [QuasiCompact f] : IsNoetherian Y := isNoetherian_of_finiteType f

theorem isIntegral_of_smooth_of_geometricallyConnected_dvr {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of V')) [Smooth f] [GeometricallyConnected f] : IsIntegral Y :=
  have : GeometricallyIntegral f := Smooth.geometricallyIntegral f
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian f

theorem isIntegral_specialFiber_of_smooth_of_geometricallyConnected_dvr {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of V')) [Smooth f] [GeometricallyConnected f] :
    IsIntegral (specialFiber V' f).left :=
  (Smooth.geometricallyIntegral f).geometrically_isIntegral
    (Spec.map (CommRingCat.ofHom (algebraMap V' (ResidueField V'))))
    (specialFiberι V' f) (specialFiber V' f).hom (isPullback_specialFiber V' f)

theorem abelianScheme_isRegular (𝒜 : AbelianScheme (Spec (.of V'))) :
    TauCeti.AlgebraicGeometry.IsRegular 𝒜.toScheme := isRegular_of_smooth_dvr 𝒜.toOver.hom
theorem abelianScheme_isNoetherian (𝒜 : AbelianScheme (Spec (.of V'))) :
    IsNoetherian 𝒜.toScheme := isNoetherian_of_smooth_of_quasiCompact_dvr 𝒜.toOver.hom
theorem abelianScheme_isIntegral (𝒜 : AbelianScheme (Spec (.of V'))) :
    IsIntegral 𝒜.toScheme := isIntegral_of_smooth_of_geometricallyConnected_dvr 𝒜.toOver.hom
theorem abelianScheme_isIntegral_specialFiber (𝒜 : AbelianScheme (Spec (.of V'))) :
    IsIntegral (specialFiber V' 𝒜.toOver.hom).left :=
  isIntegral_specialFiber_of_smooth_of_geometricallyConnected_dvr 𝒜.toOver.hom
end RegularNoetherianIntegral

section PicardBijection
universe u

/-- Over a DVR `V'`, if `toBase : Y ⟶ Spec V'` is smooth with integral special fiber, then
`Pic(Y) → Pic(Y_{E'})` is bijective (given `IsRegularLocalRing => UniqueFactorizationMonoid`). -/
theorem pullback_genericFiberι_bijective
    (V' E' : Type u) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (hUFD : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    {Y : Scheme.{u}} (toBase : Y ⟶ Spec (.of V')) [IsIntegral Y] [IsNoetherian Y]
    [Smooth toBase] [IsIntegral (specialFiber V' toBase).left] :
    Function.Bijective (LineBundleClass.pullback (genericFiberι V' E' toBase)) := by
  have : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y) := fun y ↦
    have := isRegularLocalRing_stalk_of_smooth_dvr toBase y; hUFD (Y.presheaf.stalk y)
  have hη : toBase (genericPoint Y) ≠ closedPoint V' :=
    toBase.base_genericPoint_ne_closedPoint (IsDiscreteValuationRing.not_a_field V')
  refine ⟨fun a b hab ↦ ?_, toBase.pullback_genericFiberι_surjective E'⟩
  rw [← mul_inv_eq_one]
  have ha : LineBundleClass.pullback (genericFiberι V' E' toBase) (a * b⁻¹) = 1 := by
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, hab, mul_inv_cancel]
  obtain ⟨v, hv⟩ := (toBase.pullback_genericFiberι_eq_one_iff E' hη).mp ha
  rw [hv]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V'
  have hϖ_max := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have h_mult := (toBase.isReduced_specialFiber_iff_specialFiberMultiplicity_eq_one hη hϖ_max).mp inferInstance
  have h_prod_one := toBase.prod_inv_mk_toInvertibleSheaf_vanishingIdeal_pow_eq_one
    hη hϖ_max (IsSMulRegular.of_ne_zero hϖ.ne_zero)
  let z := specialFiberι V' toBase (genericPoint (specialFiber V' toBase).left)
  have hz_base : toBase z = closedPoint V' := (range_specialFiberι V' toBase).subset ⟨_, rfl⟩
  have h_eq_z (p : CodimensionOnePoint Y) (hpc : toBase p = closedPoint V') : (p : Y) = z := by
    have hmax := (toBase.maximal_base_eq_closedPoint_iff
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).mpr ⟨hpc, p.property⟩
    obtain ⟨y', hy'⟩ : (p : Y) ∈ Set.range (specialFiberι V' toBase) := by rw [range_specialFiberι]; exact hpc
    have h_cl : (specialFiberι V' toBase) y' ∈ closure {specialFiberι V' toBase (genericPoint _)} := by
      rw [← Set.image_singleton]
      exact image_closure_subset_closure_image (specialFiberι V' toBase).continuous
        ⟨y', by rw [genericPoint_closure]; trivial, rfl⟩
    have hz_spec : z ⤳ (p : Y) := by rw [specializes_iff_mem_closure, ← hy']; exact h_cl
    exact (hz_spec.antisymm (hmax.2 hz_base hz_spec)).eq.symm
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi_mem : toBase i.1 = closedPoint V' := by
    have h := i.2; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h; exact h
  have h_single : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset = {i.1} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨i.2, fun j hj ↦ Subtype.ext <| by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj; exact (h_eq_z j hj).trans (h_eq_z i.1 hi_mem).symm⟩
  rw [h_single, Finset.prod_singleton, h_mult i.1 hi_mem, pow_one] at h_prod_one
  rw [LineBundleClass.primeDivisorClass_def, h_prod_one, one_zpow]

/-- Picard group equivalence `Pic(Y) ≃* Pic(Y_{E'})` for smooth schemes over a DVR `V'` with
integral special fiber. -/
def picardEquivGenericFiber
    (V' E' : Type u) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (hUFD : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    {Y : Scheme.{u}} (toBase : Y ⟶ Spec (.of V')) [IsIntegral Y] [IsNoetherian Y]
    [Smooth toBase] [IsIntegral (specialFiber V' toBase).left] :
    LineBundleClass Y ≃* LineBundleClass (genericFiber V' E' toBase).left :=
  MulEquiv.ofBijective (LineBundleClass.pullbackHom (genericFiberι V' E' toBase))
    ⟨fun _ _ h ↦ (pullback_genericFiberι_bijective V' E' hUFD toBase).1 (by simpa only [LineBundleClass.pullbackHom_apply] using h),
      fun y ↦ let ⟨a, ha⟩ := (pullback_genericFiberι_bijective V' E' hUFD toBase).2 y; ⟨a, by simpa only [LineBundleClass.pullbackHom_apply] using ha⟩⟩

theorem abelianScheme_pullback_genericFiberι_bijective
    (V' E' : Type u) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (hUFD : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (𝒜 : AbelianScheme (Spec (.of V'))) : Function.Bijective (LineBundleClass.pullback (genericFiberι V' E' 𝒜.toOver.hom)) :=
  have := abelianScheme_isIntegral 𝒜; have := abelianScheme_isNoetherian 𝒜; have := abelianScheme_isIntegral_specialFiber 𝒜
  pullback_genericFiberι_bijective V' E' hUFD 𝒜.toOver.hom
end PicardBijection

section NewLineBundleBridge
private lemma res_comp {X : Scheme.{0}} {A B C : X.Opens} (f : C ≤ B) (h : B ≤ A) (x : Γ(X, A)) :
    X.presheaf.map (homOfLE f).op (X.presheaf.map (homOfLE h).op x) = X.presheaf.map (homOfLE (f.trans h)).op x := by
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl

/-- `newPicToLineBundleClass X : Multiplicative (New.Pic X) →* LineBundleClass X` is injective. -/
theorem newPicToLineBundleClass_injective (X : Scheme.{0}) :
    Function.Injective (newPicToLineBundleClass X) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro c hc; induction c using Multiplicative.rec with | ofAdd c =>
  obtain ⟨κ, K, rfl⟩ := c.exists_picClass_eq
  rw [MonoidHom.mem_ker, newPicToLineBundleClass_picClass, lineBundleToClass, LineBundleClass.mk_eq_one_iff] at hc
  obtain ⟨e⟩ := hc
  let M : X.Modules := lineBundleToModule K
  let s₀ : Γ(M, ⊤) := e.inv.val.app (op ⊤) (1 : Γ(X, ⊤))
  let r₀ (i : κ) : Γ(X, K.opens i) := X.presheaf.map (homOfLE (by simp : K.opens i ≤ ⊤ ⊓ K.opens i)).op (s₀.1 i)
  let g (i : κ) : Γ(M, K.opens i) :=
    ⟨fun k ↦ X.presheaf.map (homOfLE (by rw [inf_comm])).op (lineBundleTransSection K k i),
      fun k l ↦ by change X.presheaf.map _ (X.presheaf.map _ _) = X.presheaf.map _ (lineBundleTransSection K k l) *
                      X.presheaf.map _ (X.presheaf.map _ _); rw [res_comp, res_comp]
                   exact (lineBundleTransSection_trans K k l i (inf_le_right.trans inf_le_left)
                     (inf_le_right.trans inf_le_right) inf_le_left).symm⟩
  have h_eq (i : κ) : M.presheaf.map (homOfLE le_top).op s₀ = r₀ i • g i := by
    apply Subtype.ext; funext k
    have hs := congrArg (X.presheaf.map (homOfLE (by simp : K.opens i ⊓ K.opens k ≤
      ⊤ ⊓ (K.opens k ⊓ K.opens i))).op) (s₀.2 k i)
    change X.presheaf.map _ (X.presheaf.map _ (s₀.1 k)) =
      X.presheaf.map _ (X.presheaf.map _ (lineBundleTransSection K k i) * X.presheaf.map _ (s₀.1 i)) at hs
    rw [map_mul, res_comp, res_comp, res_comp] at hs
    exact hs.trans (by rw [mul_comm]; congr 1; exact (res_comp _ _ _).symm)
  let q₀ (i : κ) : Γ(X, K.opens i) := e.hom.val.app (op (K.opens i)) (g i)
  have h_inv (i : κ) : r₀ i * q₀ i = 1 := by
    have hnat := ConcreteCategory.congr_hom (((_root_.SheafOfModules.forget _ ⋙
      PresheafOfModules.toPresheaf _).map e.hom).naturality (homOfLE le_top : K.opens i ⟶ ⊤).op) s₀
    have hid := ConcreteCategory.congr_hom (congrArg (fun k ↦ (_root_.SheafOfModules.forget _ ⋙
      PresheafOfModules.toPresheaf _).map k |>.app (op ⊤)) e.inv_hom_id) (1 : Γ(X, ⊤))
    have h1 : e.hom.val.app (op (K.opens i)) (r₀ i • g i) = (1 : Γ(X, K.opens i)) := by
      rw [← h_eq i]; change e.hom.val.app (op (K.opens i)) (M.presheaf.map (homOfLE le_top).op s₀) =
        X.presheaf.map (homOfLE le_top).op (e.hom.val.app (op ⊤) s₀) at hnat
      rw [hnat, show e.hom.val.app (op ⊤) s₀ = (1 : Γ(X, ⊤)) from hid, map_one]
    exact (((e.hom.val.app (op (K.opens i))).hom.map_smul (r₀ i) (g i)).symm.trans h1 : r₀ i • q₀ i = 1)
  have hu : K.IsFrame (fun i ↦ New.PointFn.ofSection (r₀ i)) := by
    refine ⟨⟨fun i ↦ New.PointFn.isRegularOn_ofSection _, fun i j A t hi hj ↦ ?_⟩, fun i A t hi ↦ ?_⟩
    · have hij := New.landsIn_inf.2 ⟨hi, hj⟩
      have h_s := congrArg (fun x ↦ New.PointFn.ofSection x A t) (s₀.2 i j); simp only [map_mul, Pi.mul_apply] at h_s
      rw [New.PointFn.ofSection_map (X := X) _ _ (New.landsIn_inf.2 ⟨New.landsIn_top, hij⟩),
        New.PointFn.ofSection_map (X := X) _ _ (New.landsIn_inf.2 ⟨New.landsIn_top, hij⟩),
        New.PointFn.ofSection_map (X := X) _ _ (New.landsIn_inf.2 ⟨New.landsIn_top, hij⟩),
        ofSection_lineBundleTransSection K i j A t hij] at h_s
      dsimp only [r₀]; rw [New.PointFn.ofSection_map (X := X) _ _ hi, New.PointFn.ofSection_map (X := X) _ _ hj]; exact h_s
    · refine IsUnit.of_mul_eq_one (New.PointFn.ofSection (q₀ i) A t) ?_
      have hm : New.PointFn.ofSection (r₀ i * q₀ i) A t =
          New.PointFn.ofSection (r₀ i) A t * New.PointFn.ofSection (q₀ i) A t :=
        congrArg (fun f : New.PointFn X ↦ f A t) (map_mul (New.PointFn.ofSection (U := K.opens i)) (r₀ i) (q₀ i))
      dsimp only; rw [← hm, h_inv i, New.PointFn.ofSection_eq hi, map_one]
  have h_iso : K.IsIsomorphic (New.LineBundle.one (X := X)) :=
    ⟨fun p ↦ New.PointFn.ofSection (r₀ p.1), hu.comp_of_le Prod.fst (fun _ ↦ inf_le_left) (by simp)⟩
  rw [← New.LineBundle.picClass_eq_iff, New.LineBundle.picClass_one] at h_iso
  exact congrArg Multiplicative.ofAdd h_iso

/-- Represent any `LineBundleClass X` on a Noetherian scheme `X` by a finite-cover `New.LineBundle X (Fin m)`. -/
theorem exists_newLineBundle_fin_of_lineBundleClass {X : Scheme.{0}} [IsNoetherian X]
    (c : LineBundleClass X) : ∃ (m : ℕ) (ℒ : New.LineBundle X (Fin m)), lineBundleToClass ℒ = c := by
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective c; let M' : X.Modules := M.obj
  choose V eV hV using fun x : X ↦ Scheme.Modules.exists_mem_trivialization M' x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (V x : Set X))
    (fun x ↦ (V x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hV x⟩)
  let eqv : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let U : Fin s.card → X.Opens := fun i ↦ V (eqv i).1
  let t : ∀ i : Fin s.card, SheafOfModules.free (R := X.ringCatSheaf.over (U i)) PUnit ≅ M'.over (U i) :=
    fun i ↦ eV (eqv i).1
  have hU_cov : ⨆ i : Fin s.card, U i = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨eqv.symm ⟨y, hy⟩, by simpa [U] using hxy⟩
  choose u hu_eq hu_uniq using fun i j : Fin s.card ↦
    Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M' (t j) (t i)
      (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
  let ℒ : New.LineBundle X (Fin s.card) :=
    { opens := U, transition := fun i j ↦ New.PointFn.ofSection (u i j : Γ(X, U i ⊓ U j))
      cover := hU_cov, regular := fun i j ↦ New.PointFn.isRegularOn_ofSection _
      transition_self := fun i A pt hpt ↦ by
        rw [(hu_uniq i i 1 (by simp)).symm, Units.val_one, New.PointFn.ofSection_eq (New.landsIn_inf.2 ⟨hpt, hpt⟩), map_one]
      transition_trans := fun i j k A pt hi hj hk ↦ by
        let W := U i ⊓ U j ⊓ U k
        have hW : New.LandsIn pt W := New.landsIn_inf.2 ⟨New.landsIn_inf.2 ⟨hi, hj⟩, hk⟩
        have h_mul : X.presheaf.map (homOfLE (inf_le_left : W ≤ U i ⊓ U j)).op (u i j : Γ(X, U i ⊓ U j)) *
            X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right : W ≤ U j ⊓ U k)).op (u j k : Γ(X, U j ⊓ U k)) =
            X.presheaf.map (homOfLE (inf_le_inf inf_le_left le_rfl : W ≤ U i ⊓ U k)).op (u i k : Γ(X, U i ⊓ U k)) := by
          obtain ⟨r, -, hr_uniq⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
            M' (t i) (homOfLE (inf_le_left.trans inf_le_left : W ≤ U i))
            (M'.presheaf.map (homOfLE (inf_le_right : W ≤ U k)).op (Scheme.Modules.trivializationGenerator M' (t k)))
          have hm {A B C : X.Opens} (f : C ≤ B) (g : B ≤ A) (m : Γ(M', A)) :
              M'.presheaf.map (homOfLE f).op (M'.presheaf.map (homOfLE g).op m) = M'.presheaf.map (homOfLE (f.trans g)).op m := by
            rw [← ConcreteCategory.comp_apply, ← M'.presheaf.map_comp]; rfl
          have hsm {A B : X.Opens} (f : B ≤ A) (a : Γ(X, A)) (m : Γ(M', A)) :
              M'.presheaf.map (homOfLE f).op (a • m) = X.presheaf.map (homOfLE f).op a • M'.presheaf.map (homOfLE f).op m :=
            (M'.val.map (homOfLE f).op).hom.map_smul a m
          have h1 := congrArg (M'.presheaf.map (homOfLE (inf_le_inf inf_le_left le_rfl : W ≤ U i ⊓ U k)).op) (hu_eq i k)
          have h2 := congrArg (M'.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right : W ≤ U j ⊓ U k)).op) (hu_eq j k)
          have h3 := congrArg (M'.presheaf.map (homOfLE (inf_le_left : W ≤ U i ⊓ U j)).op) (hu_eq i j)
          rw [hsm, hm, hm] at h1 h2 h3
          exact (hr_uniq _ (h2.trans (by rw [h3, smul_smul, mul_comm]))).trans (hr_uniq _ h1).symm
        have h_pt := congrArg (fun x ↦ New.PointFn.ofSection x A pt) h_mul; simp only [map_mul, Pi.mul_apply] at h_pt
        rw [New.PointFn.ofSection_map (X := X) _ _ hW, New.PointFn.ofSection_map (X := X) _ _ hW,
          New.PointFn.ofSection_map (X := X) _ _ hW] at h_pt; exact h_pt }
  refine ⟨s.card, ℒ, ?_⟩; rw [lineBundleToClass, LineBundleClass.mk_eq_mk_iff]
  let eU (i : Fin s.card) : _root_.SheafOfModules.unit (X.ringCatSheaf.over (U i)) ≅ M'.over (U i) :=
    (M'.trivializationCoordinateIso (t i)).symm
  have h_gen (i : Fin s.card) : (eU i).hom.val.app (op (Over.mk (𝟙 (U i)))) (1 : Γ(X, U i)) =
      Scheme.Modules.trivializationGenerator M' (t i) :=
    (M'.trivializationCoordinate (t i) (𝟙 (U i))).injective <| by
      rw [M'.trivializationCoordinate_trivializationGenerator]
      exact (M'.trivializationCoordinate_apply (t i) (𝟙 (U i)) _).trans <| Iso.inv_hom_id_apply
        ((_root_.SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso
          (M'.trivializationCoordinateIso (t i)) |>.app (op (Over.mk (𝟙 (U i))))) (1 : Γ(X, U i))
  obtain ⟨iso⟩ := nonempty_iso_lineBundleToModule_of_trivializations ℒ M' eU fun i j ↦ by
    rw [h_gen i, h_gen j, hu_eq i j]; congr 1
    refine ofSection_injective_on fun A pt hpt ↦ ?_; rw [ofSection_lineBundleTransSection ℒ i j A pt hpt]
  exact ⟨iso.symm⟩

theorem lift_newLineBundle_from_genericFiber
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (𝒜 : AbelianScheme (Spec (.of V'))) {κ : Type}
    (L : New.LineBundle (genericFiber V' E' 𝒜.toOver.hom).left κ) :
    ∃ (m : ℕ) (ℒ : New.LineBundle 𝒜.toScheme (Fin m)),
      (ℒ.pull (genericFiberι V' E' 𝒜.toOver.hom)).picClass = L.picClass := by
  have := abelianScheme_isNoetherian 𝒜
  obtain ⟨c, hc⟩ := (abelianScheme_pullback_genericFiberι_bijective V' E' hUFD 𝒜).2 (lineBundleToClass L)
  obtain ⟨m, ℒ, rfl⟩ := exists_newLineBundle_fin_of_lineBundleClass c
  refine ⟨m, ℒ, Multiplicative.ofAdd.injective <| newPicToLineBundleClass_injective _ ?_⟩
  rw [newPicToLineBundleClass_picClass, newPicToLineBundleClass_picClass, lineBundleToClass_pull, hc]

theorem lineBundleClass_parallelogramLaw_of_genericFiber
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (𝒜 : AbelianScheme (Spec (.of V'))) (c : LineBundleClass 𝒜.toScheme)
    (h_par : @LineBundleClass.ParallelogramLaw _
      (𝒜.baseChange (Spec.map (CommRingCat.ofHom (algebraMap V' E')))).toOver
      (𝒜.baseChange (Spec.map (CommRingCat.ofHom (algebraMap V' E')))).grpObj
      (LineBundleClass.pullback (genericFiberι V' E' 𝒜.toOver.hom) c)) :
    @LineBundleClass.ParallelogramLaw _ 𝒜.toOver 𝒜.grpObj c := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap V' E')); let 𝒜₂ := 𝒜.prod 𝒜
  let x₀ : 𝒜₂.toOver ⟶ 𝒜.toOver := fst 𝒜.toOver 𝒜.toOver
  let y₀ : 𝒜₂.toOver ⟶ 𝒜.toOver := snd 𝒜.toOver 𝒜.toOver
  have h_univ : LineBundleClass.pullback (x₀ * y₀).left c * LineBundleClass.pullback (x₀ / y₀).left c *
      LineBundleClass.pullback (1 : 𝒜₂.toOver ⟶ 𝒜.toOver).left c ^ 2 =
      (LineBundleClass.pullback x₀.left c * LineBundleClass.pullback y₀.left c) ^ 2 := by
    apply (abelianScheme_pullback_genericFiberι_bijective V' E' hUFD 𝒜₂).1
    let pb (g : 𝒜₂.toOver ⟶ 𝒜.toOver) : (𝒜₂.baseChange b).toOver ⟶ (𝒜.baseChange b).toOver := (Over.pullback b).map g
    let ι₁ : (𝒜.baseChange b).toOver.left ⟶ 𝒜.toOver.left := genericFiberι V' E' 𝒜.toOver.hom
    let ι₂ : (𝒜₂.baseChange b).toOver.left ⟶ 𝒜₂.toOver.left := genericFiberι V' E' 𝒜₂.toOver.hom
    have h_comm (g : 𝒜₂.toOver ⟶ 𝒜.toOver) : (pb g).left ≫ ι₁ = ι₂ ≫ g.left := pullback.lift_fst _ _ _
    have h_left (u : (𝒜₂.baseChange b).toOver ⟶ (𝒜.baseChange b).toOver) (v : 𝒜₂.toOver ⟶ 𝒜.toOver)
        (h : u.left = (pb v).left) : LineBundleClass.pullback u.left (LineBundleClass.pullback ι₁ c) =
          LineBundleClass.pullback ι₂ (LineBundleClass.pullback v.left c) := by
      rw [h, LineBundleClass.pullback_comp, h_comm, ← LineBundleClass.pullback_comp]
    have h_inv' : (pb y₀)⁻¹ = pb y₀⁻¹ := inv_eq_of_mul_eq_one_right <|
      (CategoryTheory.Functor.map_mul (Over.pullback b) y₀ y₀⁻¹).symm.trans <| by
        rw [mul_inv_cancel, CategoryTheory.Functor.map_one]; rfl
    have h_eq := (LineBundleClass.parallelogramLaw_iff _).mp h_par (𝒜₂.baseChange b).toOver (pb x₀) (pb y₀)
    change LineBundleClass.pullback (pb x₀ * pb y₀).left (LineBundleClass.pullback ι₁ c) *
        LineBundleClass.pullback (pb x₀ / pb y₀).left (LineBundleClass.pullback ι₁ c) *
        LineBundleClass.pullback (1 : (𝒜₂.baseChange b).toOver ⟶ (𝒜.baseChange b).toOver).left
          (LineBundleClass.pullback ι₁ c) ^ 2 =
        (LineBundleClass.pullback (pb x₀).left (LineBundleClass.pullback ι₁ c) *
          LineBundleClass.pullback (pb y₀).left (LineBundleClass.pullback ι₁ c)) ^ 2 at h_eq
    rw [h_left (pb x₀ * pb y₀) (x₀ * y₀) (congrArg Over.Hom.left (CategoryTheory.Functor.map_mul (Over.pullback b) x₀ y₀).symm),
      h_left (pb x₀ / pb y₀) (x₀ / y₀) (congrArg Over.Hom.left (by rw [div_eq_mul_inv, div_eq_mul_inv, h_inv']; exact (CategoryTheory.Functor.map_mul (Over.pullback b) x₀ y₀⁻¹).symm)),
      h_left 1 1 (congrArg Over.Hom.left (CategoryTheory.Functor.map_one (Over.pullback b)).symm),
      h_left (pb x₀) x₀ rfl, h_left (pb y₀) y₀ rfl] at h_eq
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_mul, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_mul]; exact h_eq
  rw [LineBundleClass.parallelogramLaw_iff]; intro T x y
  have h_lift := congrArg (LineBundleClass.pullback (CartesianMonoidalCategory.lift x y).left) h_univ
  dsimp only [x₀, y₀] at h_lift
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_pow, LineBundleClass.pullback_comp] at h_lift
  simpa only [← Over.comp_left, MonObj.comp_mul, GrpObj.comp_div, MonObj.comp_one, lift_fst, lift_snd] using h_lift

theorem newPic_parallelogramLaw_of_genericFiber
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (hUFD : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [IsNoetherianRing R] [IsRegularLocalRing R], UniqueFactorizationMonoid R)
    (A : Over (Spec (.of V'))) [New.AddObj A] [Smooth A.hom] [IsProper A.hom]
    [GeometricallyConnected A.hom] (c : New.Pic A.left)
    (h_par : @New.Pic.ParallelogramLaw _
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap V' E')))).obj A) _
      (c.pull (genericFiberι V' E' A.hom))) :
    c.ParallelogramLaw := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap V' E'))
  have : IsProper (A ⊗ A).hom := by rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  have : Smooth (A ⊗ A).hom := by rw [Over.tensorObj_hom]; exact MorphismProperty.comp_mem @Smooth _ _ inferInstance inferInstance
  have : GeometricallyConnected (A ⊗ A).hom := by rw [Over.tensorObj_hom]; exact GeometricallyConnected.comp _ _
  have := isIntegral_of_smooth_of_geometricallyConnected_dvr (A ⊗ A).hom
  have := isNoetherian_of_smooth_of_quasiCompact_dvr (A ⊗ A).hom
  have := isIntegral_specialFiber_of_smooth_of_geometricallyConnected_dvr (A ⊗ A).hom
  let ι₁ := genericFiberι V' E' A.hom; let ι₂ := genericFiberι V' E' (A ⊗ A).hom
  have h_univ : c.atPoint (fst A A + snd A A) + c.atPoint (fst A A - snd A A) + 2 • c.atPoint 0 =
      2 • (c.atPoint (fst A A) + c.atPoint (snd A A)) := by
    apply Multiplicative.ofAdd.injective; apply newPicToLineBundleClass_injective
    apply (pullback_genericFiberι_bijective V' E' hUFD (A ⊗ A).hom).1
    let T := (Over.pullback b).obj (A ⊗ A)
    let x' : T ⟶ (Over.pullback b).obj A := (Over.pullback b).map (fst A A)
    let y' : T ⟶ (Over.pullback b).obj A := (Over.pullback b).map (snd A A)
    have h_eq := congrArg (fun d ↦ newPicToLineBundleClass T.left (Multiplicative.ofAdd d)) (h_par (T := T) x' y')
    have h_pull (d : New.Pic (A ⊗ A).left) :
        LineBundleClass.pullback ι₂ (newPicToLineBundleClass (A ⊗ A).left (Multiplicative.ofAdd d)) =
          newPicToLineBundleClass T.left (Multiplicative.ofAdd (d.pull ι₂)) := by
      obtain ⟨ν, M, rfl⟩ := d.exists_picClass_eq
      rw [newPicToLineBundleClass_picClass, New.Pic.pull_picClass, newPicToLineBundleClass_picClass, lineBundleToClass_pull]
    have h_at (g : A ⊗ A ⟶ A) (g' : T ⟶ (Over.pullback b).obj A) (hg : g'.left ≫ ι₁ = ι₂ ≫ g.left) :
        (c.pull ι₁).atPoint g' = (c.atPoint g).pull ι₂ := by
      rw [New.Pic.atPoint, New.Pic.atPoint, ← New.Pic.pull_comp, ← New.Pic.pull_comp, hg]
    have h_comm (g : A ⊗ A ⟶ A) : ((Over.pullback b).map g).left ≫ ι₁ = ι₂ ≫ g.left := pullback.lift_fst _ _ _
    have h_map_add (u v : A ⊗ A ⟶ A) :
        (Over.pullback b).map (u + v) = (Over.pullback b).map u + (Over.pullback b).map v := by
      delta New.pullbackAddObj; exact CategoryTheory.Functor.map_add' (Over.pullback b) u v
    have hx' : x' + y' = (Over.pullback b).map (fst A A + snd A A) := (h_map_add _ _).symm
    have h0' : (0 : T ⟶ (Over.pullback b).obj A) = (Over.pullback b).map 0 := by
      apply add_left_cancel (a := (Over.pullback b).map (0 : A ⊗ A ⟶ A))
      rw [add_zero, ← h_map_add, add_zero]
    have hneg' : -y' = (Over.pullback b).map (-snd A A) := by
      symm; apply eq_neg_of_add_eq_zero_right
      rw [show y' = (Over.pullback b).map (snd A A) from rfl, ← h_map_add, add_neg_cancel, ← h0']
    have hsub' : x' - y' = (Over.pullback b).map (fst A A - snd A A) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg', ← h_map_add]
    rw [h_at _ _ (by rw [hx', h_comm]), h_at _ _ (by rw [hsub', h_comm]),
      h_at _ _ (by rw [h0', h_comm]), h_at _ _ (h_comm (fst A A)), h_at _ _ (h_comm (snd A A)),
      ← map_nsmul, ← map_add, ← map_add, ← map_add, ← map_nsmul] at h_eq
    simpa only [← h_pull, ofAdd_add, ofAdd_nsmul, map_mul, map_pow] using h_eq
  intro T x y
  have h_lift := congrArg (New.Pic.pull (CartesianMonoidalCategory.lift x y).left) h_univ
  simp only [map_add, map_nsmul, New.Pic.atPoint, ← New.Pic.pull_comp, ← Over.comp_left] at h_lift
  simp only [AddMonObj.comp_add, AddGrpObj.comp_sub, AddMonObj.comp_zero, lift_fst, lift_snd] at h_lift
  exact h_lift

end NewLineBundleBridge
end Lib.AlgebraicGeometry.AbelianScheme
