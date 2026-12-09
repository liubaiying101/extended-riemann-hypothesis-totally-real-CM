module

public import Lib.BrumerStark.Selmer.Defs
import Lib.BrumerStark.Selmer.IdealAction
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite Generation of `SelmerModule F H S T`

Proves that `SelmerModule F H S T` is finitely generated over `ℤ` for arbitrary finite sets of
finite primes `S, T` of `F`, and that its base change `R ⊗[ℤ[G]] SelmerModule F H S T` is finite
over every `ℤ[G]`-algebra `R` (ported from salvage `SelmerModule.lean` and generalized to finite
`T`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra TensorProduct nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section SelmerFinite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

private lemma moduleFinite_int_addMonoidHom_of_fg {A : Type*} [AddCommGroup A]
    (hA : Module.Finite ℤ A) : Module.Finite ℤ (A →+ ℤ) := by
  obtain ⟨s, hs⟩ := hA
  let evalFin : (A →+ ℤ) →+ (s → ℤ) := ⟨⟨fun f x ↦ f x.1, rfl⟩, fun _ _ ↦ rfl⟩
  refine Module.Finite.of_injective evalFin.toIntLinearMap fun f g hfg ↦ AddMonoidHom.ext fun a ↦ ?_
  have ha : a ∈ Submodule.span ℤ (s : Set A) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ f x = g x) ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) ha
  exact fun x hx ↦ congr_fun hfg ⟨x, hx⟩

private lemma count_finset_prod {ι : Type*} (s : Finset ι) (v : HeightOneSpectrum (𝓞 H))
    (f : ι → FractionalIdeal (𝓞 H)⁰ H) (hf : ∀ i ∈ s, f i ≠ 0) :
    FractionalIdeal.count H v (∏ i ∈ s, f i) = ∑ i ∈ s, FractionalIdeal.count H v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FractionalIdeal.count_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      FractionalIdeal.count_mul H v (hf a (Finset.mem_insert_self a t))
        (Finset.prod_ne_zero_iff.mpr fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma moduleFinite_int_selmerModule_of_finset
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (U : Finset (HeightOneSpectrum (𝓞 H)))
    (hS_sub : ∀ w : HeightOneSpectrum (𝓞 H), w ∈ primesOverFinset F H S → w ∈ U)
    (hm_sub : ∀ w ∈ (smoothingModulusT F H T).support, w ∈ U)
    (hchoose_a : ∀ w : HeightOneSpectrum (𝓞 H), w ∉ U →
      ∃ a : smoothUnits F H T,
        FractionalIdeal.count H w (toFrac (rayHom (smoothingModulusT F H T) a)) = 1 ∧
        ∀ w' : HeightOneSpectrum (𝓞 H), w' ∉ U → w' ≠ w →
          FractionalIdeal.count H w' (toFrac (rayHom (smoothingModulusT F H T) a)) = 0) :
    Module.Finite ℤ (SelmerModule F H S T) := by
  classical
  let 𝔪 := smoothingModulusT F H T
  let U_units : Subgroup (smoothUnits F H T) :=
    { carrier := {u | ∀ w : HeightOneSpectrum (𝓞 H), w ∉ U →
        FractionalIdeal.count H w (toFrac (rayHom 𝔪 u)) = 0}
      one_mem' := fun w _ ↦ by rw [map_one, toFrac_one, FractionalIdeal.count_one]
      mul_mem' := fun hu₁ hu₂ w hw ↦ by
        rw [map_mul, toFrac_mul, FractionalIdeal.count_mul H w (toFrac_ne_zero _) (toFrac_ne_zero _),
          hu₁ w hw, hu₂ w hw, add_zero]
      inv_mem' := fun hu w hw ↦ by
        rw [map_inv, toFrac_inv, FractionalIdeal.count_inv, hu w hw, neg_zero] }
  have hU_sUnit : ∀ u : U_units, (u.1 : Hˣ) ∈ (U : Set (HeightOneSpectrum (𝓞 H))).unit H := by
    rintro ⟨u, hu⟩ w hw
    have hlog : -(w.valuation H (u.1 : H)).log = 0 := by
      have h := hu w (by simpa using hw)
      rwa [count_rayHom_eq_placeOrd] at h
    have hne : w.valuation H (u.1 : H) ≠ 0 := by simp
    set z := WithZero.unzero hne
    have hz : (z : WithZero (Multiplicative ℤ)) = w.valuation H (u.1 : H) := WithZero.coe_unzero hne
    change w.valuation H (u.1 : H) = 1
    rw [← hz] at hlog ⊢
    have hadd : Multiplicative.toAdd z = 0 := by
      change -(Multiplicative.toAdd z) = 0 at hlog; omega
    rw [show z = 1 from Multiplicative.toAdd.injective (hadd.trans toAdd_one.symm)]
    rfl
  let inclSUnit : Additive U_units →+ Additive ((U : Set (HeightOneSpectrum (𝓞 H))).unit H) :=
    MonoidHom.toAdditive ⟨⟨fun u ↦ ⟨u.1.1, hU_sUnit u⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hinj_sUnit : Function.Injective inclSUnit := fun a b hab ↦
    Additive.toMul.injective (Subtype.ext (Subtype.ext
      (congrArg (fun x : Additive ((U : Set (HeightOneSpectrum (𝓞 H))).unit H) ↦
        (Additive.toMul x).1) hab)))
  have : Module.Finite ℤ (Additive ((U : Set (HeightOneSpectrum (𝓞 H))).unit H)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hfg_hom : Module.Finite ℤ (Additive U_units →+ ℤ) :=
    moduleFinite_int_addMonoidHom_of_fg (Module.Finite.of_injective inclSUnit.toIntLinearMap hinj_sUnit)
  let res : (Additive (smoothUnits F H T) →+ ℤ) →+ (Additive U_units →+ ℤ) :=
    ⟨⟨fun φ ↦ φ.comp U_units.subtype.toAdditive, by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
  choose a_w ha_w₁ ha_w₀ using fun w : {w : HeightOneSpectrum (𝓞 H) // w ∉ U} ↦ hchoose_a w.1 w.2
  have hker_le : res.ker ≤ divisorFunctionals F H S T := by
    intro φ hφ
    have hφU : ∀ u : U_units, φ (Additive.ofMul u.1) = 0 := fun u ↦ by
      simpa [res] using DFunLike.congr_fun hφ (Additive.ofMul u)
    let c_φ : HeightOneSpectrum (𝓞 H) → ℤ := fun w ↦
      if hw : w ∈ U then 0 else φ (Additive.ofMul (a_w ⟨w, hw⟩))
    refine ⟨c_φ, fun w hw ↦ by simp [c_φ, hw.elim (hm_sub w) (hS_sub w)], AddMonoidHom.ext fun u ↦ ?_⟩
    set u₀ := Additive.toMul u
    let T_u : Finset (HeightOneSpectrum (𝓞 H)) :=
      (hasFiniteSupport_count_idealsPrimeToT T (rayHom 𝔪 u₀)).toFinset.filter (· ∉ U)
    let corr : smoothUnits F H T := ∏ w ∈ T_u.attach,
      if hw : w.1 ∈ U then 1 else (a_w ⟨w.1, hw⟩) ^ (-FractionalIdeal.count H w.1 (toFrac (rayHom 𝔪 u₀)))
    have hu'_mem : u₀ * corr ∈ U_units := by
      intro v hvU
      have hprod : toFrac (rayHom 𝔪 corr) = ∏ w ∈ T_u.attach,
          if hw : w.1 ∈ U then (1 : FractionalIdeal (𝓞 H)⁰ H)
          else toFrac (rayHom 𝔪 (a_w ⟨w.1, hw⟩)) ^
            (-FractionalIdeal.count H w.1 (toFrac (rayHom 𝔪 u₀))) := by
        dsimp only [corr, toFrac]; rw [map_prod]; push_cast
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        split_ifs <;> simp [map_zpow, Units.val_zpow_eq_zpow_val]
      have hcc : FractionalIdeal.count H v (toFrac (rayHom 𝔪 corr)) =
          -FractionalIdeal.count H v (toFrac (rayHom 𝔪 u₀)) := by
        rw [hprod, count_finset_prod _ v _ (fun w _ ↦ by
          split_ifs
          · exact one_ne_zero
          · exact zpow_ne_zero _ (toFrac_ne_zero _))]
        by_cases hvT : v ∈ T_u
        · rw [Finset.sum_eq_single ⟨v, hvT⟩]
          · rw [dite_eq_right hvU, FractionalIdeal.count_zpow, ha_w₁ ⟨v, hvU⟩, mul_one]
          · intro w _ hne; split_ifs with hwU
            · simp [FractionalIdeal.count_one]
            · rw [FractionalIdeal.count_zpow,
                ha_w₀ ⟨w.1, hwU⟩ v hvU (fun h ↦ hne (Subtype.ext h.symm)), mul_zero]
          · exact fun h ↦ absurd (Finset.mem_attach T_u ⟨v, hvT⟩) h
        · have hv0 : FractionalIdeal.count H v (toFrac (rayHom 𝔪 u₀)) = 0 := by
            by_contra hne0
            exact hvT (Finset.mem_filter.mpr
              ⟨(hasFiniteSupport_count_idealsPrimeToT T _).mem_toFinset.mpr hne0, hvU⟩)
          rw [hv0, neg_zero]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          split_ifs with hwU
          · simp [FractionalIdeal.count_one]
          · rw [FractionalIdeal.count_zpow, ha_w₀ ⟨w.1, hwU⟩ v hvU (fun h ↦ hvT (h ▸ w.2)), mul_zero]
      rw [map_mul, toFrac_mul, FractionalIdeal.count_mul H v (toFrac_ne_zero _) (toFrac_ne_zero _),
        hcc, add_neg_cancel]
    have h0 := hφU ⟨u₀ * corr, hu'_mem⟩
    have hu'_eq : Additive.ofMul (u₀ * corr) = u + ∑ w ∈ T_u.attach,
        if hw : w.1 ∈ U then 0
        else (-FractionalIdeal.count H w.1 (toFrac (rayHom 𝔪 u₀))) •
          Additive.ofMul (a_w ⟨w.1, hw⟩) := by
      rw [ofMul_mul]; refine congrArg (u + ·) ?_
      change Additive.ofMul (∏ w ∈ T_u.attach, _) = _
      rw [ofMul_prod]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp [ofMul_zpow]
    rw [hu'_eq, map_add, map_sum] at h0
    have hfin : (Function.support fun w : HeightOneSpectrum (𝓞 H) ↦
        c_φ w * FractionalIdeal.count H w (toFrac (rayHom 𝔪 u₀))).Finite :=
      (hasFiniteSupport_count_idealsPrimeToT T (rayHom 𝔪 u₀)).subset fun w hw h0 ↦ hw (by simp [h0])
    have hsub : hfin.toFinset ⊆ T_u := fun w hw ↦ by
      rw [Set.Finite.mem_toFinset, Function.mem_support] at hw
      exact Finset.mem_filter.mpr ⟨(hasFiniteSupport_count_idealsPrimeToT T _).mem_toFinset.mpr
        (fun h ↦ hw (by simp [h])), fun hU ↦ hw (by simp [c_φ, hU])⟩
    have hsum : ∑ w ∈ T_u.attach, φ (if hw : w.1 ∈ U then 0 else
        (-FractionalIdeal.count H w.1 (toFrac (rayHom 𝔪 u₀))) • Additive.ofMul (a_w ⟨w.1, hw⟩)) =
        -(mkDivisorFunctional F H T c_φ u) := by
      rw [mkDivisorFunctional_eq_comp_mkIdealDivisorFunctionalT]
      change _ = -(∑ᶠ w, c_φ w * FractionalIdeal.count H w (toFrac (rayHom 𝔪 u₀)))
      rw [finsum_eq_sum _ hfin,
        Finset.sum_subset hsub (fun w _ hw ↦ by by_contra hne; exact hw (hfin.mem_toFinset.mpr hne)),
        ← Finset.sum_attach (f := fun w ↦ c_φ w * FractionalIdeal.count H w (toFrac (rayHom 𝔪 u₀))),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hwU : w.1 ∉ U := (Finset.mem_filter.mp w.2).2
      simp only [hwU, ↓reduceDIte, map_zsmul, smul_eq_mul, c_φ]; ring
    rw [hsum] at h0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  have : Module.Finite ℤ res.range.toIntSubmodule := inferInstance
  let e_range : res.range.toIntSubmodule ≃ₗ[ℤ] res.range :=
    ⟨⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : Module.Finite ℤ res.range := Module.Finite.equiv e_range
  let qMap : res.range →+ SelmerCarrier F H S T :=
    { toFun := fun y ↦ QuotientAddGroup.mk y.2.choose
      map_zero' := (QuotientAddGroup.eq_zero_iff _).mpr
        (hker_le (by rw [AddMonoidHom.mem_ker]; exact (0 : res.range).2.choose_spec))
      map_add' := fun y₁ y₂ ↦ by
        symm; change QuotientAddGroup.mk (y₁.2.choose + y₂.2.choose) =
          QuotientAddGroup.mk (y₁ + y₂).2.choose
        rw [QuotientAddGroup.eq]; apply hker_le
        rw [AddMonoidHom.mem_ker, map_add, map_neg, map_add, y₁.2.choose_spec, y₂.2.choose_spec,
          (y₁ + y₂).2.choose_spec]
        exact neg_add_cancel (y₁.1 + y₂.1) }
  refine Module.Finite.of_surjective qMap.toIntLinearMap fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨⟨res φ, φ, rfl⟩, ?_⟩
  symm; change QuotientAddGroup.mk φ = QuotientAddGroup.mk (Exists.choose _)
  rw [QuotientAddGroup.eq]; apply hker_le
  rw [AddMonoidHom.mem_ker, map_add, map_neg, Exists.choose_spec (⟨φ, rfl⟩ : res φ ∈ res.range)]
  exact neg_add_cancel _

/-- `SelmerModule F H S T` is finitely generated over `ℤ`. -/
theorem moduleFinite_int_selmerModule (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Module.Finite ℤ (SelmerModule F H S T) := by
  classical
  let 𝔪 := smoothingModulusT F H T
  let : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  choose rep hrep using fun c : RayClassGroup 𝔪 ↦ rayClassMk_surjective 𝔪 c
  let U_rep : Finset (HeightOneSpectrum (𝓞 H)) :=
    Finset.univ.biUnion fun c : RayClassGroup 𝔪 ↦
      (hasFiniteSupport_count_idealsPrimeToT T (rep c)).toFinset
  let S_H_fin : Finset (HeightOneSpectrum (𝓞 H)) :=
    S.biUnion fun v ↦ (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 H) v.ne_bot)).toFinset
  let U : Finset (HeightOneSpectrum (𝓞 H)) := U_rep ∪ S_H_fin ∪ 𝔪.support
  refine moduleFinite_int_selmerModule_of_finset S T U ?_ (fun _ hw ↦ Finset.mem_union_right _ hw) ?_
  · rintro w ⟨v, hvS, hv⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvS,
      (Set.Finite.mem_toFinset _).mpr (Ideal.dvd_iff_le.mpr
        (Ideal.map_le_of_le_comap (le_of_eq (Ideal.over_def w.asIdeal v.asIdeal))))⟩))
  · intro w hwU
    have hw_nsupp : w ∉ 𝔪.support := fun h ↦ hwU (Finset.mem_union_right _ h)
    let pw : idealsPrimeTo 𝔪 := ⟨w.unitOfPrime H, mem_idealsAway_iff.mpr fun v hv ↦ by
      rw [coe_unitOfPrime,
        FractionalIdeal.count_maximal_coprime H v (show w ≠ v from fun h ↦ hw_nsupp (h ▸ hv))]⟩
    let c := (rayClassMk 𝔪 pw)⁻¹
    have hprod : rayClassMk 𝔪 (pw * rep c) = 1 := by rw [map_mul, hrep c, mul_inv_cancel]
    obtain ⟨x, hx_congr, hx_id⟩ := mem_ray_iff.mp (rayClassMk_eq_one_iff.mp hprod)
    have hco : toFrac (rayHom 𝔪 ⟨x, mem_congruenceSubgroup.mpr hx_congr⟩) =
        toFrac pw * toFrac (rep c) := by
      rw [toFrac_rayHom]
      exact congrArg (fun z : (FractionalIdeal (𝓞 H)⁰ H)ˣ ↦ (z : FractionalIdeal (𝓞 H)⁰ H)) hx_id
    have hrep0 : ∀ v, v ∉ U → FractionalIdeal.count H v (toFrac (rep c)) = 0 := fun v hvU ↦ by
      by_contra hne
      exact hvU (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, (Set.Finite.mem_toFinset _).mpr hne⟩)))
    refine ⟨⟨x, mem_congruenceSubgroup.mpr hx_congr⟩, ?_, fun w' hw'U hne ↦ ?_⟩
    · rw [hco, FractionalIdeal.count_mul H w (toFrac_ne_zero _) (toFrac_ne_zero _),
        show FractionalIdeal.count H w (toFrac pw) = 1 from by
          change FractionalIdeal.count H w (w.unitOfPrime H : FractionalIdeal (𝓞 H)⁰ H) = 1
          rw [coe_unitOfPrime, FractionalIdeal.count_self],
        hrep0 w hwU, add_zero]
    · rw [hco, FractionalIdeal.count_mul H w' (toFrac_ne_zero _) (toFrac_ne_zero _),
        show FractionalIdeal.count H w' (toFrac pw) = 0 from by
          change FractionalIdeal.count H w' (w.unitOfPrime H : FractionalIdeal (𝓞 H)⁰ H) = 0
          rw [coe_unitOfPrime, FractionalIdeal.count_maximal_coprime H w' hne.symm],
        hrep0 w' hw'U, add_zero]

instance instModuleFiniteIntSelmerModule (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    Module.Finite ℤ (SelmerModule F H S T) :=
  moduleFinite_int_selmerModule S T

/-- Base change of a `ℤ`-finitely-generated `ℤ[G]`-module to any `ℤ[G]`-algebra `R` is finite. -/
theorem moduleFinite_tensor_of_moduleFinite_int {G R M : Type*} [CommGroup G] [CommRing R]
    [AddCommGroup M] [Module (MonoidAlgebra ℤ G) M] [Algebra (MonoidAlgebra ℤ G) R]
    (hM : Module.Finite ℤ M) :
    Module.Finite R (TensorProduct (MonoidAlgebra ℤ G) R M) := by
  classical
  obtain ⟨s, hs⟩ := hM
  refine ⟨⟨s.image (fun m ↦ (1 : R) ⊗ₜ[MonoidAlgebra ℤ G] m), ?_⟩⟩
  rw [Submodule.eq_top_iff']; intro x
  induction x using TensorProduct.inductionOn with
  | tmul r m =>
    rw [show r ⊗ₜ[MonoidAlgebra ℤ G] m = r • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] m) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    refine Submodule.smul_mem _ r ?_
    have hm : m ∈ Submodule.span ℤ (s : Set M) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun n y _ hy ↦ ?_) hm
    · exact fun y hy ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    · have hnz : (1 : R) ⊗ₜ[MonoidAlgebra ℤ G] (n • y) =
          (n : R) • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] y) := by
        calc (1 : R) ⊗ₜ[MonoidAlgebra ℤ G] (n • y)
            = ((n : ℤ) • (1 : R)) ⊗ₜ[MonoidAlgebra ℤ G] y := by
                rw [← Int.cast_smul_eq_zsmul (MonoidAlgebra ℤ G) n y, ← TensorProduct.smul_tmul]
                simp [Algebra.smul_def]
          _ = (n : R) • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] y) := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, zsmul_eq_mul, mul_one]
      rw [hnz]; exact Submodule.smul_mem _ (n : R) hy
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂

/-- `R ⊗[ℤ[G]] SelmerModule F H S T` is finite over any `ℤ[G]`-algebra `R`. -/
instance instModuleFiniteTensorSelmer [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (R : Type*) [CommRing R] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R] :
    Module.Finite R (TensorProduct (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R (SelmerModule F H S T)) :=
  moduleFinite_tensor_of_moduleFinite_int (moduleFinite_int_selmerModule S T)

end SelmerFinite

end Lib.BrumerStark
