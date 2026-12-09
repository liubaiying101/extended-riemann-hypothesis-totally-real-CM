module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat
import TauCeti.RingTheory.StrictHenselization.Noetherian

/-!
# Base Commutative-Algebra Lemmas for Cusp Smoothness Descent

Contains `tensor_etale_finite` (base-change of étale finite algebras along `TensorProduct`)
and `quot_isRegularRing_strictHenselization` (regularity and characteristic-zero descent for
`A_sh ⧸ (f)` along the strict Henselization).
-/

@[expose] public section

noncomputable section

open TauCeti

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma tensor_etale_finite {R A Rf Sf : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing Rf] [Algebra R Rf] [CommRing Sf] [Algebra R Sf] [Algebra Rf Sf]
    [IsScalarTower R Rf Sf] [Algebra.Etale Rf Sf] [Module.Finite Rf Sf] :
    let Af := TensorProduct R A Rf
    let SfA := TensorProduct R A Sf
    let φ : Af →ₐ[A] SfA :=
      Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft)
        ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := Sf)).comp
          (IsScalarTower.toAlgHom R Rf Sf)) (fun _ _ ↦ Commute.all _ _)
    let _ : Algebra Af SfA := φ.toRingHom.toAlgebra
    IsScalarTower A Af SfA ∧ Algebra.Etale Af SfA ∧ Module.Finite Af SfA := by
  intro Af SfA φ _
  have hst : IsScalarTower A Af SfA := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let _ : Algebra Rf Af :=
    (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := Rf)).toRingHom.toAlgebra
  have _ : IsScalarTower R Rf Af := IsScalarTower.of_algebraMap_eq fun r ↦
    ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := Rf)).commutes r).symm
  let _ : Algebra Rf SfA := (φ.toRingHom.comp (algebraMap Rf Af)).toAlgebra
  have _ : IsScalarTower Rf Af SfA := IsScalarTower.of_algebraMap_eq' rfl
  have hRf_SfA : ∀ s : Rf, algebraMap Rf SfA s = 1 ⊗ₜ[R] algebraMap Rf Sf s := fun s ↦ by
    change φ (1 ⊗ₜ[R] s) = 1 ⊗ₜ[R] algebraMap Rf Sf s
    dsimp only [φ]
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply]
    change (1 : SfA) * (1 ⊗ₜ[R] algebraMap Rf Sf s) = _
    rw [one_mul]
  let inclSf : Sf →ₐ[Rf] SfA :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := Sf)).toRingHom
      commutes' := fun s ↦ (hRf_SfA s).symm }
  let fwdRf : TensorProduct Rf Af Sf →ₐ[Rf] SfA :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom Rf Af SfA) inclSf (fun _ _ ↦ Commute.all _ _)
  let fwd : TensorProduct Rf Af Sf →ₐ[Af] SfA :=
    { toRingHom := fwdRf.toRingHom
      commutes' := fun x ↦ by change fwdRf (x ⊗ₜ[Rf] 1) = algebraMap Af SfA x; simp [fwdRf] }
  let bwdL : A →ₐ[R] TensorProduct Rf Af Sf :=
    { toRingHom := ((Algebra.TensorProduct.includeLeft (R := Rf) (S := Rf) (A := Af)
        (B := Sf)).toRingHom).comp
          (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := Rf)).toRingHom
      commutes' := fun r ↦ by
        change ((algebraMap R A r ⊗ₜ[R] (1 : Rf)) ⊗ₜ[Rf] (1 : Sf)) =
          (algebraMap R Af r) ⊗ₜ[Rf] (1 : Sf)
        rw [← Algebra.TensorProduct.algebraMap_apply (R := R) (S := R) (A := A) (B := Rf) r] }
  let bwdR : SfA →ₐ[R] TensorProduct Rf Af Sf :=
    Algebra.TensorProduct.lift bwdL
      ((Algebra.TensorProduct.includeRight (R := Rf) (A := Af) (B := Sf)).restrictScalars R)
      (fun _ _ ↦ Commute.all _ _)
  let bwd : SfA →ₐ[Af] TensorProduct Rf Af Sf :=
    { toRingHom := bwdR.toRingHom
      commutes' := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a s =>
          have hφ_as : φ (a ⊗ₜ[R] s) = a ⊗ₜ[R] algebraMap Rf Sf s := by
            dsimp only [φ]
            rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
              AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
              IsScalarTower.coe_toAlgHom', Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          change bwdR (φ (a ⊗ₜ[R] s)) = (a ⊗ₜ[R] s) ⊗ₜ[Rf] 1
          rw [hφ_as]
          dsimp only [bwdR]
          rw [Algebra.TensorProduct.lift_tmul]
          change ((a ⊗ₜ[R] (1 : Rf)) ⊗ₜ[Rf] 1) * ((1 : Af) ⊗ₜ[Rf] algebraMap Rf Sf s) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            Algebra.algebraMap_eq_smul_one s, ← TensorProduct.smul_tmul, Algebra.smul_def]
          change ((1 ⊗ₜ[R] s) * (a ⊗ₜ[R] (1 : Rf))) ⊗ₜ[Rf] 1 = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        | add x y hx hy =>
          have h1 : bwdR (algebraMap Af SfA (x + y)) =
              bwdR (algebraMap Af SfA x) + bwdR (algebraMap Af SfA y) := by rw [map_add, map_add]
          change bwdR (algebraMap Af SfA (x + y)) = algebraMap Af (TensorProduct Rf Af Sf) (x + y)
          rw [h1, map_add]; exact congrArg₂ (· + ·) hx hy }
  have e_fwd_bwd : ∀ z, fwd (bwd z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      change fwdRf (((a ⊗ₜ[R] (1 : Rf)) ⊗ₜ[Rf] 1) * ((1 : Af) ⊗ₜ[Rf] s)) = a ⊗ₜ[R] s
      dsimp only [fwdRf]
      rw [map_mul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      have h1 : (IsScalarTower.toAlgHom Rf Af SfA) (a ⊗ₜ[R] 1) = a ⊗ₜ[R] 1 := by
        change φ (a ⊗ₜ[R] 1) = _
        dsimp only [φ]
        rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply, map_one,
          mul_one]
      have h2 : (IsScalarTower.toAlgHom Rf Af SfA) 1 = (1 : SfA) := map_one _
      change (IsScalarTower.toAlgHom Rf Af SfA (a ⊗ₜ[R] 1) * inclSf 1) *
        (IsScalarTower.toAlgHom Rf Af SfA 1 * inclSf s) = a ⊗ₜ[R] s
      rw [h1, h2, map_one, mul_one, one_mul]
      change (a ⊗ₜ[R] (1 : Sf)) * (1 ⊗ₜ[R] s) = a ⊗ₜ[R] s
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have e_bwd_fwd : ∀ z, bwd (fwd z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x s =>
      change bwd (algebraMap Af SfA x * (1 ⊗ₜ[R] s)) = x ⊗ₜ[Rf] s
      rw [map_mul, AlgHom.commutes]
      have hb1 : bwd (1 ⊗ₜ[R] s) = (1 : Af) ⊗ₜ[Rf] s := by
        change bwdR (1 ⊗ₜ[R] s) = _
        dsimp only [bwdR]
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rfl
      rw [hb1, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  let e : TensorProduct Rf Af Sf ≃ₐ[Af] SfA :=
    AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext e_fwd_bwd) (AlgHom.ext e_bwd_fwd)
  have _ : Algebra.Etale Af (TensorProduct Rf Af Sf) := Algebra.Etale.baseChange Rf Sf Af
  have _ : Module.Finite Af (TensorProduct Rf Af Sf) := inferInstance
  exact ⟨hst, Algebra.Etale.of_equiv e, Module.Finite.equiv e.toLinearEquiv⟩

lemma quot_isRegularRing_strictHenselization (L Ω : Type) [CommRing L]
    [IsRegularLocalRing L] [Field Ω] [Algebra L Ω] [IsLocalHom (algebraMap L Ω)]
    {f₀ : L} (hf₀_mem : f₀ ∈ IsLocalRing.maximalIdeal L) (hf₀_ne : f₀ ≠ 0)
    (hreg : IsRegularRing (L ⧸ Ideal.span {f₀})) (hchar : CharZero (L ⧸ Ideal.span {f₀})) :
    let A_sh := ↑(StrictHenselization.algebra L Ω)
    let f_sh := algebraMap L A_sh f₀
    IsRegularRing (A_sh ⧸ Ideal.span {f_sh}) ∧ CharZero (A_sh ⧸ Ideal.span {f_sh}) ∧
      f_sh ∈ nonZeroDivisors A_sh := by
  intro A_sh f_sh
  have _ : IsNoetherianRing A_sh := StrictHenselization.isNoetherianRing L Ω
  let I : Ideal L := Ideal.span {f₀}
  let J : Ideal A_sh := Ideal.span {f_sh}
  have hI_le : I ≤ IsLocalRing.maximalIdeal L := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_mem)
  have hJ_le : J ≤ IsLocalRing.maximalIdeal A_sh := by
    rw [Ideal.span_le, Set.singleton_subset_iff, StrictHenselization.maximalIdeal_eq_map L Ω]
    exact Ideal.mem_map_of_mem _ hf₀_mem
  have hI_ne : I ≠ ⊤ := fun h ↦ (Ideal.IsMaximal.ne_top inferInstance) (top_unique (h ▸ hI_le))
  have hJ_ne : J ≠ ⊤ := fun h ↦ (Ideal.IsMaximal.ne_top inferInstance) (top_unique (h ▸ hJ_le))
  have _ : Nontrivial (L ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  have _ : Nontrivial (A_sh ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
  have _ : IsLocalRing (L ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have _ : IsLocalRing (A_sh ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have _ : IsRegularLocalRing (L ⧸ I) := IsRegularLocalRing.of_isRegularRing_of_isLocalRing (L ⧸ I)
  have _ : IsNoetherianRing (A_sh ⧸ J) := inferInstance
  let _ : Algebra (L ⧸ I) (A_sh ⧸ J) :=
    (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp (algebraMap L A_sh)) (fun x hx ↦ by
      simp only [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have hJI : J = I.map (algebraMap L A_sh) := by
        dsimp only [J, I, f_sh]; rw [Ideal.map_span, Set.image_singleton]
      rw [hJI]; exact Ideal.mem_map_of_mem _ hx)).toAlgebra
  have _ : IsScalarTower L (L ⧸ I) (A_sh ⧸ J) := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let fwd : TensorProduct L (L ⧸ I) A_sh →ₐ[L ⧸ I] A_sh ⧸ J :=
    Algebra.TensorProduct.lift (Algebra.ofId (L ⧸ I) (A_sh ⧸ J))
      (Ideal.Quotient.mkₐ L J) (fun _ _ ↦ Commute.all _ _)
  let bwd_hom : A_sh →+* TensorProduct L (L ⧸ I) A_sh :=
    (Algebra.TensorProduct.includeRight (R := L) (A := L ⧸ I) (B := A_sh)).toRingHom
  let bwd_ring : A_sh ⧸ J →+* TensorProduct L (L ⧸ I) A_sh :=
    Ideal.Quotient.lift J bwd_hom (fun y hy ↦ by
      change (1 : L ⧸ I) ⊗ₜ[L] y = 0
      rw [Ideal.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      change (1 : L ⧸ I) ⊗ₜ[L] (algebraMap L A_sh f₀ * c) = 0
      rw [← Algebra.smul_def f₀ c, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        show (algebraMap L (L ⧸ I) f₀ : L ⧸ I) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f₀)),
        TensorProduct.zero_tmul])
  let bwd : A_sh ⧸ J →ₐ[L ⧸ I] TensorProduct L (L ⧸ I) A_sh :=
    { toRingHom := bwd_ring
      commutes' := fun q ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change bwd_ring (Ideal.Quotient.mk J (algebraMap L A_sh r)) = (Ideal.Quotient.mk I r) ⊗ₜ[L] 1
        simp only [bwd_ring, Ideal.Quotient.lift_mk, bwd_hom, Algebra.TensorProduct.includeRight_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [Algebra.algebraMap_eq_smul_one r, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
        rfl }
  let e_quot : TensorProduct L (L ⧸ I) A_sh ≃ₐ[L ⧸ I] A_sh ⧸ J :=
    AlgEquiv.ofAlgHom fwd bwd
      (AlgHom.ext fun q ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        simp [fwd, bwd, bwd_ring, bwd_hom])
      (AlgHom.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul q a =>
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hb := AlgHom.commutes bwd (Ideal.Quotient.mk I r)
          change bwd (fwd ((Ideal.Quotient.mk I r) ⊗ₜ[L] a)) = (Ideal.Quotient.mk I r) ⊗ₜ[L] a
          dsimp only [fwd]
          change bwd (fwd ((Ideal.Quotient.mk I r) ⊗ₜ[L] a)) = (Ideal.Quotient.mk I r) ⊗ₜ[L] a
          dsimp only [fwd]
          rw [Algebra.TensorProduct.lift_tmul, map_mul]
          change bwd (algebraMap (L ⧸ I) (A_sh ⧸ J) (Ideal.Quotient.mk I r)) *
            bwd (Ideal.Quotient.mk J a) = (Ideal.Quotient.mk I r) ⊗ₜ[L] a
          rw [hb, Algebra.TensorProduct.algebraMap_apply]
          change ((Ideal.Quotient.mk I r) ⊗ₜ[L] 1) * (1 ⊗ₜ[L] a) = (Ideal.Quotient.mk I r) ⊗ₜ[L] a
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add x y hx hy => rw [map_add, map_add, hx, hy])
  have _ : Module.Flat (L ⧸ I) (TensorProduct L (L ⧸ I) A_sh) := Module.Flat.baseChange L (L ⧸ I) A_sh
  have _ : Module.Flat (L ⧸ I) (A_sh ⧸ J) := Module.Flat.of_linearEquiv e_quot.symm.toLinearEquiv
  have hmax_LI : IsLocalRing.maximalIdeal (L ⧸ I) = (IsLocalRing.maximalIdeal L).map (Ideal.Quotient.mk I) := by
    refine (IsLocalRing.eq_maximalIdeal ?_).symm
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ IsLocalRing.maximalIdeal L := by
      rw [Ideal.mk_ker]; exact hI_le
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker
  have hmax_AJ : IsLocalRing.maximalIdeal (A_sh ⧸ J) = (IsLocalRing.maximalIdeal A_sh).map (Ideal.Quotient.mk J) := by
    refine (IsLocalRing.eq_maximalIdeal ?_).symm
    have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ IsLocalRing.maximalIdeal A_sh := by
      rw [Ideal.mk_ker]; exact hJ_le
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hker
  have hmap_max : Ideal.map (algebraMap (L ⧸ I) (A_sh ⧸ J)) (IsLocalRing.maximalIdeal (L ⧸ I)) =
      IsLocalRing.maximalIdeal (A_sh ⧸ J) := by
    rw [hmax_LI, hmax_AJ, Ideal.map_map,
      show (algebraMap (L ⧸ I) (A_sh ⧸ J)).comp (Ideal.Quotient.mk I) =
        (Ideal.Quotient.mk J).comp (algebraMap L A_sh) from rfl,
      ← Ideal.map_map, ← StrictHenselization.maximalIdeal_eq_map L Ω]
  let _ : IsRegularLocalRing (A_sh ⧸ J) :=
    IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq hmap_max
  have _ : IsLocalHom (algebraMap (L ⧸ I) (A_sh ⧸ J)) := by
    refine ⟨fun x hx ↦ ?_⟩
    by_contra hnx
    have hx_m : x ∈ IsLocalRing.maximalIdeal (L ⧸ I) := (IsLocalRing.mem_maximalIdeal _).mpr hnx
    have hx_mA : algebraMap (L ⧸ I) (A_sh ⧸ J) x ∈ IsLocalRing.maximalIdeal (A_sh ⧸ J) := by
      rw [← hmap_max]; exact Ideal.mem_map_of_mem _ hx_m
    exact (IsLocalRing.mem_maximalIdeal _).mp hx_mA hx
  have _ : Module.FaithfullyFlat (L ⧸ I) (A_sh ⧸ J) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have _ : FaithfulSMul (L ⧸ I) (A_sh ⧸ J) := Module.FaithfullyFlat.faithfulSMul
  have hinj : Function.Injective (algebraMap (L ⧸ I) (A_sh ⧸ J)) :=
    FaithfulSMul.algebraMap_injective (L ⧸ I) (A_sh ⧸ J)
  have hchar_AJ : CharZero (A_sh ⧸ J) :=
    ⟨fun a b hab ↦ Nat.cast_injective (hinj (by simpa using hab))⟩
  have hnzd : f_sh ∈ nonZeroDivisors A_sh := by
    have _ : IsLocalHom (algebraMap L A_sh) := StrictHenselization.isLocalHom_algebraMap L Ω
    have _ : Module.FaithfullyFlat L A_sh := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have _ : FaithfulSMul L A_sh := Module.FaithfullyFlat.faithfulSMul
    have hinjLA : Function.Injective (algebraMap L A_sh) :=
      FaithfulSMul.algebraMap_injective L A_sh
    have hreg_A : IsRegularLocalRing A_sh :=
      IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq (StrictHenselization.maximalIdeal_eq_map L Ω).symm
    have _ : IsDomain A_sh := IsRegularLocalRing.isDomain
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 ↦ hf₀_ne (hinjLA (by simpa [f_sh] using h0)))
  change IsRegularRing (A_sh ⧸ J) ∧ CharZero (A_sh ⧸ J) ∧ f_sh ∈ nonZeroDivisors A_sh
  exact ⟨TauCeti.isRegularRing_of_isRegularLocalRing, hchar_AJ, hnzd⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
