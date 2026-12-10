module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.Henselian.FiniteDecomposition

/-!
# Kummer Splitting at Cusp Points via Local Purity and Tate Uniformization

Let `(A, 𝔪)` be a strictly henselian `2`-dimensional regular local ring with regular divisor
`f ∈ 𝔪` (`A / (f)` a DVR of characteristic `0`), `M' ≥ 5` invertible in `A`, `E / A` an elliptic
curve with `c₄, c₆ ∈ Aˣ` and `Δ = u_Δ · f^w`, and `S_f` a finite étale `A_f`-algebra satisfying the
`Y₁(M')` moduli rationality property (`E(Ω)[M'] ⊆ E(K)` forces `S_f → Ω` to land in `K`).

We show that the integral closure `C` of `A` in `S_f` is a finite product of standard tame covers
along `f` (`TauCeti.IsFiniteProductOfStandardTameCovers A C f`).
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open TauCeti IsLocalRing Polynomial
open scoped TensorProduct

private lemma dvr_maximalIdeal_eq_span {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} (hx : Irreducible x) :
    maximalIdeal R = Ideal.span {x} := by
  refine le_antisymm (fun y hy ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr
    ((mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hx.not_isUnit)))
  by_cases hy0 : y = 0
  · subst hy0; exact Ideal.zero_mem _
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hx
  rcases n with _ | n
  · exfalso; rw [pow_zero, mul_one] at hy
    exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hy) u.isUnit
  · rw [Ideal.mem_span_singleton]
    exact ⟨(u : R) * x ^ n, by ring⟩

private lemma dvr_irreducible_of_maximalIdeal_eq_span {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} (hspan : maximalIdeal R = Ideal.span {x}) :
    Irreducible x := by
  have hx_mem : x ∈ maximalIdeal R := hspan ▸ Ideal.mem_span_singleton_self x
  have hnx : ¬IsUnit x := mem_nonunits_iff.mp ((mem_maximalIdeal x).mp hx_mem)
  refine ⟨hnx, fun a b hab ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have ha : a ∈ maximalIdeal R := (mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hnot.1)
  have hb : b ∈ maximalIdeal R := (mem_maximalIdeal b).mpr (mem_nonunits_iff.mpr hnot.2)
  rw [hspan, Ideal.mem_span_singleton] at ha hb
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
  have hx0 : x ≠ 0 := fun h ↦ by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hmem : ϖ ∈ Ideal.span {x} := hspan ▸ (mem_maximalIdeal ϖ).mpr (mem_nonunits_iff.mpr hϖ.not_isUnit)
    rw [h, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    exact hϖ.ne_zero hmem
  have h1 : x * (1 - x * (u * v)) = 0 := by linear_combination hab
  have hunit : IsUnit x := isUnit_iff_exists_inv.mpr
    ⟨u * v, sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx0) |>.symm⟩
  exact hnx hunit

lemma adicCompletion_irreducible_map (V₁ : Type) [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] {x : V₁} (hx : Irreducible x) :
    Irreducible (algebraMap V₁ (AdicCompletion (maximalIdeal V₁) V₁) x) := by
  have : IsLocalRing (AdicCompletion (maximalIdeal V₁) V₁) :=
    TauCeti.AdicCompletion.isLocalRing_of_le (le_rfl : maximalIdeal V₁ ≤ maximalIdeal V₁)
      (IsNoetherian.noetherian _)
  apply dvr_irreducible_of_maximalIdeal_eq_span
  rw [TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le (le_rfl : maximalIdeal V₁ ≤ maximalIdeal V₁)
    (IsNoetherian.noetherian _), dvr_maximalIdeal_eq_span hx, Ideal.map_span, Set.image_singleton]

lemma dvr_inj_of_irreducible_map {R S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] (φ : R →+* S) {x : R}
    (hx : Irreducible x) (hx0 : φ x ≠ 0) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha; by_contra ha0
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hx
  rw [map_mul, map_pow] at ha
  rcases mul_eq_zero.mp ha with hu | hxn
  · exact (u.map φ.toMonoidHom).ne_zero hu
  · exact hx0 (eq_zero_of_pow_eq_zero hxn)

private lemma exists_maximal_of_residue_tensor (V₁ V B₁ kV₁ kV kq₁ : Type)
    [CommRing V₁] [CommRing V] [CommRing B₁] [Field kV₁] [Field kV] [Field kq₁]
    [Algebra V₁ V] [Algebra V₁ B₁] [Algebra V₁ kV₁] [Algebra kV₁ kV] [Algebra kV₁ kq₁]
    [Algebra V kV] [Algebra B₁ kq₁] [Algebra V₁ kV] [Algebra V₁ kq₁]
    [IsScalarTower V₁ V kV] [IsScalarTower V₁ B₁ kq₁]
    [IsScalarTower V₁ kV₁ kV] [IsScalarTower V₁ kV₁ kq₁]
    (hV : Function.Surjective (algebraMap V kV)) (hB : Function.Surjective (algebraMap B₁ kq₁))
    (q₁ : Ideal B₁) [q₁.IsMaximal] (hq₁ : ∀ b : B₁, algebraMap B₁ kq₁ b = 0 ↔ b ∈ q₁) :
    ∃ M : Ideal (V ⊗[V₁] B₁),
      M.IsMaximal ∧ M.comap Algebra.TensorProduct.includeRight.toRingHom = q₁ := by
  let φV : V →ₐ[V₁] kV := IsScalarTower.toAlgHom V₁ V kV
  let φB : B₁ →ₐ[V₁] kq₁ := IsScalarTower.toAlgHom V₁ B₁ kq₁
  let ψ : V ⊗[V₁] B₁ →ₐ[V₁] kV ⊗[kV₁] kq₁ :=
    (Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft : kV →ₐ[kV₁] kV ⊗[kV₁] kq₁).restrictScalars V₁)
      ((Algebra.TensorProduct.includeRight : kq₁ →ₐ[kV₁] kV ⊗[kV₁] kq₁).restrictScalars V₁)
      fun _ _ ↦ Commute.all _ _).comp (Algebra.TensorProduct.map φV φB)
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨v, rfl⟩ := hV a; obtain ⟨r, rfl⟩ := hB b
      exact ⟨v ⊗ₜ[V₁] r, by simp [ψ, φV, φB]⟩
    | add _ _ hx hy => obtain ⟨u, hu⟩ := hx; obtain ⟨w, hw⟩ := hy; exact ⟨u + w, by simp [hu, hw]⟩
  have _ : Module.Free kV₁ kV := Module.Free.of_divisionRing kV₁ kV
  have _ : Module.Free kV₁ kq₁ := Module.Free.of_divisionRing kV₁ kq₁
  have _ : Nontrivial (kV ⊗[kV₁] kq₁) := inferInstance
  obtain ⟨𝔪₀, h𝔪₀⟩ := Ideal.exists_maximal (kV ⊗[kV₁] kq₁)
  let M := 𝔪₀.comap ψ.toRingHom
  have hM : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hψ_surj
  refine ⟨M, hM, ?_⟩
  have hle : q₁ ≤ M.comap Algebra.TensorProduct.includeRight.toRingHom := fun b hb ↦ by
    show ψ (1 ⊗ₜ[V₁] b) ∈ 𝔪₀
    have hpb : φB b = 0 := (hq₁ b).mpr hb
    simp [ψ, hpb]
  exact (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.comap_ne_top _ hM.ne_top) hle).symm

private lemma exists_maximal_tensor_under_eq (V₁ : Type) [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] (B₁ : Type) [CommRing B₁] [Algebra V₁ B₁]
    (q₁ : Ideal B₁) [q₁.IsMaximal] (hq₁ : q₁.under V₁ = maximalIdeal V₁) :
    ∃ M : Ideal (AdicCompletion (maximalIdeal V₁) V₁ ⊗[V₁] B₁),
      M.IsMaximal ∧ M.comap Algebra.TensorProduct.includeRight.toRingHom = q₁ := by
  let V := AdicCompletion (maximalIdeal V₁) V₁
  let f₁ : V₁ →+* q₁.ResidueField := algebraMap V₁ q₁.ResidueField
  have hf₁ : IsLocalHom f₁ := ⟨fun a ha ↦ by
    by_contra hna
    have ham : a ∈ maximalIdeal V₁ := (mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr hna)
    have haq : algebraMap V₁ B₁ a ∈ q₁ := by
      rw [← hq₁, Ideal.under_def, Ideal.mem_comap] at ham
      exact ham
    have hz : f₁ a = 0 := by
      rw [show f₁ a = algebraMap B₁ q₁.ResidueField (algebraMap V₁ B₁ a) from
        IsScalarTower.algebraMap_apply V₁ B₁ q₁.ResidueField a, Ideal.algebraMap_residueField_eq_zero]
      exact haq
    exact ha.ne_zero hz⟩
  have _ : IsLocalHom (algebraMap V₁ V) :=
    ⟨IsLocalHom.map_nonunit (f := algebraMap V₁ V)⟩
  let a1 : Algebra (ResidueField V₁) q₁.ResidueField := (IsLocalRing.ResidueField.lift f₁).toAlgebra
  let a2 : Algebra (ResidueField V₁) (ResidueField V) :=
    (IsLocalRing.ResidueField.map (algebraMap V₁ V)).toAlgebra
  have hcomp₁ : (IsLocalRing.ResidueField.lift f₁).comp (residue V₁) = f₁ :=
    IsLocalRing.ResidueField.lift_comp_residue f₁
  have hcompV : (IsLocalRing.ResidueField.map (algebraMap V₁ V)).comp (residue V₁) =
      (residue V).comp (algebraMap V₁ V) :=
    IsLocalRing.ResidueField.map_comp_residue _
  have st1 : @IsScalarTower V₁ (ResidueField V₁) q₁.ResidueField _ a1.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq V₁ (ResidueField V₁) q₁.ResidueField _ _ _ _ a1 _
      fun a ↦ (DFunLike.congr_fun hcomp₁ a).symm
  have st2 : @IsScalarTower V₁ (ResidueField V₁) (ResidueField V) _ a2.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq V₁ (ResidueField V₁) (ResidueField V) _ _ _ _ a2 _
      fun a ↦ (DFunLike.congr_fun hcompV a).symm
  have st3 : IsScalarTower V₁ V (ResidueField V) := .of_algebraMap_eq fun _ ↦ rfl
  exact @exists_maximal_of_residue_tensor V₁ V B₁ (ResidueField V₁) (ResidueField V)
    q₁.ResidueField _ _ _ _ _ _ _ _ _ a2 a1 _ _ _ _ st3 _ st2 st1
    residue_surjective (Ideal.algebraMap_residueField_surjective q₁) q₁ inferInstance
    (fun _ ↦ Ideal.algebraMap_residueField_eq_zero)

/-- Given `V₁` a DVR, `V` its completion, `B₁` finite torsion-free over `V₁`, `D = (B₁)_{q₁}` a
DVR, and `W / V` a complete DVR preserving `x` such that every field factor of
`Frac(V) ⊗_V D_V` (for a finite local `V`-quotient `D_V` of `V ⊗_{V₁} B₁` lying over `q₁`)
embeds `Frac(V)`-linearly into `Frac(W)`, the uniformizer `x` stays irreducible in `D`. -/
lemma dvr_ramification_one_of_splits (V₁ : Type) [CommRing V₁] [IsDomain V₁]
    [IsDiscreteValuationRing V₁] {x : V₁} (hx : Irreducible x)
    (B₁ : Type) [CommRing B₁] [IsDomain B₁] [Algebra V₁ B₁] [Module.Finite V₁ B₁]
    [Module.IsTorsionFree V₁ B₁]
    (q₁ : Ideal B₁) [q₁.IsMaximal] (hq₁ : q₁.under V₁ = maximalIdeal V₁)
    (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra B₁ D] [IsLocalization.AtPrime D q₁] [Algebra V₁ D] [IsScalarTower V₁ B₁ D]
    [IsLocalHom (algebraMap V₁ D)]
    (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Algebra (AdicCompletion (maximalIdeal V₁) V₁) W]
    [Algebra (FractionRing (AdicCompletion (maximalIdeal V₁) V₁)) (FractionRing W)]
    [IsScalarTower (AdicCompletion (maximalIdeal V₁) V₁)
      (FractionRing (AdicCompletion (maximalIdeal V₁) V₁)) (FractionRing W)]
    (hxW : Irreducible (algebraMap (AdicCompletion (maximalIdeal V₁) V₁) W
      (algebraMap V₁ _ x)))
    (hsplit : ∀ (D_V : Type) [CommRing D_V] [IsLocalRing D_V]
      [Algebra (AdicCompletion (maximalIdeal V₁) V₁) D_V]
      [Module.Finite (AdicCompletion (maximalIdeal V₁) V₁) D_V]
      [Algebra V₁ D_V] [IsScalarTower V₁ (AdicCompletion (maximalIdeal V₁) V₁) D_V]
      [Algebra B₁ D_V] [IsScalarTower V₁ B₁ D_V]
      (πV : (AdicCompletion (maximalIdeal V₁) V₁ ⊗[V₁] B₁) →ₐ[AdicCompletion (maximalIdeal V₁) V₁] D_V),
      Function.Surjective πV →
      (∀ b : B₁, πV (1 ⊗ₜ[V₁] b) = algebraMap B₁ D_V b) →
      ∀ (𝔪L : Ideal (FractionRing (AdicCompletion (maximalIdeal V₁) V₁) ⊗[AdicCompletion (maximalIdeal V₁) V₁] D_V))
        [𝔪L.IsMaximal],
      Nonempty (((FractionRing (AdicCompletion (maximalIdeal V₁) V₁) ⊗[AdicCompletion (maximalIdeal V₁) V₁] D_V) ⧸ 𝔪L) →ₐ[FractionRing (AdicCompletion (maximalIdeal V₁) V₁)] FractionRing W)) :
    Irreducible (algebraMap V₁ D x) := by
  let V := AdicCompletion (maximalIdeal V₁) V₁
  let _ : IsDiscreteValuationRing V := inferInstance
  let _ : IsLocalHom (algebraMap V₁ V) :=
    ⟨IsLocalHom.map_nonunit (f := algebraMap V₁ V)⟩
  have hxV : Irreducible (algebraMap V₁ V x) := adicCompletion_irreducible_map V₁ hx
  have hV_inj : Function.Injective (algebraMap V₁ V) :=
    dvr_inj_of_irreducible_map (algebraMap V₁ V) hx hxV.ne_zero
  obtain ⟨M, hM, hMq⟩ := exists_maximal_tensor_under_eq V₁ B₁ q₁ hq₁
  let B_V := V ⊗[V₁] B₁
  have _ : Module.Free V₁ B₁ := inferInstance
  have _ : Module.Free V B_V := inferInstance
  have _ : Module.Finite V B_V := inferInstance
  have _ : HenselianLocalRing V := TauCeti.IsAdicComplete.henselianLocalRing V
  obtain ⟨ι, hfin, J, hloc, ⟨eBV⟩⟩ :=
    TauCeti.HenselianLocalRing.exists_algEquiv_pi_henselianLocalRing B_V (R := V)
  classical
  let _ := Fintype.ofFinite ι
  let M' := M.map eBV.toRingHom
  have hM' : M'.IsMaximal := Ideal.map_isMaximal_of_equiv eBV.toRingEquiv
  have hsingle : ∃ i₀ : ι, Pi.single i₀ (1 : B_V ⧸ J i₀) ∉ M' := by
    by_contra! hnone
    have hsum : (∑ i : ι, Pi.single i (1 : B_V ⧸ J i)) ∈ M' := M'.sum_mem fun i _ ↦ hnone i
    have h1 : (1 : ∀ i : ι, B_V ⧸ J i) ∈ M' := by
      convert hsum using 1; ext i; simp [Finset.sum_apply]
    exact hM'.ne_top ((Ideal.eq_top_iff_one M').mpr h1)
  obtain ⟨i₀, hi₀⟩ := hsingle
  let D_V := B_V ⧸ J i₀
  have _ : HenselianLocalRing D_V := hloc i₀
  let _ : Module.Finite V D_V := Module.Finite.quotient V (J i₀)
  let π_proj : B_V →ₐ[V] D_V := (Pi.evalAlgHom V (fun i ↦ B_V ⧸ J i) i₀).comp eBV.toAlgHom
  have hπ_surj : Function.Surjective π_proj := (Function.surjective_eval i₀).comp eBV.surjective
  have hker_M : RingHom.ker π_proj.toRingHom ≤ M := fun z hz ↦ by
    have hez : Pi.single i₀ (1 : D_V) * eBV z = 0 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; exact mul_eq_zero_of_right _ hz
      · simp [Pi.single_eq_of_ne hj]
    have heM' : eBV z ∈ M' := (hM'.isPrime.mem_or_mem (hez ▸ M'.zero_mem)).resolve_left hi₀
    exact (Ideal.mem_map_iff_of_surjective _ eBV.surjective).mp heM' |>.elim
      fun _ ⟨hz', hzz'⟩ ↦ eBV.injective hzz' ▸ hz'
  have hM_eq_comap : M = (maximalIdeal D_V).comap π_proj.toRingHom := by
    refine hM.eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal D_V).ne_top)
      fun z hz ↦ (IsLocalRing.le_maximalIdeal fun htop ↦ ?_) (Ideal.mem_map_of_mem _ hz)
    have h1' : (1 : B_V) ∈ Ideal.comap π_proj.toRingHom (Ideal.map π_proj.toRingHom M) :=
      by simpa using (Ideal.eq_top_iff_one _).mp htop
    rw [Ideal.comap_map_of_surjective π_proj.toRingHom hπ_surj M,
      show Ideal.comap π_proj.toRingHom ⊥ = RingHom.ker π_proj.toRingHom from rfl,
      sup_eq_left.mpr hker_M] at h1'
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1')
  let _ : Algebra B₁ D_V := (π_proj.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
  have _ : IsScalarTower V₁ B₁ D_V := .of_algebraMap_eq fun a ↦ by
    change algebraMap V D_V (algebraMap V₁ V a) = π_proj (1 ⊗ₜ[V₁] algebraMap V₁ B₁ a)
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]; exact (π_proj.commutes _).symm
  have hunit_q₁ : ∀ s : q₁.primeCompl, IsUnit (algebraMap B₁ D_V (s : B₁)) := fun s ↦
    IsLocalRing.notMem_maximalIdeal.mp <| by
      change π_proj.toRingHom (1 ⊗ₜ[V₁] (s : B₁)) ∉ maximalIdeal D_V
      rw [← Ideal.mem_comap (f := π_proj.toRingHom), ← hM_eq_comap]
      change Algebra.TensorProduct.includeRight.toRingHom (s : B₁) ∉ M
      rw [← Ideal.mem_comap, hMq]; exact s.2
  let φ_D : D →+* D_V := IsLocalization.lift (M := q₁.primeCompl) (S := D) hunit_q₁
  have hφD_local : IsLocalHom φ_D := ⟨fun d hd ↦ by
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q₁.primeCompl d
    by_contra hnd
    have hbq : b ∈ q₁ := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff D q₁ b]
      have hmul := Ideal.mul_mem_right (algebraMap B₁ D s) (maximalIdeal D)
        ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnd))
      rwa [IsLocalization.mk'_spec D b s] at hmul
    have hbM : algebraMap B₁ D_V b ∈ maximalIdeal D_V := by
      change π_proj.toRingHom (1 ⊗ₜ[V₁] b) ∈ maximalIdeal D_V
      rw [← Ideal.mem_comap (f := π_proj.toRingHom), ← hM_eq_comap]
      change Algebra.TensorProduct.includeRight.toRingHom b ∈ M
      rwa [← Ideal.mem_comap, hMq]
    have hs_eq : φ_D (algebraMap B₁ D (s : B₁)) = algebraMap B₁ D_V (s : B₁) :=
      IsLocalization.lift_eq (M := q₁.primeCompl) (S := D) hunit_q₁ (s : B₁)
    have hmul_eq : φ_D (IsLocalization.mk' D b s) * algebraMap B₁ D_V (s : B₁) = algebraMap B₁ D_V b := by
      rw [← hs_eq, ← map_mul, IsLocalization.mk'_spec D b s, IsLocalization.lift_eq (S := D)]
    have hdiv : φ_D (IsLocalization.mk' D b s) =
        algebraMap B₁ D_V b * ↑((hunit_q₁ s).unit⁻¹) := by
      calc φ_D (IsLocalization.mk' D b s)
          = φ_D (IsLocalization.mk' D b s) * ((hunit_q₁ s).unit * ↑((hunit_q₁ s).unit⁻¹)) := by
            rw [Units.mul_inv, mul_one]
        _ = (φ_D (IsLocalization.mk' D b s) * algebraMap B₁ D_V (s : B₁)) * ↑((hunit_q₁ s).unit⁻¹) := by
            rw [(hunit_q₁ s).unit_spec, mul_assoc]
        _ = algebraMap B₁ D_V b * ↑((hunit_q₁ s).unit⁻¹) := by rw [hmul_eq]
    exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp (hdiv ▸ Ideal.mul_mem_right _ _ hbM))) hd⟩
  have hDV_tf : Module.IsTorsionFree V D_V := ⟨fun v hv d₁ d₂ hd ↦ by
    have hsub : v • (d₁ - d₂) = 0 := by change v • d₁ = v • d₂ at hd; rw [smul_sub, hd, sub_self]
    suffices d₁ - d₂ = 0 from sub_eq_zero.mp this
    apply Pi.single_injective i₀
    rw [Pi.single_zero]
    have he0 : v • eBV.symm (Pi.single i₀ (d₁ - d₂)) = 0 := by
      rw [← map_smul, ← Pi.single_smul, hsub, Pi.single_zero, map_zero]
    have hbv0 : eBV.symm (Pi.single i₀ (d₁ - d₂)) = 0 :=
      (smul_eq_zero.mp he0).resolve_left hv.ne_zero
    simpa using congrArg eBV hbv0⟩
  have _ : Module.Free V D_V := inferInstance
  have _ : Module.Flat V D_V := inferInstance
  have hinj_DV_KV : Function.Injective
      (Algebra.TensorProduct.includeRight : D_V →ₐ[V] FractionRing V ⊗[V] D_V) := by
    have hinjL := Module.Flat.lTensor_preserves_injective_linearMap
      (M := D_V) (Algebra.ofId V (FractionRing V)).toLinearMap
      (IsFractionRing.injective V (FractionRing V))
    intro d₁ d₂ hd
    have hten : LinearMap.lTensor D_V (Algebra.ofId V (FractionRing V)).toLinearMap (d₁ ⊗ₜ[V] (1 : V)) =
        LinearMap.lTensor D_V (Algebra.ofId V (FractionRing V)).toLinearMap (d₂ ⊗ₜ[V] (1 : V)) := by
      simpa [LinearMap.lTensor_tmul] using congrArg (TensorProduct.comm V (FractionRing V) D_V) hd
    simpa using congrArg (TensorProduct.rid V D_V) (hinjL hten)
  have _ : Nontrivial (FractionRing V ⊗[V] D_V) :=
    Function.Injective.nontrivial hinj_DV_KV
  obtain ⟨𝔪L, h𝔪L⟩ := Ideal.exists_maximal (FractionRing V ⊗[V] D_V)
  obtain ⟨ψL⟩ := hsplit D_V π_proj hπ_surj (fun _ ↦ rfl) 𝔪L
  have hV_inj_W : Function.Injective (algebraMap V W) :=
    dvr_inj_of_irreducible_map (algebraMap V W) hxV hxW.ne_zero
  have _ : FaithfulSMul V W := (faithfulSMul_iff_algebraMap_injective V W).mpr hV_inj_W
  have _ : IsScalarTower V W (FractionRing W) := .of_algebraMap_eq fun _ ↦ rfl
  let f_DV : D_V →ₐ[V] FractionRing W :=
    ((ψL.restrictScalars V).comp (Ideal.Quotient.mkₐ V 𝔪L)).comp Algebra.TensorProduct.includeRight
  have hf_mem (z : D_V) : ∃ w : W, algebraMap W (FractionRing W) w = f_DV z :=
    IsIntegrallyClosed.isIntegral_iff.mp
      (IsIntegral.tower_top ((Algebra.IsIntegral.isIntegral (R := V) z).map f_DV))
  let φ_W : D_V →+* W :=
    { toFun := fun z ↦ (hf_mem z).choose
      map_one' := IsFractionRing.injective W (FractionRing W) <|
        ((hf_mem 1).choose_spec).trans (by rw [map_one, map_one])
      map_zero' := IsFractionRing.injective W (FractionRing W) <|
        ((hf_mem 0).choose_spec).trans (by rw [map_zero, map_zero])
      map_add' := fun a b ↦ IsFractionRing.injective W (FractionRing W) <|
        ((hf_mem (a + b)).choose_spec).trans (by
          rw [map_add, map_add, (hf_mem a).choose_spec, (hf_mem b).choose_spec])
      map_mul' := fun a b ↦ IsFractionRing.injective W (FractionRing W) <|
        ((hf_mem (a * b)).choose_spec).trans (by
          rw [map_mul, map_mul, (hf_mem a).choose_spec, (hf_mem b).choose_spec]) }
  have hφW_eq (z : D_V) : algebraMap W (FractionRing W) (φ_W z) = f_DV z := (hf_mem z).choose_spec
  have hφW_V (v : V) : φ_W (algebraMap V D_V v) = algebraMap V W v :=
    IsFractionRing.injective W (FractionRing W) <| by
      rw [hφW_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply V W (FractionRing W)]
  have hrad_DV : maximalIdeal D_V ≤ (Ideal.span {algebraMap V D_V (algebraMap V₁ V x)}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hPx, hP⟩ ↦ ?_
    have hspanMax : (Ideal.span {algebraMap V₁ V x}).IsMaximal :=
      dvr_maximalIdeal_eq_span hxV ▸ maximalIdeal.isMaximal V
    have hV_comap : P.comap (algebraMap V D_V) = maximalIdeal V := by
      rw [dvr_maximalIdeal_eq_span hxV]
      exact (hspanMax.eq_of_le (hP.comap (algebraMap V D_V)).ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr (hPx (Ideal.mem_span_singleton_self _)))).symm
    have hP_max : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap V D_V)
      (Algebra.IsIntegral.isIntegral (R := V)) P (hV_comap ▸ maximalIdeal.isMaximal V)
    exact (IsLocalRing.eq_maximalIdeal hP_max).symm ▸ le_rfl
  obtain ⟨π_D, hπ_D⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hcomp_x : φ_D (algebraMap V₁ D x) = algebraMap V D_V (algebraMap V₁ V x) := by
    rw [IsScalarTower.algebraMap_apply V₁ B₁ D, IsLocalization.lift_eq,
      ← IsScalarTower.algebraMap_apply V₁ B₁ D_V, IsScalarTower.algebraMap_apply V₁ V D_V]
  have hxD_mem : algebraMap V₁ D x ∈ maximalIdeal D :=
    (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ hx.not_isUnit (IsLocalHom.map_nonunit _ hu))
  have hxD0 : algebraMap V₁ D x ≠ 0 :=
    (map_ne_zero_iff _ (dvr_inj_of_irreducible_map (algebraMap V₁ D) hx fun h0 ↦
      hxW.ne_zero (by rw [← hφW_V, ← hcomp_x, h0, map_zero, map_zero]))).mpr hx.ne_zero
  obtain ⟨e, u_D, hu_D⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hxD0 hπ_D
  rcases e with _ | e
  · exfalso; rw [pow_zero, mul_one] at hu_D
    exact (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hxD_mem)) (hu_D ▸ u_D.isUnit)
  rcases e with _ | e
  · rw [pow_one] at hu_D
    exact Associated.irreducible ⟨u_D, by rw [mul_comm, ← hu_D]⟩ hπ_D
  · exfalso
    have hπ_DV : φ_D π_D ∈ maximalIdeal D_V :=
      (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ hπ_D.not_isUnit (hφD_local.map_nonunit _ hu))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hrad_DV hπ_DV)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hn
    have hπW_mem : φ_W (φ_D π_D) ∈ maximalIdeal W :=
      (maximalIdeal.isMaximal W).isPrime.mem_of_pow_mem n <| by
        rw [← map_pow, hc, map_mul, hφW_V]
        exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hxW.not_isUnit))
    have hπW_nu : ¬IsUnit (φ_W (φ_D π_D)) :=
      mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hπW_mem)
    have hxW_eq : algebraMap V W (algebraMap V₁ V x) =
        (φ_W (φ_D (u_D : D)) * φ_W (φ_D π_D)) * (φ_W (φ_D π_D)) ^ (e + 1) := by
      rw [← hφW_V, ← hcomp_x, hu_D, map_mul, map_mul, map_pow, map_pow]; ring
    rcases hxW.isUnit_or_isUnit hxW_eq with hu1 | hu2
    · exact hπW_nu (IsUnit.mul_iff.mp hu1).2
    · rw [pow_succ] at hu2; exact hπW_nu (IsUnit.mul_iff.mp hu2).2

end Lib.HilbertModularForms.Geometry.Classical.X1
