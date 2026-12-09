module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.RingTheory.Huber.CompleteRankOneBase.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.RingTheory.Henselian.Basic

/-!
# Splitting Torsion of an Elliptic Curve at a Tate Cusp over a Complete DVR

Over a complete discrete valuation ring `V` with residue characteristic zero and uniformizer `x`,
if an elliptic curve `E` over `V` has `c₄, c₆ ∈ Vˣ` and `Δ = u_Δ · x^(w · M')` (`w ≥ 1`,
`u_Δ ∈ Vˣ`), we construct an unramified finite étale complete DVR extension `W / V` over whose
fraction field `K₀ = Frac(W)` the curve `E` is isomorphic to a Tate curve whose period is an
`M'`-th power and `K₀` contains all `M'`-th roots of unity. Consequently, every `M'`-torsion point
of `E` over an algebraic closure `Ω₀` of `K₀` is already `K₀`-rational.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open TauCeti IsLocalRing Polynomial

section CompleteHelpers

private theorem smul_top_pi_iff {V ι : Type*} [CommRing V] [Fintype ι] (I : Ideal V)
    (x : ι → V) :
    x ∈ (I • (⊤ : Submodule V (ι → V))) ↔ ∀ i : ι, x i ∈ I := by
  constructor
  · intro hx i
    refine Submodule.smul_induction_on hx
      (fun r hr y _ ↦ I.mul_mem_right (y i) hr) fun _ _ ↦ I.add_mem
  · intro hx
    classical
    have hsum : x = ∑ i : ι, (x i) • Pi.single i (1 : V) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem_smul (I := I) (N := (⊤ : Submodule V (ι → V)))
        (hx i) Submodule.mem_top

private theorem isAdicComplete_pi_of_isAdicComplete {V ι : Type*} [CommRing V] [Fintype ι]
    (I : Ideal V) [IsAdicComplete I V] : IsAdicComplete I (ι → V) where
  prec' f hf := by
    have hcomp (i : ι) :
        ∀ {m n : ℕ}, m ≤ n →
          (fun k ↦ f k i) m ≡ (fun k ↦ f k i) n [SMOD I ^ m • (⊤ : Submodule V V)] := by
      intro m n hmn
      have h := hf hmn
      rw [SModEq.sub_mem, smul_top_pi_iff] at h
      exact SModEq.sub_mem.mpr (by simpa [Ideal.smul_top_eq_map] using h i)
    choose L hL using fun i ↦ IsPrecomplete.prec' (I := I) (f := fun k ↦ f k i) (hcomp i)
    refine ⟨L, fun m ↦ SModEq.sub_mem.mpr ((smul_top_pi_iff (I ^ m) _).mpr fun i ↦ ?_)⟩
    have hi := SModEq.sub_mem.mp (hL i m)
    simpa [Ideal.smul_top_eq_map] using hi
  haus' x hx := by
    ext i
    apply IsHausdorff.haus' (I := I) (x i)
    intro n
    have h := SModEq.sub_mem.mp (hx n)
    rw [sub_zero, smul_top_pi_iff] at h
    exact SModEq.sub_mem.mpr (by simpa [Ideal.smul_top_eq_map] using h i)

private theorem isAdicComplete_of_linearEquiv {V M N : Type*} [CommRing V] (I : Ideal V)
    [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]
    (e : M ≃ₗ[V] N) [IsAdicComplete I N] : IsAdicComplete I M := by
  have heq (n : ℕ) (x y : M) :
      x ≡ y [SMOD I ^ n • (⊤ : Submodule V M)] ↔
        e x ≡ e y [SMOD I ^ n • (⊤ : Submodule V N)] := by
    rw [SModEq.sub_mem, SModEq.sub_mem, ← map_sub]
    constructor
    · intro h
      have hm := Submodule.mem_map_of_mem (f := e.toLinearMap) h
      rwa [Submodule.map_smul'', Submodule.map_top, e.range] at hm
    · intro h
      have h' : e (x - y) ∈ Submodule.map e.toLinearMap (I ^ n • (⊤ : Submodule V M)) := by
        rwa [Submodule.map_smul'', Submodule.map_top, e.range]
      obtain ⟨z, hz, hze⟩ := h'
      rwa [← e.injective hze]
  exact
    { prec' := fun f hf ↦ by
        obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (f := fun n ↦ e (f n))
          fun {m n} hmn ↦ (heq m (f m) (f n)).mp (hf hmn)
        exact ⟨e.symm L, fun n ↦ ((heq n (e.symm L) (f n)).mpr (by simpa using (hL n).symm)).symm⟩
      haus' := fun x hx ↦ e.injective <| by
        simpa using IsHausdorff.haus' (I := I) (e x) fun n ↦ by
          simpa using (heq n x 0).mp (hx n) }

/-- A finite étale local DVR extension `W` of a complete DVR `V` is again complete at its maximal
ideal. -/
theorem isAdicComplete_of_finite_etale_dvr {V W : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Algebra V W]
    [Module.Finite V W] [Algebra.Etale V W] [IsLocalHom (algebraMap V W)] :
    IsAdicComplete (maximalIdeal W) W := by
  have _ : Module.Flat V W := inferInstance
  have _ : Module.IsTorsionFree V W :=
    ⟨fun _ hr ↦ Module.Flat.isSMulRegular_of_nonZeroDivisors hr.mem_nonZeroDivisors⟩
  have hfree : Module.Free V W := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis V W
  have _ : Finite (Module.Free.ChooseBasisIndex V W) := Module.Finite.finite_basis b
  let _ : Fintype (Module.Free.ChooseBasisIndex V W) := Fintype.ofFinite _
  let e : W ≃ₗ[V] (Module.Free.ChooseBasisIndex V W → V) := b.equivFun
  have _ : IsAdicComplete (maximalIdeal V) (Module.Free.ChooseBasisIndex V W → V) :=
    isAdicComplete_pi_of_isAdicComplete (maximalIdeal V)
  have _ : IsAdicComplete (maximalIdeal V) W := isAdicComplete_of_linearEquiv (maximalIdeal V) e
  have hmax : (maximalIdeal V).map (algebraMap V W) = maximalIdeal W :=
    _root_.Algebra.FormallyUnramified.map_maximalIdeal
  exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal V) W).mpr ‹_› |>
    fun h ↦ hmax ▸ h

/-- Equipping a complete DVR `(W, π)` with the `π`-adic topology yields a complete rank-one
valuation base. -/
theorem isCompleteRankOneBase_of_isDiscreteValuationRing {W : Type*} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W] {π : W}
    (hπ : Irreducible π) :
    letI : TopologicalSpace W := (Ideal.span {π}).adicTopology
    TauCeti.Huber.IsCompleteRankOneBase W π := by
  let _ : TopologicalSpace W := (Ideal.span {π}).adicTopology
  have hspan : Ideal.span {π} = maximalIdeal W := hπ.maximalIdeal_eq.symm
  exact
    { ringKrullDim_eq_one := _root_.IsDiscreteValuationRing.ringKrullDim_eq_one W
      ne_zero := hπ.ne_zero
      not_isUnit := hπ.not_isUnit
      isAdic := rfl
      isAdicComplete := hspan.symm ▸ inferInstance }

end CompleteHelpers

section ResidueSplitting

private theorem residue_charZero {V : Type*} [CommRing V] [IsDomain V] [IsLocalRing V]
    [CharZero (ResidueField V)] (n : ℕ) (hn : n ≠ 0) : IsUnit (n : V) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  exact Nat.cast_ne_zero.mpr hn

private theorem card_rootsOfUnity_eq_of_splits {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (hn : n ≠ 0) (hsp : (X ^ n - 1 : K[X]).Splits) :
    Nat.card (rootsOfUnity n K) = n := by
  have hsep : (X ^ n - 1 : K[X]).Separable := by
    simpa only [Units.val_one, map_one] using separable_X_pow_sub_C_unit (R := K) (1 : Kˣ)
      (Nat.cast_ne_zero.mpr hn).isUnit
  have hnd : (X ^ n - 1 : K[X]).roots.Nodup := Polynomial.nodup_roots hsep
  have hdeg : (X ^ n - 1 : K[X]).natDegree = n := by
    simpa only [map_one] using natDegree_X_pow_sub_C (n := n) (a := (1 : K))
  have hcard : (X ^ n - 1 : K[X]).roots.card = n :=
    hsp.natDegree_eq_card_roots.symm.trans hdeg
  have hne0 : (X ^ n - 1 : K[X]) ≠ 0 := by
    simpa only [map_one] using X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) (1 : K)
  classical
  let s : Finset K := (X ^ n - 1 : K[X]).roots.toFinset
  let e : rootsOfUnity n K ≃ { x : K // x ∈ s } :=
    { toFun := fun ζ ↦ ⟨((ζ : Kˣ) : K), Multiset.mem_toFinset.mpr <| by
        rw [mem_roots hne0, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
        have hpow := (mem_rootsOfUnity n (ζ : Kˣ)).mp ζ.prop
        simpa [Units.ext_iff] using hpow⟩
      invFun := fun x ↦ ⟨Units.mk0 x.1 (fun hx0 ↦ by
        have hr := (mem_roots hne0).mp (Multiset.mem_toFinset.mp x.2)
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero, hx0, zero_pow hn] at hr
        exact zero_ne_one hr), (mem_rootsOfUnity n _).mpr <| by
        have hr := (mem_roots hne0).mp (Multiset.mem_toFinset.mp x.2)
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hr
        exact Units.ext (by simpa using hr)⟩
      left_inv := fun ζ ↦ by ext; rfl
      right_inv := fun x ↦ by ext; rfl }
  have hfin : Nat.card { x : K // x ∈ s } = (X ^ n - 1 : K[X]).roots.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Multiset.toFinset_card_of_nodup hnd
  rw [Nat.card_congr e, hfin, hcard]

private theorem lift_unit_root_of_residue {W : Type*} [CommRing W] [HenselianLocalRing W]
    {k : ℕ} (hk : k ≠ 0) (hku : IsUnit (k : W)) (v : Wˣ) {r₀ : ResidueField W}
    (hr₀ : r₀ ^ k = residue W (v : W)) :
    ∃ x : Wˣ, x ^ k = v ∧ residue W (x : W) = r₀ := by
  obtain ⟨x₀, hx₀⟩ := residue_surjective (R := W) r₀
  have hr_eq : (residue W x₀) ^ k = residue W (v : W) := by rw [hx₀, hr₀]
  have hx₀u : IsUnit x₀ := by
    rw [← residue_ne_zero_iff_isUnit]
    have hpow : (residue W x₀) ^ k ≠ 0 := by
      rw [hr_eq, residue_ne_zero_iff_isUnit]
      exact v.isUnit
    exact fun h0 ↦ hpow (by rw [h0, zero_pow hk])
  obtain ⟨x, hx, hres⟩ := HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hku hx₀u hr_eq
  have hxu : IsUnit x := (isUnit_pow_iff hk).mp (hx ▸ v.isUnit)
  exact ⟨hxu.unit, Units.ext (by simpa using hx), hres.trans hx₀⟩

private theorem residue_lift_splits_root {V W L : Type*} [CommRing V] [IsLocalRing V]
    [CommRing W] [IsLocalRing W] [Algebra V W] [IsLocalHom (algebraMap V W)]
    [Field L] [Algebra (ResidueField V) L] (e : ResidueField W ≃ₐ[ResidueField V] L)
    {p : (ResidueField V)[X]} (hp0 : p ≠ 0) (hsp : (p.map (algebraMap (ResidueField V) L)).Splits)
    {k : ℕ} (hk : k ≠ 0) (v : Vˣ) (hdvd : (X ^ k - C (residue V (v : V))) ∣ p) :
    ∃ r₀ : ResidueField W, r₀ ^ k = residue W (algebraMap V W (v : V)) := by
  have hsp' : ((X ^ k - C (residue V (v : V))).map (algebraMap (ResidueField V) L)).Splits :=
    hsp.of_dvd (map_ne_zero hp0) (Polynomial.map_dvd _ hdvd)
  obtain ⟨r, hr⟩ := hsp'.exists_eval_eq_zero (by
    rw [degree_map_eq_of_injective (algebraMap (ResidueField V) L).injective,
      degree_X_pow_sub_C (Nat.pos_of_ne_zero hk)]
    exact Nat.cast_ne_zero.mpr hk)
  refine ⟨e.symm r, ?_⟩
  have hm : (algebraMap (ResidueField V) L) (residue V (v : V)) = r ^ k := by
    simp only [Polynomial.eval_map, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at hr
    exact hr.symm
  have hcomm : residue W (algebraMap V W (v : V)) =
      algebraMap (ResidueField V) (ResidueField W) (residue V (v : V)) := rfl
  rw [← map_pow, hcomm, ← AlgEquiv.symm_apply_apply e (algebraMap _ _ (residue V (v : V))),
    AlgEquiv.commutes]
  exact congrArg e.symm hm.symm

/-- Given a complete DVR `V` with residue characteristic zero, uniformizer `x`, `M' ≥ 1`, and
units `u_tw, u₀ : Vˣ`, there is a finite étale complete DVR extension `W` over `V` preserving the
uniformizer `x` such that `u_tw` is a square in `W`, `u₀` is an `M'`-th power in `W`, and
`Frac(W)` contains `M'` distinct `M'`-th roots of unity. -/
theorem exists_completeDVR_tate_split (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [CharZero (ResidueField V)] {x : V} (hx : Irreducible x) {M' : ℕ} (hM' : 1 ≤ M')
    (u_tw u₀ : Vˣ) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (_ : IsAdicComplete (maximalIdeal W) W) (_ : Algebra V W) (_ : IsLocalHom (algebraMap V W)),
      Irreducible (algebraMap V W x) ∧
      CharZero (ResidueField W) ∧
      (∃ s : Wˣ, s ^ 2 = Units.map (algebraMap V W : V →* W) u_tw) ∧
      (∃ u : Wˣ, u ^ M' = Units.map (algebraMap V W : V →* W) u₀) ∧
      Nat.card (rootsOfUnity M' (FractionRing W)) = M' := by
  let kV := ResidueField V
  let p : kV[X] :=
    (X ^ 2 - C (residue V (u_tw : V))) * (X ^ M' - C (residue V (u₀ : V))) * (X ^ M' - 1)
  let L := p.SplittingField
  have hsep : Algebra.IsSeparable kV L := inferInstance
  have hfinL : FiniteDimensional kV L := inferInstance
  obtain ⟨W, _, _, _, _, _, _, hetale, hxW, ⟨e⟩⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_etale_residueField_algEquiv V L
  have _ : IsAdicComplete (maximalIdeal W) W := isAdicComplete_of_finite_etale_dvr (V := V) (W := W)
  have _ : HenselianLocalRing W := IsAdicComplete.henselianLocalRing W
  have hcharW : CharZero (ResidueField W) :=
    RingHom.charZero (e.toRingEquiv.toRingHom : ResidueField W →+* L)
  have hu2 : IsUnit (2 : W) := residue_charZero 2 (by norm_num)
  have huM' : IsUnit (M' : W) := residue_charZero M' (by omega)
  have hp0 : p ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (X_pow_sub_C_ne_zero (by norm_num) _)
      (X_pow_sub_C_ne_zero (by omega) _)) ?_
    simpa using X_pow_sub_C_ne_zero (by omega) (1 : kV)
  have hsp : (p.map (algebraMap kV L)).Splits := SplittingField.splits p
  obtain ⟨r2, hr2⟩ := residue_lift_splits_root e hp0 hsp (by norm_num) u_tw
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨s, hs, _⟩ := lift_unit_root_of_residue (by norm_num) hu2
    (Units.map (algebraMap V W : V →* W) u_tw) hr2
  obtain ⟨rM, hrM⟩ := residue_lift_splits_root e hp0 hsp (by omega) u₀
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨u, hu, _⟩ := lift_unit_root_of_residue (by omega) huM'
    (Units.map (algebraMap V W : V →* W) u₀) hrM
  have hroots : Nat.card (rootsOfUnity M' (FractionRing W)) = M' := by
    have hsp1 : (X ^ M' - 1 : L[X]).Splits := by
      have := hsp.of_dvd (map_ne_zero hp0) (Polynomial.map_dvd _ (dvd_mul_left _ _))
      simpa using this
    have hcardL : Nat.card (rootsOfUnity M' L) = M' :=
      card_rootsOfUnity_eq_of_splits M' (by omega) hsp1
    have hlift (ζ₀ : rootsOfUnity M' L) :
        ∃ ζ : rootsOfUnity M' W, residue W ((ζ : Wˣ) : W) = e.symm ((ζ₀ : Lˣ) : L) := by
      have ⟨ζ, hζ, hres⟩ := lift_unit_root_of_residue (by omega) huM' (1 : Wˣ)
          (r₀ := e.symm ((ζ₀ : Lˣ) : L)) <| by
        have hpow : (((ζ₀ : Lˣ) : L) ^ M') = 1 := by
          simpa [Units.ext_iff] using (mem_rootsOfUnity M' (ζ₀ : Lˣ)).mp ζ₀.prop
        rw [← map_pow, hpow, map_one, Units.val_one, map_one]
      exact ⟨⟨ζ, (mem_rootsOfUnity M' ζ).mpr hζ⟩, hres⟩
    choose liftζ hliftζ using hlift
    let toFrac (ζ₀ : rootsOfUnity M' L) : rootsOfUnity M' (FractionRing W) :=
      ⟨Units.map (algebraMap W (FractionRing W) : W →* FractionRing W) (liftζ ζ₀ : Wˣ), by
        rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity _ _).mp (liftζ ζ₀).prop, map_one]⟩
    have hinj : Function.Injective toFrac := by
      intro a b hab
      have hW : ((liftζ a : Wˣ) : W) = ((liftζ b : Wˣ) : W) :=
        IsFractionRing.injective W (FractionRing W)
          (by simpa [toFrac] using congrArg Units.val (congrArg Subtype.val hab))
      have hres := congrArg (residue W) hW
      rw [hliftζ a, hliftζ b] at hres
      exact Subtype.ext (Units.ext (e.symm.injective hres))
    have hle : M' ≤ Nat.card (rootsOfUnity M' (FractionRing W)) := by
      have _ : NeZero M' := ⟨by omega⟩
      exact hcardL.symm.trans_le (Nat.card_le_card_of_injective toFrac hinj)
    have hge : Nat.card (rootsOfUnity M' (FractionRing W)) ≤ M' := by
      have _ : CharZero W := RingHom.charZero (residue W)
      have _ : CharZero (FractionRing W) := inferInstance
      have _ : NeZero M' := ⟨by omega⟩
      have hle' : Nat.card (rootsOfUnity M' (FractionRing W)) ≤
          Nat.card (rootsOfUnity M' (AlgebraicClosure (FractionRing W))) := by
        let emb : rootsOfUnity M' (FractionRing W) →
            rootsOfUnity M' (AlgebraicClosure (FractionRing W)) :=
          fun ζ ↦ ⟨Units.map (algebraMap (FractionRing W)
            (AlgebraicClosure (FractionRing W)) : FractionRing W →* _) ζ.1, by
            rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity _ _).mp ζ.2, map_one]⟩
        exact Nat.card_le_card_of_injective emb fun a b hab ↦
          Subtype.ext (Units.ext ((algebraMap (FractionRing W)
            (AlgebraicClosure (FractionRing W))).injective
              (by simpa [emb] using congrArg Units.val (congrArg Subtype.val hab))))
      have hcardA : Nat.card (rootsOfUnity M' (AlgebraicClosure (FractionRing W))) = M' :=
        card_rootsOfUnity_eq_of_splits M' (by omega)
          (IsAlgClosed.splits (X ^ M' - 1 : (AlgebraicClosure (FractionRing W))[X]))
      omega
    omega
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hxW x hx, hcharW, ⟨s, hs⟩, ⟨u, hu⟩, hroots⟩

end ResidueSplitting

end Lib.HilbertModularForms.Geometry.Classical.X1
