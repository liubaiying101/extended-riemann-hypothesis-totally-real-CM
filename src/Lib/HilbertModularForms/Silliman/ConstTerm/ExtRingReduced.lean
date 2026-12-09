module

public import Lib.BrumerStark.Ribet.NonZeroDivisor
public import Lib.HilbertModularForms.Silliman.ConstTerm.FlatBaseChangeRPrime
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.MemFormsOverChar
import Mathlib.Data.Finsupp.Pointwise

/-!
# Reducedness and Complex Separation of `extRing E R`

Proves `moduleFinite_fractionRing_of_finite_padicInt`, `isReduced_extRing`,
`complex_separates_extRing`, and `unramifiedPadicExtOfAlgEquiv`.
-/

@[expose] public section

noncomputable section

open Polynomial Lib.BrumerStark Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section FractionRingFiniteness

/-- A finite `ℤ_[p]`-DVR `O'` is torsion-free over `ℤ_[p]`. -/
theorem isTorsionFree_padicInt_of_dvr {p : ℕ} [Fact p.Prime] (O' : Type)
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[p] O']
    [Module.Finite ℤ_[p] O'] : Module.IsTorsionFree ℤ_[p] O' := by
  have hinj : Function.Injective (algebraMap ℤ_[p] O') :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  refine Module.IsTorsionFree.of_smul_eq_zero fun {r x} h ↦ ?_
  rw [Algebra.smul_def, mul_eq_zero] at h
  exact h.imp (fun hr ↦ hinj (hr.trans (map_zero _).symm)) id

/-- For a nonzero element `d` of a domain `O'` finite over `ℤ_[p]`, clears the denominator into
`ℤ_[p]`: there exist `c : ℤ_[p]` (`c ≠ 0`) and `e : O'` with `d * e = algebraMap ℤ_[p] O' c`. -/
theorem exists_denom_mul_eq_algebraMap_padicInt {p : ℕ} [Fact p.Prime] {O' : Type}
    [CommRing O'] [IsDomain O'] [Algebra ℤ_[p] O'] [Module.Finite ℤ_[p] O']
    {d : O'} (hd : d ≠ 0) :
    ∃ (c : ℤ_[p]) (e : O'), c ≠ 0 ∧ d * e = algebraMap ℤ_[p] O' c := by
  classical
  obtain ⟨P, hP_mon, hPd⟩ := (Algebra.IsIntegral.of_finite ℤ_[p] O').isIntegral d
  have hP0 : P ≠ 0 := hP_mon.ne_zero
  let k := P.natTrailingDegree
  have hk_ne : P.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP0
  have hk_mem : k ∈ P.support := Polynomial.mem_support_iff.mpr hk_ne
  have hsum : ∑ j ∈ P.support, algebraMap ℤ_[p] O' (P.coeff j) * d ^ j = 0 := by
    simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hPd
  have hfac : ∑ j ∈ P.support, algebraMap ℤ_[p] O' (P.coeff j) * d ^ (j - k) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero k hd)
    rw [Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : k ≤ j :=
      Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hj)
    calc d ^ k * (algebraMap ℤ_[p] O' (P.coeff j) * d ^ (j - k))
        = algebraMap ℤ_[p] O' (P.coeff j) * (d ^ k * d ^ (j - k)) := by ring
      _ = algebraMap ℤ_[p] O' (P.coeff j) * d ^ j := by rw [← pow_add, Nat.add_sub_of_le hjk]
  have hsplit := Finset.add_sum_erase P.support
    (fun j ↦ algebraMap ℤ_[p] O' (P.coeff j) * d ^ (j - k)) hk_mem
  rw [hfac, Nat.sub_self, pow_zero, mul_one] at hsplit
  let e : O' := -(∑ j ∈ P.support.erase k, algebraMap ℤ_[p] O' (P.coeff j) * d ^ (j - k - 1))
  refine ⟨P.coeff k, e, hk_ne, ?_⟩
  have hde : d * (-e) = ∑ j ∈ P.support.erase k, algebraMap ℤ_[p] O' (P.coeff j) * d ^ (j - k) := by
    simp only [e, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
    have hjk : k ≤ j := Polynomial.natTrailingDegree_le_of_ne_zero
      (Polynomial.mem_support_iff.mp (Finset.mem_erase.mp hj).2)
    have hpos : 1 ≤ j - k := by omega
    calc d * (algebraMap ℤ_[p] O' (P.coeff j) * d ^ (j - k - 1))
        = algebraMap ℤ_[p] O' (P.coeff j) * (d * d ^ (j - k - 1)) := by ring
      _ = algebraMap ℤ_[p] O' (P.coeff j) * d ^ (j - k) := by
          rw [← pow_succ', show j - k - 1 + 1 = j - k by omega]
  linear_combination -hsplit - hde

/-- For any finite `ℤ_[p]`-DVR `O'`, `FractionRing O'` is finite over `FractionRing ℤ_[p]`. -/
theorem moduleFinite_fractionRing_of_finite_padicInt {p : ℕ} [Fact p.Prime] (O' : Type)
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[p] O']
    [Module.Finite ℤ_[p] O'] :
    let hinj : Function.Injective (algebraMap ℤ_[p] O') :=
      Ribet.algebraMap_padicInt_injective_of_dvr
    letI : Algebra (FractionRing ℤ_[p]) (FractionRing O') :=
      (IsFractionRing.map (A := ℤ_[p]) (B := O') hinj).toAlgebra
    Module.Finite (FractionRing ℤ_[p]) (FractionRing O') := by
  classical
  have hinj : Function.Injective (algebraMap ℤ_[p] O') :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have : Module.IsTorsionFree ℤ_[p] O' := isTorsionFree_padicInt_of_dvr O'
  let K := FractionRing ℤ_[p]
  let L := FractionRing O'
  let fKL : K →+* L := IsFractionRing.map (A := ℤ_[p]) (B := O') hinj
  let : Algebra K L := fKL.toAlgebra
  have htower : IsScalarTower ℤ_[p] K L := IsScalarTower.of_algebraMap_eq' <|
    (RingHom.ext fun z ↦ IsLocalization.map_eq (M := ℤ_[p]⁰) (T := O'⁰)
      (fun a ha ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero ha (hinj (h0.trans (map_zero _).symm))) z).symm
  have hfreeO' : Module.Free ℤ_[p] O' := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ_[p] O'
  let ι := Module.Free.ChooseBasisIndex ℤ_[p] O'
  have : Fintype ι := Fintype.ofFinite _
  refine Module.Finite.of_surjective
    (LinearMap.lsum K (fun _ : ι ↦ K) L fun i ↦
      (LinearMap.lsmul K L).flip (algebraMap O' L (b i))) ?_
  intro y
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := O') y
  obtain ⟨c, e, hc0, hde⟩ := exists_denom_mul_eq_algebraMap_padicInt (p := p) (nonZeroDivisors.ne_zero hd)
  let ae := a * e
  refine ⟨fun i ↦ algebraMap ℤ_[p] K (b.repr ae i) / algebraMap ℤ_[p] K c, ?_⟩
  have hcK : algebraMap ℤ_[p] K c ≠ 0 := fun h ↦
    hc0 (IsFractionRing.injective ℤ_[p] K (h.trans (map_zero _).symm))
  have hcL : algebraMap O' L (algebraMap ℤ_[p] O' c) ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply ℤ_[p] O' L, IsScalarTower.algebraMap_apply ℤ_[p] K L]
    exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap K L) (algebraMap K L).injective
      (mem_nonZeroDivisors_of_ne_zero hcK)
  have hdL : algebraMap O' L d ≠ 0 := fun h ↦
    nonZeroDivisors.ne_zero hd (IsFractionRing.injective O' L (h.trans (map_zero _).symm))
  have hae : algebraMap O' L a / algebraMap O' L d =
      algebraMap O' L ae / algebraMap O' L (algebraMap ℤ_[p] O' c) := by
    rw [div_eq_div_iff hdL hcL, ← map_mul, ← map_mul, ← hde]; congr 1; dsimp [ae]; ring
  rw [hae, LinearMap.lsum_apply]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.flip_apply, LinearMap.lsmul_apply, Algebra.smul_def, map_div₀,
    ← IsScalarTower.algebraMap_apply ℤ_[p] K L, IsScalarTower.algebraMap_apply ℤ_[p] O' L]
  have hterm (i : ι) :
      algebraMap O' L (algebraMap ℤ_[p] O' (b.repr ae i)) /
          algebraMap O' L (algebraMap ℤ_[p] O' c) * algebraMap O' L (b i) =
        algebraMap O' L (b.repr ae i • b i) / algebraMap O' L (algebraMap ℤ_[p] O' c) := by
    rw [div_mul_eq_mul_div, ← map_mul, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div, ← map_sum, b.sum_repr]

end FractionRingFiniteness

section ReducedExtRing

/-- For any `E : UnramifiedPadicExt p` and any reduced, finite, torsion-free `ℤ_[p]`-algebra `R`,
`extRing E R = R ⊗[ℤ_[p]] E.O'` is reduced. -/
instance isReduced_extRing {p : ℕ} [Fact p.Prime] (E : UnramifiedPadicExt p)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] :
    IsReduced (extRing E R) := by
  classical
  have hinjO' : Function.Injective (algebraMap ℤ_[p] E.O') :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have : Module.IsTorsionFree ℤ_[p] E.O' := isTorsionFree_padicInt_of_dvr E.O'
  have hfreeO' : Module.Free ℤ_[p] E.O' := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ_[p] E.O'
  let ι := Module.Free.ChooseBasisIndex ℤ_[p] E.O'
  have : Fintype ι := Fintype.ofFinite _
  let K := FractionRing ℤ_[p]
  let L := FractionRing E.O'
  let fKL : K →+* L := IsFractionRing.map (A := ℤ_[p]) (B := E.O') hinjO'
  let : Algebra K L := fKL.toAlgebra
  have htower : IsScalarTower ℤ_[p] K L := IsScalarTower.of_algebraMap_eq' <|
    (RingHom.ext fun z ↦ IsLocalization.map_eq (M := ℤ_[p]⁰) (T := E.O'⁰)
      (fun a ha ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero ha (hinjO' (h0.trans (map_zero _).symm))) z).symm
  have : CharZero K := IsFractionRing.charZero ℤ_[p]
  have : Module.Finite K L := moduleFinite_fractionRing_of_finite_padicInt E.O'
  have : Algebra.IsSeparable K L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  let pb : PowerBasis K L := (IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral α)).map
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let P : K[X] := minpoly K pb.gen
  have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable K pb.gen
  have hP_deg : P.natDegree = pb.dim := pb.natDegree_minpoly.symm
  let bR : Module.Basis ι R (extRing E R) := b.baseChange R
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨n, hxn⟩ := hx
  rw [← bR.sum_repr x]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  suffices hri : bR.repr x i = 0 by rw [hri, zero_smul]
  refine complex_separates_of_isReduced_finite_torsionFree (p := p) (bR.repr x i) fun φ ↦ ?_
  have hφ_inj : Function.Injective (φ.comp (algebraMap ℤ_[p] R)) := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro z hz
    by_contra hz0
    obtain ⟨m, u, hzu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz0
      (PadicInt.irreducible_p (p := p))
    have h1 := congrArg (φ.comp (algebraMap ℤ_[p] R)) hzu
    rw [hz, map_mul, map_pow, map_natCast] at h1
    have hu_ne : (φ.comp (algebraMap ℤ_[p] R)) u ≠ 0 :=
      (u.map (φ.comp (algebraMap ℤ_[p] R)).toMonoidHom).ne_zero
    have hp_ne : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact mul_ne_zero hu_ne hp_ne h1.symm
  let φK : K →+* ℂ := IsFractionRing.lift hφ_inj
  let Pℂ : ℂ[X] := P.map φK
  have hPℂ_sep : Pℂ.Separable := hP_sep.map
  have hPℂ_deg : Pℂ.natDegree = pb.dim := by
    rw [Polynomial.natDegree_map_eq_of_injective φK.injective, hP_deg]
  have hPℂ_roots_card : Pℂ.roots.toFinset.card = pb.dim := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPℂ_sep),
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Pℂ), hPℂ_deg]
  let _ : Algebra ℤ_[p] ℂ := (φ.comp (algebraMap ℤ_[p] R)).toAlgebra
  let _ : Algebra K ℂ := φK.toAlgebra
  have hroot_eval : ∀ r ∈ Pℂ.roots.toFinset,
      ∑ k : Fin pb.dim,
        (∑ j : ι, φ (bR.repr x j) * φK (pb.basis.repr (algebraMap E.O' L (b j)) k)) * r ^ k.1 = 0 := by
    intro r hr
    have hr_root : Polynomial.aeval r P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hPℂ_sep.ne_zero).mp (Multiset.mem_toFinset.mp hr)
    let ψ : L →ₐ[K] ℂ := pb.lift r hr_root
    let φAlg : R →ₐ[ℤ_[p]] ℂ := { φ with commutes' := fun _ ↦ rfl }
    let ψAlg : E.O' →ₐ[ℤ_[p]] ℂ :=
      { ψ.toRingHom.comp (algebraMap E.O' L) with
        commutes' := fun z ↦ by
          change ψ (algebraMap E.O' L (algebraMap ℤ_[p] E.O' z)) = φ (algebraMap ℤ_[p] R z)
          rw [← IsScalarTower.algebraMap_apply ℤ_[p] E.O' L,
            IsScalarTower.algebraMap_apply ℤ_[p] K L, ψ.commutes]
          exact IsFractionRing.lift_algebraMap hφ_inj z }
    let Φ : extRing E R →+* ℂ :=
      (Algebra.TensorProduct.lift φAlg ψAlg fun _ _ ↦ mul_comm _ _).toRingHom
    have hΦx : Φ x = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow, hxn, map_zero])
    have hΦ_eq : Φ x = ∑ k : Fin pb.dim,
        (∑ j : ι, φ (bR.repr x j) * φK (pb.basis.repr (algebraMap E.O' L (b j)) k)) * r ^ k.1 := by
      conv_lhs => rw [← bR.sum_repr x]
      rw [map_sum]
      have hterm (j : ι) : Φ (bR.repr x j • bR j) =
          φ (bR.repr x j) *
            ∑ k : Fin pb.dim, φK (pb.basis.repr (algebraMap E.O' L (b j)) k) * r ^ k.1 := by
        have hbR : bR.repr x j • bR j = bR.repr x j ⊗ₜ[ℤ_[p]] b j := by
          simp [bR, Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
        rw [hbR]
        change φ (bR.repr x j) * ψ (algebraMap E.O' L (b j)) = _
        congr 1
        conv_lhs => rw [← pb.basis.sum_repr (algebraMap E.O' L (b j))]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, Algebra.smul_def, pb.basis_eq_pow, map_pow, pb.lift_gen]; rfl
      simp_rw [hterm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    exact hΦ_eq.symm.trans hΦx
  let Q : ℂ[X] := ∑ k : Fin pb.dim,
    Polynomial.monomial k.1
      (∑ j : ι, φ (bR.repr x j) * φK (pb.basis.repr (algebraMap E.O' L (b j)) k))
  have hQ_zero : Q = 0 := by
    by_contra hQ0
    have hQ_deg : Q.natDegree < pb.dim := by
      have hle : Q.natDegree ≤ pb.dim - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
          le_trans (Polynomial.natDegree_monomial_le _) (Nat.le_pred_of_lt k.2)
      have hpos : 0 < pb.dim := pb.dim_pos
      omega
    have hsub : Pℂ.roots.toFinset ⊆ Q.roots.toFinset := fun r hr ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]
      dsimp only [Q]
      rw [← Polynomial.coe_evalRingHom r, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      exact hroot_eval r hr
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le Q.roots)
    have hcr := Polynomial.card_roots' Q
    omega
  have hcoeff_zero : ∀ k : Fin pb.dim,
      ∑ j : ι, φ (bR.repr x j) * φK (pb.basis.repr (algebraMap E.O' L (b j)) k) = 0 := fun k ↦ by
    have hq : (Polynomial.lcoeff ℂ k.1) Q = 0 := by rw [hQ_zero, map_zero]
    dsimp only [Q] at hq
    rw [map_sum] at hq
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      change (Polynomial.monomial l.1 _).coeff k.1 = 0
      simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hlk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hq
    simpa [Polynomial.coeff_monomial] using hq
  let bL : Module.Basis ι K L := Module.Basis.mk
    (v := fun j : ι ↦ algebraMap E.O' L (b j))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hclear : ∃ (D : ℤ_[p]) (gO : ι → ℤ_[p]), D ≠ 0 ∧
          ∀ j, algebraMap ℤ_[p] K D * g j = algebraMap ℤ_[p] K (gO j) := by
        choose a d hd hgd using fun j ↦ IsFractionRing.div_surjective (A := ℤ_[p]) (g j)
        refine ⟨∏ j : ι, d j, fun j ↦ a j * ∏ l ∈ Finset.univ.erase j, d l,
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hd j), fun j ↦ ?_⟩
        rw [← hgd j, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          mul_right_comm, mul_div_cancel₀ _ (fun h0 ↦ nonZeroDivisors.ne_zero (hd j)
            (IsFractionRing.injective ℤ_[p] K (h0.trans (map_zero _).symm))), map_mul, map_prod]
      obtain ⟨D, gO, hD0, hgO⟩ := hclear
      have hsumO : ∑ j : ι, gO j • b j = 0 := by
        apply IsFractionRing.injective E.O' L
        rw [map_zero, map_sum]
        have hmul := congrArg (fun z : L ↦ algebraMap ℤ_[p] L D * z) hg
        rw [mul_zero, Finset.mul_sum] at hmul
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmul
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℤ_[p] E.O' L,
          IsScalarTower.algebraMap_apply ℤ_[p] K L, ← hgO j, map_mul, mul_assoc,
          Algebra.smul_def, ← IsScalarTower.algebraMap_apply ℤ_[p] K L]
      have hgO0 : ∀ j, gO j = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent gO hsumO
      intro j
      have hDK : algebraMap ℤ_[p] K D ≠ 0 := fun h ↦
        hD0 (IsFractionRing.injective ℤ_[p] K (h.trans (map_zero _).symm))
      exact mul_left_cancel₀ hDK (by rw [hgO j, hgO0 j, map_zero, mul_zero]))
    (by
      rw [top_le_iff]; ext y; refine iff_of_true ?_ trivial
      obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := E.O') y
      obtain ⟨c, e, hc0, hde⟩ := exists_denom_mul_eq_algebraMap_padicInt (p := p) (nonZeroDivisors.ne_zero hd)
      have hcK : algebraMap ℤ_[p] K c ≠ 0 := fun h ↦
        hc0 (IsFractionRing.injective ℤ_[p] K (h.trans (map_zero _).symm))
      have hcL : algebraMap E.O' L (algebraMap ℤ_[p] E.O' c) ≠ 0 := by
        rw [← IsScalarTower.algebraMap_apply ℤ_[p] E.O' L, IsScalarTower.algebraMap_apply ℤ_[p] K L]
        exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap K L) (algebraMap K L).injective
          (mem_nonZeroDivisors_of_ne_zero hcK)
      have hdL : algebraMap E.O' L d ≠ 0 := fun h ↦
        nonZeroDivisors.ne_zero hd (IsFractionRing.injective E.O' L (h.trans (map_zero _).symm))
      have hae : algebraMap E.O' L a / algebraMap E.O' L d =
          ∑ j : ι, (algebraMap ℤ_[p] K (b.repr (a * e) j) / algebraMap ℤ_[p] K c) •
            algebraMap E.O' L (b j) := by
        rw [div_eq_iff hdL]
        have h1 : algebraMap E.O' L a * algebraMap E.O' L (algebraMap ℤ_[p] E.O' c) =
            algebraMap E.O' L (a * e) * algebraMap E.O' L d := by
          rw [← map_mul, ← map_mul, ← hde]; congr 1; ring
        have h2 : (∑ j : ι, (algebraMap ℤ_[p] K (b.repr (a * e) j) / algebraMap ℤ_[p] K c) •
            algebraMap E.O' L (b j)) * algebraMap E.O' L (algebraMap ℤ_[p] E.O' c) =
            algebraMap E.O' L (a * e) := by
          rw [Finset.sum_mul]
          have hterm (j : ι) :
              ((algebraMap ℤ_[p] K (b.repr (a * e) j) / algebraMap ℤ_[p] K c) •
                algebraMap E.O' L (b j)) * algebraMap E.O' L (algebraMap ℤ_[p] E.O' c) =
                algebraMap E.O' L (b.repr (a * e) j • b j) := by
            rw [Algebra.smul_def, map_div₀, mul_right_comm,
              ← IsScalarTower.algebraMap_apply ℤ_[p] E.O' L,
              IsScalarTower.algebraMap_apply ℤ_[p] K L,
              div_mul_cancel₀ _ (map_ne_zero_of_mem_nonZeroDivisors (algebraMap K L)
                (algebraMap K L).injective (mem_nonZeroDivisors_of_ne_zero hcK)),
              ← IsScalarTower.algebraMap_apply ℤ_[p] K L,
              IsScalarTower.algebraMap_apply ℤ_[p] E.O' L, ← map_mul, Algebra.smul_def]
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← map_sum, b.sum_repr]
        exact mul_right_cancel₀ hcL (by rw [mul_right_comm, h2, h1])
      rw [hae]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨j, rfl⟩)))
  have hbL_eq (j : ι) : bL j = algebraMap E.O' L (b j) := by simp [bL]
  have hsum_pb : ∑ k : Fin pb.dim,
      (∑ j : ι, φ (bR.repr x j) * φK (pb.basis.repr (bL j) k)) * φK (bL.repr (pb.basis k) i) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp_rw [hbL_eq]; rw [hcoeff_zero k, zero_mul]
  simp_rw [Finset.sum_mul] at hsum_pb
  rw [Finset.sum_comm] at hsum_pb
  have hkronecker (j : ι) :
      ∑ k : Fin pb.dim, φ (bR.repr x j) * φK (pb.basis.repr (bL j) k) * φK (bL.repr (pb.basis k) i) =
        if j = i then φ (bR.repr x i) else 0 := by
    have h1 : ∑ k : Fin pb.dim, φ (bR.repr x j) * φK (pb.basis.repr (bL j) k) *
        φK (bL.repr (pb.basis k) i) =
        φ (bR.repr x j) * φK (∑ k : Fin pb.dim, pb.basis.repr (bL j) k * bL.repr (pb.basis k) i) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]
    have h2 : ∑ k : Fin pb.dim, pb.basis.repr (bL j) k * bL.repr (pb.basis k) i =
        bL.repr (bL j) i := by
      change _ = Finsupp.applyAddHom i (bL.repr (bL j))
      conv_rhs => rw [← pb.basis.sum_repr (bL j)]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Finsupp.applyAddHom, map_smul, smul_eq_mul]
    rw [h1, h2, bL.repr_self]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, Ne.symm hji]
  simp_rw [hkronecker] at hsum_pb
  simpa using hsum_pb

/-- `extRing E R` is finite and torsion-free over `ℤ_[p]`, hence separated by `extRing E R →+* ℂ`. -/
theorem complex_separates_extRing {p : ℕ} [Fact p.Prime] (E : UnramifiedPadicExt p)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R] :
    ∀ x : extRing E R, (∀ φ : extRing E R →+* ℂ, φ x = 0) → x = 0 := by
  have : Module.IsTorsionFree ℤ_[p] E.O' := isTorsionFree_padicInt_of_dvr E.O'
  have : Module.Finite ℤ_[p] (extRing E R) := Module.Finite.trans R (extRing E R)
  have : Module.Free ℤ_[p] E.O' := Module.free_of_finite_type_torsion_free'
  have : Module.Free ℤ_[p] R := Module.free_of_finite_type_torsion_free'
  exact complex_separates_of_isReduced_finite_torsionFree (p := p)

/-- Transport an `UnramifiedPadicExt p` across any `ℤ_[p]`-algebra equivalence `E.O' ≃ₐ[ℤ_[p]] O'`. -/
def unramifiedPadicExtOfAlgEquiv {p : ℕ} [Fact p.Prime] (E : UnramifiedPadicExt p)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[p] O'] [Module.Finite ℤ_[p] O'] (e : E.O' ≃ₐ[ℤ_[p]] O') :
    UnramifiedPadicExt p where
  O' := O'
  Gal := E.Gal
  act σ := (e.symm.trans (E.act σ)).trans e
  t := e E.t
  ht_trace := by
    have h : ∑ σ : E.Gal, e (E.act σ E.t) = e (∑ σ : E.Gal, E.act σ E.t) := (map_sum e _ _).symm
    simp [h, E.ht_trace]
  πO := E.πO.comp e.symm.toLinearMap
  hπO_trace a := by
    change algebraMap ℤ_[p] O' (E.πO (e.symm a)) = ∑ σ : E.Gal, e (E.act σ (e.symm (e E.t * a)))
    rw [← e.commutes (E.πO (e.symm a)), E.hπO_trace (e.symm a), map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [map_mul]
  hπO_one := by change E.πO (e.symm 1) = 1; rw [map_one, E.hπO_one]

end ReducedExtRing

end Lib.HilbertModularForms.Silliman.ConstTerm
