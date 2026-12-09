module

public import Lib.BrumerStark.Interface.EisensteinCongruenceDatum
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.TwistedProj
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Non-Zerodivisor `ℓ`-Power Divisibility in `R_Ψ` (DK §7.1, §9.3, Thm 9.10)

Proves the three algebraic lemmas on `R_Ψ = R / Ann_R(θ)` (where `R = chiComponent O G G' χ`
and `O` is a finite `ℤ_[ℓ]`-DVR):

* `algebraMap_padicInt_injective_of_dvr`: `ℤ_[ℓ] → O` is injective (since `O` is not a field);
* `theta_mem_nonZeroDivisors_RΨ`: `Θ^# ∈ R_Ψ` is a non-zerodivisor (DK §7.1, `dk.txt L2357`);
* `exists_pow_ell_mem_span_of_mem_nonZeroDivisors` and `exists_pow_ell_mem_span_theta`:
  every non-zerodivisor `z ∈ R_Ψ` divides some power `ℓ^m` in `R_Ψ` (used in DK §9.3 for
  `E.x * Θ^#` and in DK Thm 9.10 `dk.txt L4218` for `Θ^#`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark.Ribet

section NonZeroDivisors

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)}

/-- Any finite `ℤ_[ℓ]`-DVR `O` has injective structure map `ℤ_[ℓ] → O`: if `ℓ = 0` in `O`, then
`O` would be a finite-dimensional algebra over `ℤ_[ℓ] / (ℓ) ≃ 𝔽_ℓ`, hence a finite domain, hence
a field, contradicting `IsDiscreteValuationRing.not_a_field`. -/
theorem algebraMap_padicInt_injective_of_dvr :
    Function.Injective (algebraMap ℤ_[ℓ] O) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨n, u, rfl⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 PadicInt.irreducible_p
  rw [map_mul, map_pow, (IsUnit.map (algebraMap ℤ_[ℓ] O) u.isUnit).mul_right_eq_zero] at hx
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hx
  have hℓO : (ℓ : O) = 0 := by simpa using (pow_eq_zero_iff hn).mp hx
  have hker : Ideal.span {(ℓ : ℤ_[ℓ])} ≤ RingHom.ker (algebraMap ℤ_[ℓ] O) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simpa using hℓO
  let q : (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) →+* O :=
    Ideal.Quotient.lift (Ideal.span {(ℓ : ℤ_[ℓ])}) (algebraMap ℤ_[ℓ] O) fun _ h ↦ hker h
  have : Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) := by
    have hkeq : RingHom.ker PadicInt.toZMod = Ideal.span {(ℓ : ℤ_[ℓ])} :=
      PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p
    rw [← hkeq]
    exact Finite.of_injective _ (RingHom.kerLift_injective PadicInt.toZMod)
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' ℤ_[ℓ] O
  let g : (Fin m → (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])})) → O :=
    fun v ↦ ∑ i : Fin m, q (v i) * f (Pi.single i 1)
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨w, rfl⟩ := hf y
    refine ⟨fun i ↦ Ideal.Quotient.mk _ (w i), ?_⟩
    have hw : w = ∑ i : Fin m, w i • Pi.single i (1 : ℤ_[ℓ]) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
    rfl
  have : Finite O := Finite.of_surjective g hg
  have hF : IsField O := Finite.isField_of_domain O
  exact IsDiscreteValuationRing.not_a_field O <| (Submodule.eq_bot_iff _).mpr fun a ha ↦ by
    by_contra ha0
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel ha0
    exact (IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)) ha

private theorem exists_complement_of_coprime_index {G : Type*} [CommGroup G] [Finite G]
    {G' : Subgroup G} {ℓ : ℕ} (hcop : Nat.Coprime (Nat.card G') ℓ)
    (hidx : ∃ k : ℕ, G'.index = ℓ ^ k) :
    ∃ P : Subgroup G, P.IsComplement' G' := by
  obtain ⟨k, hk⟩ := hidx
  let P : Subgroup G := (powMonoidHom (ℓ ^ k) : G →* G).ker
  refine ⟨P, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [Subgroup.disjoint_def]
    intro g hgP hgG'
    have h1 : g ^ (ℓ ^ k) = 1 := hgP
    have h2 : g ^ Nat.card G' = 1 := by
      let := Fintype.ofFinite G'
      rw [Nat.card_eq_fintype_card]
      exact congrArg Subtype.val (pow_card_eq_one (x := (⟨g, hgG'⟩ : G')))
    have hcopk : Nat.Coprime (Nat.card G') (ℓ ^ k) := hcop.pow_right k
    have hdvd : orderOf g ∣ Nat.gcd (Nat.card G') (ℓ ^ k) :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h2) (orderOf_dvd_iff_pow_eq_one.mpr h1)
    rw [hcopk.gcd_eq_one, Nat.dvd_one] at hdvd
    exact orderOf_eq_one_iff.mp hdvd
  · refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    have hcopk : Nat.Coprime (Nat.card G') (ℓ ^ k) := hcop.pow_right k
    have hbez : (1 : ℤ) = (Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k) +
        ((ℓ ^ k : ℕ) : ℤ) * (Nat.card G').gcdB (ℓ ^ k) := by
      simpa [hcopk.gcd_eq_one] using Nat.gcd_eq_gcd_ab (Nat.card G') (ℓ ^ k)
    refine ⟨g ^ ((Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k)), ?_,
      g ^ (((ℓ ^ k : ℕ) : ℤ) * (Nat.card G').gcdB (ℓ ^ k)), ?_, ?_⟩
    · change (g ^ ((Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k))) ^ (ℓ ^ k) = 1
      have hcard : Nat.card G' * (ℓ ^ k) = Nat.card G := by
        rw [← hk, Subgroup.card_mul_index]
      have hgcard : g ^ Nat.card G = 1 := by
        let := Fintype.ofFinite G
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [← zpow_natCast, ← zpow_mul,
        show (Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k) * (ℓ ^ k : ℕ) =
          (Nat.card G : ℤ) * (Nat.card G').gcdA (ℓ ^ k) by push_cast [← hcard]; ring,
        zpow_mul, zpow_natCast, hgcard, one_zpow]
    · have hgℓ : g ^ (ℓ ^ k) ∈ G' := by
        let := Fintype.ofFinite (G ⧸ G')
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hk, Subgroup.index_eq_card,
          Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [zpow_mul, zpow_natCast]
      exact G'.zpow_mem hgℓ _
    · dsimp only
      rw [← zpow_add, ← hbez, zpow_one]

private noncomputable def chiComponentEquivMonoidAlgebra {O G : Type}
    [CommRing O] [CommGroup G] {P G' : Subgroup G} (hPG' : P.IsComplement' G') (χ : G' →* Oˣ) :
    chiComponent O G G' χ ≃ₐ[O] MonoidAlgebra O P := by
  let I : Ideal (MonoidAlgebra O G) := Ideal.span (Set.range fun g : G' ↦
    MonoidAlgebra.single (g : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ g : O))
  let f := MonoidAlgebra.componentProj hPG' χ
  let ι := MonoidAlgebra.mapDomainAlgHom O O P.subtype
  have hker : I = RingHom.ker f := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨g, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MonoidAlgebra.componentProj_single_right,
        ← OneMemClass.coe_one P, MonoidAlgebra.componentProj_single_left, one_mul, sub_self]
    · intro x hx
      have hsub : ∀ y : MonoidAlgebra O G, y - ι (f y) ∈ I := fun y ↦ by
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          rw [map_add, map_add,
            show a + b - (ι (f a) + ι (f b)) = (a - ι (f a)) + (b - ι (f b)) by abel]
          exact I.add_mem ha hb
        | single g a =>
          obtain ⟨⟨p, h⟩, rfl⟩ := hPG'.prodMulEquiv.surjective g
          rw [Subgroup.IsComplement'.prodMulEquiv_apply]
          simp only [f, ι, MonoidAlgebra.componentProj_single_mul,
            MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
            Subgroup.coe_subtype]
          have heq : MonoidAlgebra.single ((p : G) * (h : G)) a -
              MonoidAlgebra.single (p : G) (a * (χ h : O)) =
              MonoidAlgebra.single (p : G) a *
                (MonoidAlgebra.single (h : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ h : O)) := by
            simp [mul_sub, MonoidAlgebra.single_mul_single]
          rw [heq]
          exact I.mul_mem_left _ (Ideal.subset_span ⟨h, rfl⟩)
      have hx0 : f x = 0 := RingHom.mem_ker.mp hx
      simpa [hx0] using hsub x
  exact (Ideal.quotientEquivAlgOfEq O hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (MonoidAlgebra.componentProj_surjective hPG' χ))

private theorem isReduced_monoidAlgebra_of_charZero {O P : Type*} [CommRing O] [IsDomain O]
    [CharZero O] [CommGroup P] [Finite P] :
    IsReduced (MonoidAlgebra O P) := by
  let K := FractionRing O
  let Kbar := AlgebraicClosure K
  have hOK : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hOKbar : Function.Injective ((algebraMap K Kbar).comp (algebraMap O K)) :=
    (algebraMap K Kbar).injective.comp hOK
  have : CharZero Kbar :=
    ⟨fun m n h ↦ CharZero.cast_injective <| hOKbar <| by simpa using h⟩
  let := Fintype.ofFinite P
  have hexp : Monoid.exponent P ∣ Fintype.card P :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one
  have hne0 : Monoid.exponent P ≠ 0 := fun h0 ↦ Fintype.card_ne_zero (zero_dvd_iff.mp (h0 ▸ hexp))
  have : NeZero ((Monoid.exponent P : ℕ) : Kbar) := ⟨Nat.cast_ne_zero.mpr hne0⟩
  have : HasEnoughRootsOfUnity Kbar (Monoid.exponent P) := inferInstance
  let j := MonoidAlgebra.mapRingHom P ((algebraMap K Kbar).comp (algebraMap O K))
  have hj : Function.Injective j := by
    intro a b hab
    ext p
    apply hOKbar
    simpa [j] using congrArg (fun z : MonoidAlgebra Kbar P ↦ z.coeff p) hab
  refine ⟨fun x ⟨k, hk⟩ ↦ ?_⟩
  have h1 : (Set.jointEval (Set.univ : Set (P →* Kbarˣ)) (j x)) ^ k = 0 := by
    rw [← map_pow, ← map_pow, hk, map_zero, map_zero]
  have h2 : Set.jointEval (Set.univ : Set (P →* Kbarˣ)) (j x) = 0 :=
    IsReduced.eq_zero _ ⟨k, h1⟩
  exact hj (Set.jointEval_injective (by simpa using h2))

/-- In `R_Ψ = R / Ann_R(θ)` (for `R = chiComponent O G G' χ`), the image `trivialZeroFreeTheta θ`
is a non-zerodivisor (DK §7.1, `dk.txt L2357`). -/
theorem theta_mem_nonZeroDivisors_RΨ
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (θ : chiComponent O (H ≃ₐ[F] H) G' χ) :
    trivialZeroFreeTheta θ ∈
      nonZeroDivisors (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] O) := algebraMap_padicInt_injective_of_dvr
  have : CharZero O := ⟨fun m n h ↦ CharZero.cast_injective <| hinj <| by simpa using h⟩
  obtain ⟨P, hPG'⟩ := exists_complement_of_coprime_index hG'_coprime hG'_index
  let e := chiComponentEquivMonoidAlgebra hPG' χ
  have : Finite P := inferInstance
  have hredP : IsReduced (MonoidAlgebra O P) := isReduced_monoidAlgebra_of_charZero
  have hredR : IsReduced (chiComponent O (H ≃ₐ[F] H) G' χ) :=
    ⟨fun x ⟨k, hk⟩ ↦ e.injective <|
      (IsReduced.eq_zero (e x) ⟨k, by rw [← map_pow, hk, map_zero]⟩).trans (map_zero e).symm⟩
  have hleft : ∀ y : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ,
      trivialZeroFreeTheta θ * y = 0 → y = 0 := fun y hy ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hy
    change θ * (θ * r) = 0 at hy
    have h0 : θ * r = 0 := IsReduced.eq_zero _ ⟨2, by rw [sq]; linear_combination r * hy⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h0
  exact mem_nonZeroDivisors_iff.mpr ⟨hleft, fun y hy ↦ hleft y (mul_comm y _ ▸ hy)⟩

private theorem exists_pow_ell_mem_span_of_finite_torsionFree {ℓ : ℕ} [Fact ℓ.Prime]
    {RΨ : Type*} [CommRing RΨ] [Algebra ℤ_[ℓ] RΨ]
    [Module.Finite ℤ_[ℓ] RΨ] [Module.IsTorsionFree ℤ_[ℓ] RΨ]
    {z : RΨ} (hz : z ∈ nonZeroDivisors RΨ) :
    ∃ m : ℕ, (ℓ : RΨ) ^ m ∈ Ideal.span {z} := by
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[ℓ]) (M := RΨ)
  let f : RΨ →ₗ[ℤ_[ℓ]] RΨ := Algebra.lmul ℤ_[ℓ] RΨ z
  have hf_inj : Function.Injective f := fun x y hxy ↦
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hz).1 (x - y) (by
      have h : z * x = z * y := hxy
      linear_combination h))
  let A : Matrix (Fin n) (Fin n) ℤ_[ℓ] := LinearMap.toMatrix b b f
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let y : RΨ := ∑ j : Fin n, v j • b j
    have hy0 : y ≠ 0 := fun hy ↦ hv0 <| funext fun i ↦ by
      simpa [y, Finsupp.single_apply] using congrArg (b.coord i) hy
    have hfy : f y = 0 := b.repr.injective <| Finsupp.ext fun i ↦ by
      have hi := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A, LinearMap.toMatrix_apply] at hi
      simpa [y, map_sum, map_smul, Finset.sum_apply, mul_comm] using hi
    exact hy0 (hf_inj (hfy.trans (map_zero f).symm))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ℤ_[ℓ]
  obtain ⟨r, u, hdet_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hdet_ne hϖ
  have hℓ0 : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨s, v, hℓ_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hℓ0 hϖ
  have hs_ne : s ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one] at hℓ_eq
    exact PadicInt.p_nonunit (hℓ_eq ▸ v.isUnit)
  have hdvd : A.det ∣ (ℓ : ℤ_[ℓ]) ^ r := by
    rw [hdet_eq, hℓ_eq, mul_pow, ← pow_mul]
    exact mul_dvd_mul u.isUnit.dvd (pow_dvd_pow ϖ (Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero hs_ne)))
  let M : Matrix (Fin n) (Fin n) RΨ := z • 1 - A.map (algebraMap ℤ_[ℓ] RΨ)
  have hMb : M.transpose.mulVec (b : Fin n → RΨ) = 0 := by
    ext j
    have hfz : z * b j = ∑ i : Fin n, algebraMap ℤ_[ℓ] RΨ (A i j) * b i := by
      change f (b j) = _
      conv_lhs => rw [← b.sum_repr (f (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def]
      congr 1
      exact congrArg (algebraMap ℤ_[ℓ] RΨ) (LinearMap.toMatrix_apply b b f i j).symm
    change ∑ i : Fin n, (z * (if i = j then (1 : RΨ) else 0) - algebraMap ℤ_[ℓ] RΨ (A i j)) * b i = 0
    calc ∑ i : Fin n, (z * (if i = j then (1 : RΨ) else 0) - algebraMap ℤ_[ℓ] RΨ (A i j)) * b i
        = ∑ i : Fin n, (z * (if i = j then b i else 0) - algebraMap ℤ_[ℓ] RΨ (A i j) * b i) :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = z * b j - ∑ i : Fin n, algebraMap ℤ_[ℓ] RΨ (A i j) * b i := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']; simp
      _ = 0 := sub_eq_zero.mpr hfz
  have hMdet_b : ∀ j : Fin n, M.det * b j = 0 := fun j ↦ by
    have hmul : (M.transpose.adjugate * M.transpose).mulVec (b : Fin n → RΨ) = 0 := by
      rw [← Matrix.mulVec_mulVec, hMb, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact congrFun hmul j
  have hMdet : M.det = 0 := by
    calc M.det = M.det * (1 : RΨ) := (mul_one _).symm
      _ = M.det * ∑ j : Fin n, algebraMap ℤ_[ℓ] RΨ (b.repr 1 j) * b j := by
          congr 1; conv_lhs => rw [← b.sum_repr 1]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]
      _ = ∑ j : Fin n, algebraMap ℤ_[ℓ] RΨ (b.repr 1 j) * (M.det * b j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hMdet_b j, mul_zero]
  let q := Ideal.Quotient.mk (Ideal.span {z})
  have hqM : M.map q = -(A.map (q.comp (algebraMap ℤ_[ℓ] RΨ))) := by
    ext i j
    have hqz : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp [M, q, hqz]
  have hqdet : q (algebraMap ℤ_[ℓ] RΨ A.det) = 0 := by
    have h0 : (M.map q).det = 0 := by
      change (q.mapMatrix M).det = 0; rw [← RingHom.map_det, hMdet, map_zero]
    rw [hqM, Matrix.det_neg, Fintype.card_fin] at h0
    change (-1 : RΨ ⧸ Ideal.span {z}) ^ n * ((q.comp (algebraMap ℤ_[ℓ] RΨ)).mapMatrix A).det = 0 at h0
    rw [← RingHom.map_det, RingHom.comp_apply] at h0
    simpa [← mul_assoc, ← pow_add, ← two_mul, pow_mul] using
      congrArg ((-1 : RΨ ⧸ Ideal.span {z}) ^ n * ·) h0
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨r, ?_⟩
  rw [show (ℓ : RΨ) ^ r = algebraMap ℤ_[ℓ] RΨ c * algebraMap ℤ_[ℓ] RΨ A.det by
    simpa [mul_comm] using congrArg (algebraMap ℤ_[ℓ] RΨ) hc]
  exact Ideal.mul_mem_left _ _ (Ideal.Quotient.eq_zero_iff_mem.mp hqdet)

/-- For any non-zerodivisor `z` in `R_Ψ`, some power of `ℓ` lies in `Ideal.span {z}`.
Proof sketch: `R = chiComponent O G G' χ ≃ O[G_ℓ]` is finite free over `ℤ_[ℓ]`
(via `algebraMap_padicInt_injective_of_dvr`), hence `R_Ψ = R / Ann_R(θ)` is `ℤ_[ℓ]`-torsion-free
and finite, hence finite free over the PID `ℤ_[ℓ]`. Multiplication by `z` is an injective
`ℤ_[ℓ]`-linear endomorphism of `R_Ψ`, so its determinant `d ∈ ℤ_[ℓ]` is nonzero, equals `u * ℓ^m`
for `u ∈ ℤ_[ℓ]ˣ`, and by `Matrix.mul_adjugate` lies in `Ideal.span {z}` in `R_Ψ`. -/
theorem exists_pow_ell_mem_span_of_mem_nonZeroDivisors
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (θ : chiComponent O (H ≃ₐ[F] H) G' χ)
    {z : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ}
    (hz : z ∈ nonZeroDivisors (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)) :
    ∃ m : ℕ, (ℓ : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ m ∈ Ideal.span {z} := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹NumberField.IsCMField H›
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] O) := algebraMap_padicInt_injective_of_dvr
  have htfO : Module.IsTorsionFree ℤ_[ℓ] O := ⟨fun {a} ha b c hbc ↦ by
    have hbc' : algebraMap ℤ_[ℓ] O a * b = algebraMap ℤ_[ℓ] O a * c := by
      simpa [Algebra.smul_def] using hbc
    exact mul_left_cancel₀ (fun h0 ↦ ha.ne_zero (hinj (h0.trans (map_zero _).symm))) hbc'⟩
  obtain ⟨P, hPG'⟩ := exists_complement_of_coprime_index hG'_coprime hG'_index
  let e := chiComponentEquivMonoidAlgebra hPG' χ
  have : Finite P := inferInstance
  have : Module.Finite ℤ_[ℓ] (MonoidAlgebra O P) := Module.Finite.trans O (MonoidAlgebra O P)
  have : Module.Finite ℤ_[ℓ] (chiComponent O (H ≃ₐ[F] H) G' χ) :=
    Module.Finite.equiv (e.symm.toLinearEquiv.restrictScalars ℤ_[ℓ])
  have : Module.Finite ℤ_[ℓ] (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ_[ℓ] (annihilatorIdeal θ)).toLinearMap
      Ideal.Quotient.mk_surjective
  have htfP : Module.IsTorsionFree ℤ_[ℓ] (MonoidAlgebra O P) := ⟨fun {a} ha x y hxy ↦ by
    ext p; exact htfO.isSMulRegular ha (congrArg (fun z : MonoidAlgebra O P ↦ z.coeff p) hxy)⟩
  have htfR : Module.IsTorsionFree ℤ_[ℓ] (chiComponent O (H ≃ₐ[F] H) G' χ) :=
    ⟨fun {a} ha x y hxy ↦ e.injective <| htfP.isSMulRegular ha <| by
      dsimp only at hxy
      have h1 := congrArg e hxy
      simpa only [Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply ℤ_[ℓ] O (chiComponent O (H ≃ₐ[F] H) G' χ),
        IsScalarTower.algebraMap_apply ℤ_[ℓ] O (MonoidAlgebra O P), AlgEquiv.commutes] using h1⟩
  have htfRΨ : Module.IsTorsionFree ℤ_[ℓ] (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
    ⟨fun {a} ha x y hxy ↦ by
      obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
      dsimp only at hxy; rw [← sub_eq_zero] at hxy ⊢
      have hxy' : Ideal.Quotient.mk (annihilatorIdeal θ) (a • (x' - y')) = 0 := by
        change Ideal.Quotient.mkₐ ℤ_[ℓ] (annihilatorIdeal θ) (a • (x' - y')) = 0
        rw [map_smul, map_sub, smul_sub]; exact hxy
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      rw [Ideal.Quotient.eq_zero_iff_mem] at hxy'
      change θ * (a • (x' - y')) = 0 at hxy'; change θ * (x' - y') = 0
      rw [mul_smul_comm] at hxy'
      exact htfR.isSMulRegular ha (hxy'.trans (smul_zero a).symm)⟩
  exact exists_pow_ell_mem_span_of_finite_torsionFree hz

/-- Corollary: some power `ℓ^m` is divisible by `Θ^#` in `R_Ψ` (DK Thm 9.10, `dk.txt L4218`). -/
theorem exists_pow_ell_mem_span_theta
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (θ : chiComponent O (H ≃ₐ[F] H) G' χ) :
    ∃ m : ℕ, (ℓ : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ^ m ∈
      Ideal.span {trivialZeroFreeTheta θ} :=
  exists_pow_ell_mem_span_of_mem_nonZeroDivisors hG'_coprime hG'_index χ θ
    (theta_mem_nonZeroDivisors_RΨ hG'_coprime hG'_index χ θ)

end NonZeroDivisors

end Lib.BrumerStark.Ribet
