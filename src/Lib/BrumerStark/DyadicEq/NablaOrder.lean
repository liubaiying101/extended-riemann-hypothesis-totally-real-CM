module

public import Lib.BrumerStark.ClassNumber.SmoothedZetaLeading
public import Lib.BrumerStark.DyadicEq.CompField
import Lib.BrumerStark.Core.SmoothedLValues
import Lib.BrumerStark.DyadicEq.ClassNumberTwo
import Lib.BrumerStark.DyadicEq.Coinvariants
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.FreeModule.CardQuotient

/-!
# Exact Order of `R_{Φ_j} ⊗ ∇` vs `R_{Φ_j} / (π_j θ)` (BS2 Proposition 4.1, `L347–361`)

Combines:
* `DyadicEq.Coinvariants` (algebraic `2`-adic order of `R_{Φ_j} ⊗_{R_hi} (R_hi ⊗ ∇)`),
* `DyadicEq.ClassNumberTwo` (analytic `2`-adic valuation of `∏_{α ∈ Φ_j} L_{S,T}(α, 0) / 2^g`),
* norm-index comparison `Nat.card (R_{Φ_j} ⧸ (a)) = 2 ^ PadicInt.valuation (Algebra.norm ℤ_2 a)`,

to establish BS2 Proposition 4.1 on every high-level cyclotomic component `j ∈ D.hiRange`:
`R_{Φ_j} ⊗_{R_hi} M_hi` is finite, `π_j θ ≠ 0`, and
`Nat.card (R_{Φ_j} ⊗_{R_hi} M_hi) = Nat.card (R_{Φ_j} ⧸ Ideal.span {π_j θ})`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicEq

/-! ### Principal quotient cardinality in `ℤ_2` and `dyadicCompRing j` -/

section NormCard

/-- For any nonzero `z : ℤ_2`, `Nat.card (ℤ_2 ⧸ (z)) = 2 ^ PadicInt.valuation z`. -/
theorem natCard_quotient_span_padicInt {z : ℤ_[2]} (hz : z ≠ 0) :
    Nat.card (ℤ_[2] ⧸ Ideal.span {z}) = 2 ^ (PadicInt.valuation z) := by
  have hspan : Ideal.span {z} = RingHom.ker (PadicInt.toZModPow z.valuation : ℤ_[2] →+* ZMod (2 ^ z.valuation)) := by
    rw [PadicInt.ker_toZModPow, Nat.cast_ofNat]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Associated.symm ⟨PadicInt.unitCoeff hz,
      by simpa [mul_comm, Nat.cast_ofNat] using (PadicInt.unitCoeff_spec hz).symm⟩)
  have : NeZero (2 ^ z.valuation) := ⟨pow_ne_zero z.valuation two_ne_zero⟩
  rw [Nat.card_congr ((Ideal.quotEquivOfEq hspan).trans (RingHom.quotientKerEquivOfSurjective
    fun k ↦ ⟨(k.val : ℤ_[2]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩)).toEquiv, Nat.card_zmod]

/-- For `j ≥ 1` and nonzero `a : dyadicCompRing j`, `Algebra.norm ℤ_2 a ≠ 0` and
`Nat.card (dyadicCompRing j ⧸ (a)) = 2 ^ PadicInt.valuation (Algebra.norm ℤ_2 a)`. -/
theorem norm_ne_zero_and_natCard_quotient_span_dyadicCompRing {j : ℕ} (hj : 1 ≤ j) {a : dyadicCompRing j} (ha : a ≠ 0) :
    Algebra.norm ℤ_[2] a ≠ 0 ∧ Nat.card (dyadicCompRing j ⧸ Ideal.span {a}) = 2 ^ (PadicInt.valuation (Algebra.norm ℤ_[2] a)) := by
  have : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj
  have hmon := dyadicCyclotomicPoly_monic j
  have : Module.Free ℤ_[2] (dyadicCompRing j) := hmon.free_adjoinRoot
  have : Module.Finite ℤ_[2] (dyadicCompRing j) := hmon.finite_adjoinRoot
  have hnorm_ne : Algebra.norm ℤ_[2] a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  refine ⟨hnorm_ne, ?_⟩
  let f := Algebra.lmul ℤ_[2] (dyadicCompRing j) a
  have hf_det : LinearMap.det f = Algebra.norm ℤ_[2] a := (Algebra.norm_apply ℤ_[2] a).symm
  have hrange : (Ideal.span {a}).restrictScalars ℤ_[2] = LinearMap.range f := by
    ext x; simp only [Submodule.restrictScalars_mem, Ideal.mem_span_singleton, LinearMap.mem_range]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩
  rw [Nat.card_congr (show (dyadicCompRing j ⧸ Ideal.span {a}) ≃ (dyadicCompRing j ⧸ LinearMap.range f) from
      (Submodule.quotEquivOfEq ((Ideal.span {a}).restrictScalars ℤ_[2]) (LinearMap.range f) hrange).toEquiv),
    LinearMap.card_quotient_range_eq_card_quotient_span_det (hf_det ▸ hnorm_ne), hf_det, natCard_quotient_span_padicInt hnorm_ne]

end NormCard

/-! ### Stickelberger norm on `dyadicCompRing j` and BS2 Proposition 4.1 -/

section Prop41

private lemma monic_X_pow_add_one (R : Type*) [CommRing R] (j : ℕ) : (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial R).Monic := by
  rw [← Polynomial.C_1]; exact Polynomial.monic_X_pow_add_C 1 (pow_ne_zero _ two_ne_zero)

private lemma natDegree_X_pow_add_one (R : Type*) [CommRing R] [Nontrivial R] (j : ℕ) :
    (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial R).natDegree = 2 ^ (j - 1) := by
  rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_pow_add_C

private lemma root_pow_add_one (R : Type*) [CommRing R] (j : ℕ) :
    (AdjoinRoot.root (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial R)) ^ (2 ^ (j - 1)) + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial R)
  rwa [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h

private lemma eval₂_of_mem_roots {j : ℕ} {ζ : ℂ} (hζ : ζ ∈ (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ).roots.toFinset) :
    (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ).eval₂ (Algebra.ofId ℂ ℂ) ζ = 0 := by
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
  simpa using Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hζ)

private lemma norm_adjoinRoot_X_pow_add_one_map {R : Type*} [CommRing R] [Nontrivial R]
    (f : ℤ →+* R) (j : ℕ) (a : AdjoinRoot (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℤ)) :
    f (Algebra.norm ℤ a) = Algebra.norm R (AdjoinRoot.lift ((AdjoinRoot.of (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial R)).comp f)
      (AdjoinRoot.root _) (by rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, root_pow_add_one R j]) a) := by
  let bℤ := (AdjoinRoot.powerBasis' (monic_X_pow_add_one ℤ j)).basis.reindex (finCongr (natDegree_X_pow_add_one ℤ j))
  let bR := (AdjoinRoot.powerBasis' (monic_X_pow_add_one R j)).basis.reindex (finCongr (natDegree_X_pow_add_one R j))
  let g : AdjoinRoot (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℤ) →+* AdjoinRoot (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial R) :=
    AdjoinRoot.lift ((AdjoinRoot.of _).comp f) (AdjoinRoot.root _)
      (by rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, root_pow_add_one R j])
  have hg_b : ∀ i : Fin (2 ^ (j - 1)), g (bℤ i) = bR i := fun i ↦ by
    simp [bℤ, bR, g, AdjoinRoot.powerBasis'_gen, AdjoinRoot.lift_root, finCongr]
  have hg_s : ∀ (c : ℤ) x, g (c • x) = f c • g x := fun c x ↦ by
    rw [Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, RingHom.comp_apply,
      ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
  have hmat : Algebra.leftMulMatrix bR (g a) = (Algebra.leftMulMatrix bℤ a).map f := by
    ext i k
    have hsum : g a * bR k = ∑ l, f (bℤ.repr (a * bℤ k) l) • bR l := by
      calc g a * bR k = g (a * bℤ k) := by rw [map_mul, hg_b]
        _ = g (∑ l, bℤ.repr (a * bℤ k) l • bℤ l) := by rw [bℤ.sum_repr]
        _ = ∑ l, f (bℤ.repr (a * bℤ k) l) • bR l := by simp only [map_sum, hg_s, hg_b]
    rw [Algebra.leftMulMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change bR.repr (g a * bR k) i = f (bℤ.repr (a * bℤ k) i); rw [hsum, map_sum]; simp [bR.repr_self, Finsupp.single_apply]
  rw [Algebra.norm_eq_matrix_det bℤ, Algebra.norm_eq_matrix_det bR, hmat, RingHom.map_det]; rfl

private lemma norm_complex_adjoinRoot_X_pow_add_one (j : ℕ)
    (x : AdjoinRoot (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ)) :
    Algebra.norm ℂ x = ∏ ζ : (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ).roots.toFinset,
      AdjoinRoot.liftAlgHom (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ) (Algebra.ofId ℂ ℂ) ζ.1 (eval₂_of_mem_roots ζ.2) x := by
  let Φ : Polynomial ℂ := Polynomial.X ^ (2 ^ (j - 1)) + 1
  have hΦ_monic := monic_X_pow_add_one ℂ j
  have : Module.Finite ℂ (AdjoinRoot Φ) := hΦ_monic.finite_adjoinRoot
  have hΦ_sep : Φ.Separable := by
    rw [show Φ = Polynomial.X ^ (2 ^ (j - 1)) - Polynomial.C (-1 : ℂ) by simp [Φ, sub_neg_eq_add]]
    exact Polynomial.separable_X_pow_sub_C (-1 : ℂ) (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)) (by norm_num)
  have hΦ_card : Φ.roots.toFinset.card = 2 ^ (j - 1) := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hΦ_sep), ← (IsAlgClosed.splits Φ).natDegree_eq_card_roots, natDegree_X_pow_add_one]
  let ev : AdjoinRoot Φ →ₐ[ℂ] (Φ.roots.toFinset → ℂ) :=
    AlgHom.pi fun ζ ↦ AdjoinRoot.liftAlgHom Φ (Algebra.ofId ℂ ℂ) ζ.1 (eval₂_of_mem_roots ζ.2)
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]; intro y hy; obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
    let p := q %ₘ Φ
    have hp_mk : AdjoinRoot.mk Φ p = AdjoinRoot.mk Φ q :=
      AdjoinRoot.mk_eq_mk.mpr ⟨-(q /ₘ Φ), by have h := Polynomial.modByMonic_add_div q Φ; linear_combination h⟩
    by_cases hp0 : p = 0
    · rw [← hp_mk, hp0, map_zero]
    · exfalso
      have hp_deg : p.natDegree < 2 ^ (j - 1) := by
        rw [← natDegree_X_pow_add_one ℂ j]
        exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (by
          rw [← Polynomial.degree_eq_natDegree hΦ_monic.ne_zero]; exact Polynomial.degree_modByMonic_lt q hΦ_monic)
      have hsub : Φ.roots.toFinset ⊆ p.roots.toFinset := fun ζ hζ ↦ Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp0).mpr (by simpa [ev, ← hp_mk] using congr_fun hy ⟨ζ, hζ⟩))
      have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)); omega
  have hfinrank : Module.finrank ℂ (AdjoinRoot Φ) = Module.finrank ℂ (Φ.roots.toFinset → ℂ) := by
    rw [(AdjoinRoot.powerBasis' hΦ_monic).finrank]; change Φ.natDegree = _
    rw [natDegree_X_pow_add_one, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hΦ_card]
  let e : AdjoinRoot Φ ≃ₐ[ℂ] (Φ.roots.toFinset → ℂ) := AlgEquiv.ofBijective ev
    ⟨hev_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp (show Function.Injective ev.toLinearMap from hev_inj)⟩
  rw [← Algebra.norm_eq_of_algEquiv e, Algebra.norm_eq_matrix_det (Pi.basisFun ℂ Φ.roots.toFinset),
    show Algebra.leftMulMatrix (Pi.basisFun ℂ Φ.roots.toFinset) (e x) = Matrix.diagonal (e x) by
      ext i k; simp [Algebra.leftMulMatrix_apply, Matrix.diagonal_apply, Pi.single_apply], Matrix.det_diagonal]; rfl

private lemma lift_comp_eq_of_single {R B G : Type*} [CommRing R] [CommRing B] [CommGroup G]
    (h : R →+* B) (φ : G →* R) (ψ : MonoidAlgebra ℤ G →+* B)
    (hsingle : ∀ σ (r : ℤ), (r : B) * h (φ σ) = ψ (MonoidAlgebra.single σ r)) (x : MonoidAlgebra ℤ G) :
    h (MonoidAlgebra.lift ℤ R G φ x) = ψ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add x y hx hy => simp only [map_add, hx, hy]
  | single σ r => simp [Algebra.smul_def, eq_intCast, hsingle σ r]

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

private lemma restrictNormal_cmConjAut (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j) (cmConjAut F H) = cmConjAut F (D.compField j) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  have hker : cmConjAut F H * D.γ ^ (2 ^ (j - 1)) ∈ (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j)).ker := by
    rw [IntermediateField.restrictNormalHom_ker]
    exact (IntermediateField.fixingSubgroup_fixedField (D.compSubgroup j)).symm ▸ Subgroup.mem_zpowers _
  rw [MonoidHom.mem_ker, map_mul, D.restrictNormal_gamma_pow_eq_cmConjAut hj] at hker
  rw [eq_inv_of_mul_eq_one_left hker, inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F (D.compField j))]

private lemma exists_oddGalChars_equiv_roots (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    ∃ e : ClassNumber.oddGalChars F (D.compField j) ≃ (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ).roots.toFinset,
      ∀ α, (e α).1 = (α.1 (AlgEquiv.restrictNormalHom (D.compField j) D.γ) : ℂ) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  let γK := AlgEquiv.restrictNormalHom (D.compField j) D.γ
  have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
  have hzmod1 : ∀ {M : Type} [Monoid M] (x : M) (hx : x ^ (2 ^ j) = 1), zmodPowHom x hx (Multiplicative.ofAdd 1) = x :=
    fun x hx ↦ by simp [zmodPowHom, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hj1))]
  have hgen : ∀ τ : D.compField j ≃ₐ[F] D.compField j, ∃ k : ℕ, γK ^ k = τ := fun τ ↦ by
    obtain ⟨σ, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective _ : Function.Surjective
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j))) τ
    obtain ⟨ε, k, rfl⟩ := D.hγ σ; cases ε
    · exact ⟨k, by simp [γK]⟩
    · exact ⟨2 ^ (j - 1) + k, by simp [pow_add, restrictNormal_cmConjAut D hj, ← D.restrictNormal_gamma_pow_eq_cmConjAut hj, γK]⟩
  have htop : Subgroup.zpowers γK = ⊤ := eq_top_iff.mpr fun τ _ ↦ by obtain ⟨k, rfl⟩ := hgen τ; exact ⟨k, zpow_natCast γK k⟩
  have hord : orderOf γK = 2 ^ j := by rw [← Nat.card_zpowers, htop, Subgroup.card_top, D.card_gal_compField hj]
  have : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
  have hγ_pow : γK ^ (2 ^ j) = 1 := hord ▸ pow_orderOf_eq_one γK
  let eK := MulEquiv.ofBijective (zmodPowHom γK hγ_pow) <| (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun τ ↦ let ⟨k, hk⟩ := hgen τ; ⟨Multiplicative.ofAdd (k : ZMod (2 ^ j)), by
      simpa [zmodPowHom, ZMod.val_natCast, ← hord, pow_mod_orderOf] using hk⟩, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, D.card_gal_compField hj]⟩
  have heK1 : eK (Multiplicative.ofAdd 1) = γK := hzmod1 γK hγ_pow
  refine ⟨
    { toFun := fun α ↦ ⟨(α.1 γK : ℂ), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (monic_X_pow_add_one ℂ j).ne_zero).mpr (by
        rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← Units.val_pow_eq_pow_val, ← map_pow]
        change (α.1 (γK ^ 2 ^ (j - 1)) : ℂ) + 1 = 0
        rw [← map_pow, D.restrictNormal_gamma_pow_eq_cmConjAut hj, (Finset.mem_filter.mp α.2).2]; simp))⟩
      invFun := fun ζ ↦
        let hζ_pow : (ζ.1 : ℂ) ^ (2 ^ (j - 1)) = -1 := by
          simpa [add_eq_zero_iff_eq_neg] using Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ζ.2)
        let u : ℂˣ := Units.mk0 ζ.1 fun h0 ↦ by rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at hζ_pow; norm_num at hζ_pow
        let hu : u ^ (2 ^ j) = 1 := Units.ext <| by
          rw [Units.val_pow_eq_pow_val, show (2 ^ j : ℕ) = 2 ^ (j - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hj1],
            pow_mul, Units.val_mk0, hζ_pow, Units.val_one]; norm_num
        let α := (zmodPowHom u hu).comp eK.symm.toMonoidHom
        ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← D.restrictNormal_gamma_pow_eq_cmConjAut hj, map_pow, map_pow, show α γK = u by simp [α, ← heK1, hzmod1]]
          exact Units.ext (by simp [u, hζ_pow])⟩⟩
      left_inv := fun α ↦ Subtype.ext <| MonoidHom.ext fun τ ↦ by
        obtain ⟨k, rfl⟩ := hgen τ
        simp only [map_pow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eK.symm_apply_eq.mpr heK1.symm, hzmod1]
        exact congrArg (· ^ k) (Units.ext rfl)
      right_inv := fun ζ ↦ Subtype.ext <| by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eK.symm_apply_eq.mpr heK1.symm, hzmod1, Units.val_mk0] },
    fun _ ↦ rfl⟩

/-- The `ℤ_2`-norm of the image of `Θ_{S,T} = Θ_sharp^#` in `R_{Φ_j}` is an integer `q : ℤ`
whose complex value equals `∏_{α ∈ oddGalChars F K_j} L_{S,T}(α, 0)`. -/
theorem exists_int_norm_dyadicCompRing_stickelberger (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    ∃ q : ℤ,
      (q : ℤ_[2]) = Algebra.norm ℤ_[2]
        (D.dyadicHiRingToComp j hj
          (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
            (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp))) ∧
      (q : ℂ) = ∏ α ∈ ClassNumber.oddGalChars F (D.compField j),
        smoothedLValueT F (D.compField j) D.S D.T α := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  let K := D.compField j
  let Rℤ := AdjoinRoot (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℤ)
  let ζℤ := AdjoinRoot.root (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℤ)
  have hj_mem := Finset.mem_Ioc.mp hj
  have h1lt : 1 < 2 ^ D.gammaExp := Nat.one_lt_two_pow (by omega)
  have hζ_pow : ζℤ ^ (2 ^ D.gammaExp) = 1 := by
    rw [show 2 ^ D.gammaExp = 2 ^ (j - 1) * 2 ^ (1 + (D.gammaExp - j)) by
        rw [← pow_add, show (j - 1) + (1 + (D.gammaExp - j)) = D.gammaExp by omega],
      pow_mul, eq_neg_of_add_eq_zero_left (root_pow_add_one ℤ j), pow_add, pow_mul, pow_one, show (-1 : Rℤ) ^ 2 = 1 by norm_num, one_pow]
  have : NeZero (2 ^ D.gammaExp) := ⟨pow_ne_zero D.gammaExp two_ne_zero⟩
  let φℤ : (H ≃ₐ[F] H) →* Rℤ :=
    ((zmodPowHom (-1 : Rℤ) (by norm_num)).coprod (zmodPowHom ζℤ hζ_pow)).comp D.galEquivProd.toMonoidHom
  have hφcm : φℤ (cmConjAut F H) = -1 := by simp [φℤ, zmodPowHom, show ZMod.val (1 : ZMod 2) = 1 from rfl]
  have hφγ : φℤ D.γ = ζℤ := by simp [φℤ, zmodPowHom, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt]
  let Θ := groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp
  let aℤ : Rℤ := MonoidAlgebra.lift ℤ Rℤ (H ≃ₐ[F] H) φℤ Θ
  refine ⟨Algebra.norm ℤ aℤ, ?_, ?_⟩
  · have hcast := norm_adjoinRoot_X_pow_add_one_map (Int.castRingHom ℤ_[2]) j aℤ
    rw [eq_intCast] at hcast; rw [hcast]; congr 1
    let g₂ : Rℤ →+* dyadicCompRing j :=
      AdjoinRoot.lift ((AdjoinRoot.of (dyadicCyclotomicPoly j)).comp (Int.castRingHom ℤ_[2]))
        (AdjoinRoot.root (dyadicCyclotomicPoly j))
        (by rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]; exact root_pow_add_one ℤ_[2] j)
    refine lift_comp_eq_of_single g₂ φℤ ((D.dyadicHiRingToComp j hj).toRingHom.comp (algebraMap _ _)) (fun σ r ↦ ?_) Θ
    have hcomp : g₂ (φℤ σ) = D.compMonoidHom j hj σ := by
      obtain ⟨ε, k, rfl⟩ := D.hγ σ
      cases ε <;> simp [map_mul, map_pow, D.compMonoidHom_cmConjAut, D.compMonoidHom_gamma,
        show g₂ (φℤ (cmConjAut F H)) = -1 by rw [hφcm, map_neg, map_one],
        show g₂ (φℤ D.γ) = AdjoinRoot.root (dyadicCyclotomicPoly j) by rw [hφγ]; dsimp only [g₂, ζℤ]; rw [AdjoinRoot.lift_root]]
    rw [hcomp]
    change (r : dyadicCompRing j) * D.compMonoidHom j hj σ = D.dyadicHiRingToComp j hj (Ideal.Quotient.mk _
      (Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℤ_[2]) (MonoidAlgebra.single σ r))))
    rw [MonoidAlgebra.mapRingHom_single]
    change _ = MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (H ≃ₐ[F] H) (D.compMonoidHom j hj) (MonoidAlgebra.single σ (r : ℤ_[2]))
    rw [MonoidAlgebra.lift_single, Algebra.smul_def, map_intCast]
  · have hcast := norm_adjoinRoot_X_pow_add_one_map (Int.castRingHom ℂ) j aℤ
    rw [eq_intCast] at hcast; rw [hcast, norm_complex_adjoinRoot_X_pow_add_one]
    obtain ⟨e, he⟩ := exists_oddGalChars_equiv_roots D hj
    rw [show (∏ α ∈ ClassNumber.oddGalChars F K, smoothedLValueT F K D.S D.T α) =
        ∏ α ∈ ClassNumber.oddGalChars F K, smoothedLValueT F K D.S D.T α⁻¹ from Finset.prod_bij (fun α _ ↦ α⁻¹)
        (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hα).2]⟩)
        (fun _ _ _ _ h ↦ inv_injective h)
        (fun α hα ↦ ⟨α⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hα).2]⟩, inv_inv α⟩) (fun _ _ ↦ rfl),
      ← Finset.prod_coe_sort (ClassNumber.oddGalChars F K)]
    refine Fintype.prod_equiv e.symm _ _ fun ζ ↦ ?_
    let α := e.symm ζ
    have hα_root : (α.1 (AlgEquiv.restrictNormalHom K D.γ) : ℂ) = ζ.1 := (he (e.symm ζ)).symm.trans (congrArg Subtype.val (e.apply_symm_apply ζ))
    let χ : (H ≃ₐ[F] H) →* ℂˣ := α.1.comp (AlgEquiv.restrictNormalHom K)
    have hgal : galCharToHecke F H χ⁻¹ = galCharToHecke F K α.1⁻¹ := by
      ext c; change (χ⁻¹ (TauCeti.ClassFieldTheory.ideleClassArtinMap F H c) : ℂ) = (α.1⁻¹ (TauCeti.ClassFieldTheory.ideleClassArtinMap F K c) : ℂ)
      simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, χ, MonoidHom.comp_apply, TauCeti.ClassFieldTheory.algEquivRestrictNormalHom_ideleClassArtinMap]
    have hL : smoothedLValueT F H D.S D.T χ⁻¹ = smoothedLValueT F K D.S D.T α.1⁻¹ := by
      dsimp only [smoothedLValueT]; congr 1
      · congr 1
        · generalize_proofs h1 _; revert h1; rw [hgal]; intro _; rfl
        · refine Finset.prod_congr rfl fun v _ ↦ congrArg (1 - ·) ?_
          split_ifs <;> first | rfl | (exfalso; rw [hgal] at *; contradiction) | rw [hgal]
      · refine Finset.prod_congr rfl fun v _ ↦ congrArg (1 - _ * ·) ?_
        split_ifs <;> first | rfl | (exfalso; rw [hgal] at *; contradiction) | rw [hgal]
    rw [← hL, ← hΘ χ⁻¹, ← char_sum_groupRingInvolution Θ_sharp χ]
    let gℂ : Rℤ →+* AdjoinRoot (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ) :=
      AdjoinRoot.lift ((AdjoinRoot.of (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ)).comp (Int.castRingHom ℂ))
        (AdjoinRoot.root _) (by rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, root_pow_add_one ℂ j])
    let evζ := AdjoinRoot.liftAlgHom (Polynomial.X ^ (2 ^ (j - 1)) + 1 : Polynomial ℂ) (Algebra.ofId ℂ ℂ) ζ.1 (eval₂_of_mem_roots ζ.2)
    have hχ_cm : (χ (cmConjAut F H) : ℂ) = -1 := by
      change (α.1 (AlgEquiv.restrictNormalHom (D.compField j) (cmConjAut F H)) : ℂ) = -1
      rw [restrictNormal_cmConjAut D hj, (Finset.mem_filter.mp α.2).2]; simp
    let ψℂ : MonoidAlgebra ℤ (H ≃ₐ[F] H) →ₐ[ℤ] ℂ := MonoidAlgebra.lift ℤ ℂ (H ≃ₐ[F] H)
      { toFun := fun σ ↦ (χ σ : ℂ), map_one' := by simp, map_mul' := by simp }
    refine (lift_comp_eq_of_single (evζ.toRingHom.comp gℂ) φℤ ψℂ.toRingHom (fun σ r ↦ ?_) Θ).trans
      (by simp [ψℂ, MonoidAlgebra.lift_apply, Finsupp.sum_fintype, zsmul_eq_mul, Θ])
    obtain ⟨ε, k, rfl⟩ := D.hγ σ
    have hcomp : evζ (gℂ (φℤ ((if ε then cmConjAut F H else 1) * D.γ ^ k))) = (χ ((if ε then cmConjAut F H else 1) * D.γ ^ k) : ℂ) := by
      cases ε <;> simp [map_mul, map_pow, hχ_cm, show (χ D.γ : ℂ) = ζ.1 by simp [χ, hα_root],
        show evζ (gℂ (φℤ (cmConjAut F H))) = -1 by rw [hφcm, map_neg, map_one, map_neg, map_one],
        show evζ (gℂ (φℤ D.γ)) = ζ.1 by rw [hφγ]; dsimp only [evζ, gℂ, ζℤ]; rw [AdjoinRoot.lift_root, AdjoinRoot.liftAlgHom_root]]
    change (r : ℂ) * evζ (gℂ (φℤ _)) = ψℂ (MonoidAlgebra.single _ r); rw [hcomp]; simp [ψℂ, MonoidAlgebra.lift_single, zsmul_eq_mul]

/-- Analytic quotient order on `R_{Φ_j}` for any `θ : R_hi` with `2^g * θ = Θ_{S,T}` in `R_hi`:
`π_j θ ≠ 0` and `Nat.card (R_{Φ_j} ⧸ (π_j θ)) = 2 ^ ((#S_{K_j} - 1) + v_2(#Cl_S^T(K_j)_-))`. -/
theorem natCard_quotient_span_comp_theta (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (θ : dyadicHiRing F H D.τ)
    (hθ : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * θ =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
        (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp))
    {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    D.dyadicHiRingToComp j hj θ ≠ 0 ∧
      Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj θ}) =
        2 ^ (Finset.card (ClassNumber.primesAboveFinset F (D.compField j) D.S) - 1 +
          padicValNat 2 (Nat.card (RayClassGroupS F (D.compField j) D.S D.T ⧸
            (MonoidHom.id (RayClassGroupS F (D.compField j) D.S D.T) *
              rayClassAutS F (D.compField j) D.S D.T
                (cmConjAut F (D.compField j))).range))) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  let K := D.compField j
  have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
  obtain ⟨q, hq2, hqC⟩ := exists_int_norm_dyadicCompRing_stickelberger D Θ_sharp hΘ hj
  have hval := padicValRat_two_prod_odd_smoothedLValueT_sub_finrank F K D.S D.T D.S_nonempty D.hST
    (D.isUnramifiedIn_compField_T j) (D.noRootsOfUnityCongOne_compField j) (D.cmConjAut_mem_inertia_compField hj)
    (q := (q : ℚ)) (by push_cast; exact hqC)
  let πθ := D.dyadicHiRingToComp j hj θ
  rw [← show (2 : dyadicCompRing j) ^ Module.finrank ℚ F * πθ = D.dyadicHiRingToComp j hj (algebraMap
      (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp))
    by simpa only [map_mul, map_pow, map_ofNat] using congrArg (D.dyadicHiRingToComp j hj) hθ] at hq2
  have : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj1
  have hmon := dyadicCyclotomicPoly_monic j
  have : Module.Free ℤ_[2] (dyadicCompRing j) := hmon.free_adjoinRoot
  have : Module.Finite ℤ_[2] (dyadicCompRing j) := hmon.finite_adjoinRoot
  have hπθ_ne : πθ ≠ 0 := fun h0 ↦ Int.cast_ne_zero.mpr (by exact_mod_cast hval.1) (by rw [hq2, h0, mul_zero, Algebra.norm_zero])
  obtain ⟨hnorm_ne, hcard⟩ := norm_ne_zero_and_natCard_quotient_span_dyadicCompRing hj1 hπθ_ne
  refine ⟨hπθ_ne, ?_⟩
  rw [map_mul, show Algebra.norm ℤ_[2] ((2 : dyadicCompRing j) ^ Module.finrank ℚ F) =
      (2 : ℤ_[2]) ^ Module.finrank ℚ (ClassNumber.cmMaximalReal F K) by
    rw [← map_ofNat (algebraMap ℤ_[2] (dyadicCompRing j)) 2, ← map_pow, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis' hmon).finrank, show (AdjoinRoot.powerBasis' hmon).dim = 2 ^ (j - 1) from
        dyadicCyclotomicPoly_natDegree j, ← pow_mul, D.finrank_cmMaximalReal_compField hj]] at hq2
  have hv_eq : PadicInt.valuation (q : ℤ_[2]) = Module.finrank ℚ (ClassNumber.cmMaximalReal F K) + PadicInt.valuation (Algebra.norm ℤ_[2] πθ) := by
    rw [hq2, PadicInt.valuation_mul (pow_ne_zero _ two_ne_zero) hnorm_ne, PadicInt.valuation_pow,
      show PadicInt.valuation (2 : ℤ_[2]) = 1 by simpa using PadicInt.valuation_p (p := 2), mul_one]
  have hv_rat : (PadicInt.valuation (q : ℤ_[2]) : ℤ) = padicValRat 2 (q : ℚ) := by
    rw [← PadicInt.valuation_coe, show ((q : ℤ_[2]) : ℚ_[2]) = ((q : ℚ) : ℚ_[2]) by simp, Padic.valuation_ratCast]
  rw [hcard]; refine congrArg (2 ^ ·) (Int.ofNat.inj ?_)
  rw [show Int.ofNat _ = ((PadicInt.valuation (Algebra.norm ℤ_[2] πθ) : ℕ) : ℤ) from rfl,
    show (PadicInt.valuation (Algebra.norm ℤ_[2] πθ) : ℤ) =
      padicValRat 2 (q : ℚ) - (Module.finrank ℚ (ClassNumber.cmMaximalReal F K) : ℤ) by omega, hval.2]; rfl

/-- **BS2 Proposition 4.1** (`L347–361`): on every high-level cyclotomic component `j ∈ D.hiRange`,
`R_{Φ_j} ⊗_{R_hi} (R_hi ⊗ ∇)` is finite, `π_j θ ≠ 0`, and
`Nat.card (R_{Φ_j} ⊗_{R_hi} (R_hi ⊗ ∇)) = Nat.card (R_{Φ_j} ⧸ (π_j θ))`. -/
theorem nablaOrder_comp (D : DyadicData F H)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    (RW : RitterWeissDatum₂ F H D.S D.T)
    (θ : dyadicHiRing F H D.τ)
    (hθ : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * θ =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
        (groupRingInvolution ℤ (H ≃ₐ[F] H) Θ_sharp))
    {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : Algebra (dyadicHiRing F H D.τ) (dyadicCompRing j) :=
      (D.dyadicHiRingToComp j hj).toRingHom.toAlgebra
    Finite (dyadicCompRing j ⊗[dyadicHiRing F H D.τ]
        (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla)) ∧
      D.dyadicHiRingToComp j hj θ ≠ 0 ∧
      Nat.card (dyadicCompRing j ⊗[dyadicHiRing F H D.τ]
          (dyadicHiRing F H D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla)) =
        Nat.card (dyadicCompRing j ⧸ Ideal.span {D.dyadicHiRingToComp j hj θ}) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  have h1 := finite_and_card_comp_tensor_nabla D RW hj; have h2 := natCard_quotient_span_comp_theta D Θ_sharp hΘ θ hθ hj
  exact ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩

end Prop41

end Lib.BrumerStark.DyadicEq
