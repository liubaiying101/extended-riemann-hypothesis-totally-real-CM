module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Archimedean twisted weight trace & definite quaternionic finiteness

Core definite-side building blocks for `QuatTwistedTrace`:
1. `isDefiniteQuat_baseChange`: base change of a totally definite quaternion algebra to a totally
   real extension `L / F` remains totally definite.
2. `archimedean_twisted_weight_trace`: tensor-cycle trace identity
   `Tr(galoisWeightMap σ k ∘ weightRep δ) = Tr(weightRep γ)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section Helpers

open Lib.HilbertModularForms

private lemma quatComplexSplit_congr {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {ha₁ : a₁ ≠ 0} {hb₁ : b₁ ≠ 0} {ha₂ : a₂ ≠ 0} {hb₂ : b₂ ≠ 0}
    {x₁ : ℍ[ℂ, a₁, b₁]} {x₂ : ℍ[ℂ, a₂, b₂]}
    (hre : x₁.re = x₂.re) (hi : x₁.imI = x₂.imI) (hj : x₁.imJ = x₂.imJ) (hk : x₁.imK = x₂.imK) :
    (quatComplexSplit a₁ b₁ ha₁ hb₁).toMulEquiv x₁ =
      (quatComplexSplit a₂ b₂ ha₂ hb₂).toMulEquiv x₂ := by
  subst ha hb; congr 1; exact QuaternionAlgebra.ext hre hi hj hk

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

omit [NumberField F] [NumberField L] [NumberField.IsTotallyReal L] in
private lemma comap_embedding_eq (τ : InfinitePlace L) :
    (τ.comap (algebraMap F L)).embedding = τ.embedding.comp (algebraMap F L) := by
  have h : τ.comap (algebraMap F L) = InfinitePlace.mk (τ.embedding.comp (algebraMap F L)) := by
    apply InfinitePlace.ext; intro x; exact (InfinitePlace.norm_embedding_eq τ (algebraMap F L x)).symm
  rw [h]; exact InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)

omit [NumberField F] [NumberField L] in
private lemma realEmb_comap_eq (τ : InfinitePlace L) :
    realEmb (τ.comap (algebraMap F L)) = (realEmb τ).comp (algebraMap F L) := by
  refine RingHom.ext fun x ↦ Complex.ofReal_injective ?_
  have h1 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal (τ.comap (algebraMap F L))) x
  have h2 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) (algebraMap F L x)
  dsimp only [realEmb, RingHom.comp_apply]; rw [h1, h2, comap_embedding_eq]; rfl

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField L] in
private lemma infPlaceComap_embedding (σ : L ≃ₐ[F] L) (τ : InfinitePlace L) :
    (infPlaceComap σ τ).embedding = τ.embedding.comp σ.toRingHom :=
  InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField L] in
private lemma infPlaceComap_one (τ : InfinitePlace L) : infPlaceComap (1 : L ≃ₐ[F] L) τ = τ :=
  InfinitePlace.embedding_injective L (by rw [infPlaceComap_embedding]; ext x; rfl)

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField L] in
private lemma infPlaceComap_mul (α β : L ≃ₐ[F] L) (τ : InfinitePlace L) :
    infPlaceComap α (infPlaceComap β τ) = infPlaceComap (β * α) τ :=
  InfinitePlace.embedding_injective L (by simp only [infPlaceComap_embedding]; ext x; rfl)

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma toGL2Complex_galoisCarrier (D : QuatAlg F) (σ : L ≃ₐ[F] L) (τ : InfinitePlace L)
    (x : (baseChangeQuat D L).Carrierˣ) :
    (baseChangeQuat D L).toGL2Complex τ (galoisCarrier D σ x) =
      (baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ) x := by
  apply Units.ext
  simp only [QuatAlg.toGL2Complex, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map, MulEquiv.coe_toMonoidHom]
  have hcomp (c : F) : τ.embedding (algebraMap F L c) = (infPlaceComap σ τ).embedding (algebraMap F L c) := by
    rw [infPlaceComap_embedding]; change τ.embedding (algebraMap F L c) = τ.embedding (σ (algebraMap F L c)); rw [σ.commutes]
  refine quatComplexSplit_congr (hcomp D.a) (hcomp D.b) ?_ ?_ ?_ ?_ <;>
    simp [infPlaceComap_embedding, quatMap, galoisCarrier]

omit [NumberField F] [NumberField L] [NumberField.IsTotallyReal L] in
private lemma toGL2Complex_baseChange (D : QuatAlg F) (τ : InfinitePlace L) (γ : D.Carrierˣ) :
    (baseChangeQuat D L).toGL2Complex τ (Units.map (quatMap (algebraMap F L)).toMonoidHom γ) =
      D.toGL2Complex (τ.comap (algebraMap F L)) γ := by
  apply Units.ext
  simp only [QuatAlg.toGL2Complex, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map, MulEquiv.coe_toMonoidHom]
  have hmk := comap_embedding_eq (F := F) (L := L) τ
  refine quatComplexSplit_congr (by rw [hmk]; rfl) (by rw [hmk]; rfl) ?_ ?_ ?_ ?_ <;>
    · erw [Units.coe_map, Units.coe_map]; simp [quatMap, hmk]; rfl

private lemma exists_infPlace_equiv {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) :
    ∃ τ₀ : InfinitePlace F → InfinitePlace L, (∀ τF, (τ₀ τF).comap (algebraMap F L) = τF) ∧
      Function.Bijective (fun q : InfinitePlace F × Fin p ↦ infPlaceComap (σ ^ q.2.1) (τ₀ q.1)) := by
  classical
  let fib (τF : InfinitePlace F) := {τL : InfinitePlace L // τL.comap (algebraMap F L) = τF}
  have hcard_le (τF : InfinitePlace F) : Fintype.card (fib τF) ≤ p := by
    let _ : Algebra F ℂ := τF.embedding.toAlgebra
    let toAlg (τL : fib τF) : L →ₐ[F] ℂ :=
      { toRingHom := τL.1.embedding, commutes' := fun x ↦ by
          change τL.1.embedding (algebraMap F L x) = τF.embedding x
          rw [← RingHom.comp_apply, ← comap_embedding_eq, τL.2] }
    calc Fintype.card (fib τF) ≤ Fintype.card (L →ₐ[F] ℂ) := Fintype.card_le_of_injective toAlg
          fun _ _ h ↦ Subtype.ext <| InfinitePlace.embedding_injective L (RingHom.ext fun x ↦ congrArg (· x) h)
      _ = Module.finrank F L := AlgHom.card F L ℂ
      _ = p := hdeg
  have hcard (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
      Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := K))
  have hsum : ∑ τF : InfinitePlace F, Fintype.card (fib τF) = ∑ _τF : InfinitePlace F, p := by
    rw [← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun τL : InfinitePlace L ↦ τL.comap (algebraMap F L))),
      hcard L, ← Module.finrank_mul_finrank ℚ F L, hdeg, ← hcard F, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard_eq (τF : InfinitePlace F) : Fintype.card (fib τF) = p := by
    by_contra hne
    exact (Finset.sum_lt_sum (fun τ _ ↦ hcard_le τ) ⟨τF, Finset.mem_univ _, lt_of_le_of_ne (hcard_le τF) hne⟩).ne hsum
  let τ₀ (τF : InfinitePlace F) : InfinitePlace L :=
    (Classical.choice (Fintype.card_pos_iff.mp (by rw [hcard_eq τF]; exact hp.pos) : Nonempty (fib τF))).1
  have hτ₀ (τF : InfinitePlace F) : (τ₀ τF).comap (algebraMap F L) = τF :=
    (Classical.choice (Fintype.card_pos_iff.mp (by rw [hcard_eq τF]; exact hp.pos) : Nonempty (fib τF))).2
  have hfib_mem (τF : InfinitePlace F) (i : Fin p) : (infPlaceComap (σ ^ i.1) (τ₀ τF)).comap (algebraMap F L) = τF := by
    refine InfinitePlace.embedding_injective F ?_; rw [comap_embedding_eq, infPlaceComap_embedding]; ext x
    change (τ₀ τF).embedding ((σ ^ i.1) (algebraMap F L x)) = τF.embedding x
    rw [(σ ^ i.1).commutes x, ← RingHom.comp_apply, ← comap_embedding_eq, hτ₀ τF]
  have hfib_bij (τF : InfinitePlace F) : Function.Bijective
      (fun i : Fin p ↦ (⟨infPlaceComap (σ ^ i.1) (τ₀ τF), hfib_mem τF i⟩ : fib τF)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by rw [Fintype.card_fin, hcard_eq]⟩
    have h_emb := congrArg (fun z : fib τF ↦ z.1.embedding) hij; simp only [infPlaceComap_embedding] at h_emb
    exact Fin.ext (pow_injOn_Iio_orderOf (by simp [hσ_ord]) (by simp [hσ_ord])
      (AlgEquiv.ext fun x ↦ (τ₀ τF).embedding.injective (DFunLike.congr_fun h_emb x)))
  refine ⟨τ₀, hτ₀, fun ⟨τ₁, i₁⟩ ⟨τ₂, i₂⟩ heq ↦ ?_, fun τL ↦ ?_⟩
  · have hτ : τ₁ = τ₂ := (hfib_mem τ₁ i₁).symm.trans ((congrArg (fun τ ↦ τ.comap (algebraMap F L)) heq).trans (hfib_mem τ₂ i₂))
    subst hτ; exact Prod.ext rfl ((hfib_bij τ₁).1 (Subtype.ext heq))
  · obtain ⟨i, hi⟩ := (hfib_bij (τL.comap (algebraMap F L))).2 ⟨τL, rfl⟩
    exact ⟨(τL.comap (algebraMap F L), i), congrArg Subtype.val hi⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma trace_cycle_globalTwistedNorm (D : QuatAlg F) (σ : L ≃ₐ[F] L) (n : ℕ)
    (δ : (baseChangeQuat D L).Carrierˣ) :
    ∀ (m : ℕ) (τ₀ : InfinitePlace L) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      Matrix.trace (M * symMatrix n ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ₀) (globalTwistedNorm D σ m δ)).val) =
      ∑ x : Fin (m + 1) → Fin (n + 1), M (x (Fin.last m)) (x 0) * ∏ l : Fin m, symMatrix n
        ((baseChangeQuat D L).toGL2Complex (infPlaceComap (σ ^ (l.1 + 1)) τ₀) δ).val (x l.castSucc) (x l.succ) := by
  intro m; induction m with
  | zero =>
    intro τ₀ M
    simp only [globalTwistedNorm, map_one, Units.val_one, symMatrix_one, Matrix.trace, Matrix.diag_apply, Fin.isValue, Fin.prod_univ_zero, mul_one]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1))) _ _ fun _ ↦ rfl).symm
  | succ m ih =>
    intro τ₀ M
    have hsplit : symMatrix n ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ₀) (globalTwistedNorm D σ (m + 1) δ)).val =
        symMatrix n ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ₀) δ).val *
        symMatrix n ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ (infPlaceComap σ τ₀)) (globalTwistedNorm D σ m δ)).val := by
      change symMatrix n ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ₀) (δ * galoisCarrier D σ (globalTwistedNorm D σ m δ))).val = _
      rw [map_mul, Units.val_mul, symMatrix_mul, toGL2Complex_galoisCarrier]
    rw [hsplit, ← Matrix.mul_assoc, ih (infPlaceComap σ τ₀) (M * _),
      ← (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin (n + 1))).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hlast : Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin (n + 1)) (a, y) (Fin.last (m + 1)) = y (Fin.last m) := rfl
    have h0 : Fin.consEquiv (fun _ : Fin (m + 2) ↦ Fin (n + 1)) (a, y) 0 = a := rfl
    rw [hlast, h0, Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.castSucc_succ, Fin.val_zero, zero_add, pow_one, Fin.val_succ]
    simp_rw [show ∀ l : Fin m, infPlaceComap (σ ^ (l.1 + 1)) (infPlaceComap σ τ₀) =
      infPlaceComap (σ ^ (l.1 + 1 + 1)) τ₀ from fun l ↦ by rw [infPlaceComap_mul, ← pow_succ'], mul_assoc]

end Helpers

section TraceExpansion

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- Scalar extension of a totally definite quaternion algebra `D / F` to a totally real extension
`L / F` remains totally definite. -/
theorem isDefiniteQuat_baseChange (D : QuatAlg F) (hD : D.IsDefiniteQuat) :
    (baseChangeQuat D L).IsDefiniteQuat := by
  let _ := ‹NumberField F›; let _ := ‹NumberField L›
  intro τ ⟨e⟩
  let τF := τ.comap (algebraMap F L)
  have hcomp := realEmb_comap_eq (F := F) (L := L) τ
  have ha : Lib.HilbertModularForms.realEmb τ (baseChangeQuat D L).a =
      Lib.HilbertModularForms.realEmb τF D.a := by rw [hcomp]; rfl
  have hb : Lib.HilbertModularForms.realEmb τ (baseChangeQuat D L).b =
      Lib.HilbertModularForms.realEmb τF D.b := by rw [hcomp]; rfl
  exact hD τF ⟨AlgEquiv.trans
    { toFun := fun x ↦ ⟨x.re, x.imI, x.imJ, x.imK⟩, invFun := fun y ↦ ⟨y.re, y.imI, y.imJ, y.imK⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      map_mul' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ ↦ by ext <;> simp [ha, hb]
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl } e⟩

/-- **Archimedean tensor-cycle trace identity**: for a prime-degree totally real cyclic extension
`L / F` (`[L : F] = p`, `orderOf σ = p`) and `γ ∈ Dˣ`, `δ ∈ D_Lˣ` with `globalTwistedNorm D σ p δ`
conjugate to `γ` in `D_Lˣ`, `Tr(galoisWeightMap σ k ∘ weightRep δ) = Tr(weightRep γ)`. -/
theorem archimedean_twisted_weight_trace (D : QuatAlg F) {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (k : ℕ) (γ : D.Carrierˣ) (δ : (baseChangeQuat D L).Carrierˣ)
    (hconj : ∃ h : (baseChangeQuat D L).Carrierˣ,
      h⁻¹ * globalTwistedNorm D σ p δ * h = Units.map (quatMap (algebraMap F L)).toMonoidHom γ) :
    LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
      ((galoisWeightMap σ k).comp ((baseChangeQuat D L).weightRep (QuatWeight.parallel k) δ)) =
    LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
      (D.weightRep (QuatWeight.parallel k) γ) := by
  classical
  have h_tr_F : LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
      (D.weightRep (QuatWeight.parallel k) γ) = ∑ idx : InfinitePlace F → Fin (k - 2 + 1),
        ∏ τ : InfinitePlace F, symMatrix (k - 2) (D.toGL2Complex τ γ).val (idx τ) (idx τ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_; dsimp only [QuatAlg.weightRep, QuatAlg.weightRepOn]
    erw [Matrix.mulVecLin_apply, Matrix.mulVec_single]; rw [MulOpposite.op_one, one_smul]; simp [QuatWeight.parallel]; rfl
  have h_tr_L : LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
      ((galoisWeightMap σ k).comp ((baseChangeQuat D L).weightRep (QuatWeight.parallel k) δ)) =
      ∑ idx : InfinitePlace L → Fin (k - 2 + 1), ∏ τ : InfinitePlace L,
        symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex τ δ).val (idx (infPlaceComap σ.symm τ)) (idx τ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
      Pi.basisFun_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only [galoisWeightMap, LinearMap.coe_mk, AddHom.coe_mk, QuatAlg.weightRep, QuatAlg.weightRepOn]
    erw [Matrix.mulVecLin_apply, Matrix.mulVec_single]; rw [MulOpposite.op_one, one_smul]; simp [QuatWeight.parallel]; rfl
  rw [h_tr_L, h_tr_F]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨τ₀, hτ₀, he_bij⟩ := exists_infPlace_equiv hp hdeg σ hσ_ord
  let e : InfinitePlace F × Fin (m + 1) ≃ InfinitePlace L := Equiv.ofBijective _ he_bij
  let idxEquiv : (∀ _ : InfinitePlace L, Fin (k - 2 + 1)) ≃ (InfinitePlace F → Fin (m + 1) → Fin (k - 2 + 1)) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin (k - 2 + 1)) e).symm.trans (Equiv.curry _ _ _)
  have h_mul_symm : σ * σ.symm = 1 := AlgEquiv.ext fun x ↦ σ.apply_symm_apply x
  have h_symm_eq : σ.symm = σ ^ m := mul_left_cancel (a := σ) (by
    rw [h_mul_symm, ← pow_succ', ← Nat.succ_eq_add_one, ← hσ_ord, pow_orderOf_eq_one])
  have h_comap_0 (τF) : infPlaceComap σ.symm (e (τF, 0)) = e (τF, Fin.last m) := by
    change infPlaceComap σ.symm (infPlaceComap (σ ^ 0) (τ₀ τF)) = infPlaceComap (σ ^ m) (τ₀ τF)
    rw [pow_zero, infPlaceComap_mul, one_mul, h_symm_eq]
  have h_comap_succ (τF) (l : Fin m) : infPlaceComap σ.symm (e (τF, l.succ)) = e (τF, l.castSucc) := by
    change infPlaceComap σ.symm (infPlaceComap (σ ^ (l.1 + 1)) (τ₀ τF)) = infPlaceComap (σ ^ l.1) (τ₀ τF)
    rw [infPlaceComap_mul, pow_succ, mul_assoc, h_mul_symm, mul_one]
  have h_idx (idx : InfinitePlace F → Fin (m + 1) → Fin (k - 2 + 1)) (τF i) :
      idxEquiv.symm idx (e (τF, i)) = idx τF i := by dsimp only [idxEquiv]; simp
  have h_prod_L (idx : InfinitePlace F → Fin (m + 1) → Fin (k - 2 + 1)) :
      (∏ τL : InfinitePlace L, symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex τL δ).val
          (idxEquiv.symm idx (infPlaceComap σ.symm τL)) (idxEquiv.symm idx τL)) =
        ∏ τF : InfinitePlace F, symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) δ).val
            (idx τF (Fin.last m)) (idx τF 0) * ∏ l : Fin m, symMatrix (k - 2)
            ((baseChangeQuat D L).toGL2Complex (infPlaceComap (σ ^ (l.1 + 1)) (τ₀ τF)) δ).val
            (idx τF l.castSucc) (idx τF l.succ) := by
    rw [← e.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun τF _ ↦ ?_; rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun l _ ↦ by rw [h_comap_succ, h_idx, h_idx]; rfl)
    rw [h_comap_0, h_idx, h_idx]
    rw [show e (τF, 0) = τ₀ τF by change infPlaceComap (σ ^ 0) (τ₀ τF) = τ₀ τF; rw [pow_zero, infPlaceComap_one]]
  rw [← idxEquiv.symm.sum_comp]; simp_rw [h_prod_L]
  rw [← Fintype.prod_sum (fun τF (x : Fin (m + 1) → Fin (k - 2 + 1)) ↦
    symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) δ).val (x (Fin.last m)) (x 0) * ∏ l : Fin m,
      symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (infPlaceComap (σ ^ (l.1 + 1)) (τ₀ τF)) δ).val (x l.castSucc) (x l.succ)),
    ← Fintype.prod_sum (fun τF (x : Fin (k - 2 + 1)) ↦ symMatrix (k - 2) (D.toGL2Complex τF γ).val x x)]
  refine Finset.prod_congr rfl fun τF _ ↦ ?_
  rw [← trace_cycle_globalTwistedNorm D σ (k - 2) δ m (τ₀ τF)]
  rcases hconj with ⟨h, hh⟩
  change Matrix.trace _ = (symMatrix (k - 2) (D.toGL2Complex τF γ).val).trace
  rw [show symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) δ).val *
        symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ (τ₀ τF)) (globalTwistedNorm D σ m δ)).val =
        symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) (globalTwistedNorm D σ (m + 1) δ)).val from
      by rw [← toGL2Complex_galoisCarrier, ← symMatrix_mul, ← Units.val_mul, ← map_mul]; rfl,
    show symMatrix (k - 2) (D.toGL2Complex τF γ).val =
        symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) h⁻¹).val *
        symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) (globalTwistedNorm D σ (m + 1) δ)).val *
        symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) h).val from
      by rw [← symMatrix_mul, ← symMatrix_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, hh, toGL2Complex_baseChange, hτ₀ τF],
    Matrix.trace_mul_cycle,
    show symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) h).val *
        symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (τ₀ τF) h⁻¹).val = 1 from
      by rw [← symMatrix_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, symMatrix_one],
    Matrix.one_mul]


end TraceExpansion

end Lib.HilbertGalois.BaseChange
