module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolCentralUnits
public import Lib.HilbertGalois.Carayol.CarayolQuatActionProps
public import Lib.HilbertGalois.Carayol.CarayolSymCauchy
import Lib.HilbertGalois.Carayol.MatsushimaPoincare
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Central Character of `IndefQuatForms` & Elliptic Eigenvalue Scaling

1. `quatScalarAdelic`, `indefQuatForms_central_principal`, `algHeckeChar_of_indefQuatCentralChar`:
   a nonzero form `f_D ∈ IndefQuatForms D τ₀ hsplit w K` of constant weight
   `2 * detPow τ + k τ = k` has principal central action `∏ τ, (τ a)^{k - 2}`, so any central
   character `ω : (𝔸_F^f)ˣ →* ℂˣ` on `f_D` defines `New.AlgHeckeChar F` of parallel type `2 - k`.
2. `carayolRealEmb_cm_mul_quat`, `carayolRealEmb_quat_trace_det`,
   `carayolQuatActionHom_cm_mul_quat`: for `γ = e • ι(d₀) ∈ G'(ℚ)⁺`, `carayolRealEmb` scales
   `d₀` by `cmEmbAt F d τ e`, matches `trace`/`det` of `D.toGL2Complex τ d₀`, and scales
   `carayolQuatActionHom` diagonally by `carayolCMWeightNeg τ₀ d e τ j`.
3. `carayol_elliptic_morita_scale`: scaling eigenvalues `(μ₁ τ, μ₂ τ) ↦ (c τ * μ₁ τ, c τ * μ₂ τ)`
   pulls `∏ τ, (c τ)^{k - 2}` cleanly out of the separated Morita-`2` elliptic local term.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms UpperHalfPlane Matrix
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section CentralCharacter

variable {F : Type} [Field F] [NumberField F]

/-- Scalar inclusion `(𝔸_F^f)ˣ →* Dˣ(𝔸_F^f)` sending `c` to `⟨c, 0, 0, 0⟩`. -/
def quatScalarAdelic (D : QuatAlg F) : (New.𝔸f F)ˣ →* D.QuatAdelic :=
  Units.map
    ({ toFun := fun c ↦ ⟨c, 0, 0, 0⟩, map_one' := by ext <;> simp,
       map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := by ext <;> simp,
       map_add' := fun _ _ ↦ by ext <;> simp } : New.𝔸f F →+* D.AdelicRing).toMonoidHom

theorem continuous_quatScalarAdelic (D : QuatAlg F) : Continuous (quatScalarAdelic D) := by
  let φ_ring : New.𝔸f F →+* D.AdelicRing :=
    { toFun := fun c ↦ ⟨c, 0, 0, 0⟩, map_one' := by ext <;> simp,
      map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := by ext <;> simp,
      map_add' := fun _ _ ↦ by ext <;> simp }
  have hφ : Continuous φ_ring := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    fin_cases i <;> dsimp [Function.comp_def, φ_ring, QuaternionAlgebra.equivTuple] <;>
      [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const])
  exact Units.isInducing_embedProduct.continuous_iff.mpr <|
    ((hφ.comp (continuous_fst.comp Units.isInducing_embedProduct.continuous)).prodMk
      (MulOpposite.continuous_op.comp (hφ.comp (MulOpposite.continuous_unop.comp
        (continuous_snd.comp Units.isInducing_embedProduct.continuous)))))

theorem quatScalarAdelic_principalIdele (D : QuatAlg F) (a : Fˣ) :
    quatScalarAdelic D (New.principalIdele a) = D.diagEmb (centralUnit D a) := by
  apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [quatScalarAdelic, QuatAlg.diagEmb, centralUnit, quatMap]

theorem quatScalarAdelic_comm (D : QuatAlg F) (c : (New.𝔸f F)ˣ) (g : D.QuatAdelic) :
    g * quatScalarAdelic D c = quatScalarAdelic D c * g := by
  apply Units.ext
  change g.val * ⟨c.val, 0, 0, 0⟩ = ⟨c.val, 0, 0, 0⟩ * g.val
  rcases g.val with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [mul_comm]

omit [Field F] [NumberField F] in
private lemma symMatrix_scalar {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    symMatrix n (Matrix.scalar (Fin 2) c) = c ^ n • 1 := by
  have hlin (j : Fin 2) : symLinHom (Matrix.scalar (Fin 2) c) (MvPolynomial.X j) =
      MvPolynomial.C c * MvPolynomial.X j := by fin_cases j <;> simp [symLinHom, Matrix.scalar_apply]
  have hmon (j : Fin (n + 1)) : symLinHom (Matrix.scalar (Fin 2) c)
      (MvPolynomial.monomial (symExp n j) (1 : R)) =
      MvPolynomial.C (c ^ n) * MvPolynomial.monomial (symExp n j) (1 : R) := by
    have hm : MvPolynomial.monomial (symExp n j) (1 : R) =
        MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    rw [hm, map_mul, map_pow, map_pow, hlin 0, hlin 1, mul_pow, mul_pow,
      mul_mul_mul_comm, ← map_pow, ← map_pow, ← map_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]
  have hinj : Function.Injective (symExp n) := fun _ _ h ↦
    Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
  ext i j
  simp only [symMatrix, hmon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    hinj.eq_iff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]

omit [NumberField F] in
private lemma toGL2Complex_centralUnit [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (τ : InfinitePlace F) (a : Fˣ) :
    (D.toGL2Complex τ (centralUnit D a)).val = Matrix.scalar (Fin 2) (τ.embedding a.val) := by
  let φ := quatComplexSplit (τ.embedding D.a) (τ.embedding D.b)
    ((map_ne_zero_iff _ τ.embedding.injective).mpr D.ha)
    ((map_ne_zero_iff _ τ.embedding.injective).mpr D.hb)
  change φ (quatMap τ.embedding (algebraMap F D.Carrier a.val)) = _
  rw [show quatMap τ.embedding (algebraMap F D.Carrier a.val) =
      algebraMap ℂ _ (τ.embedding a.val) by ext <;> simp [quatMap], φ.commutes]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]

/-- Principal central action on `IndefQuatForms`: for constant weight `2 * detPow τ + k τ = k`,
left multiplication by `D.diagEmb (centralUnit D a)` scales `f_D` by `∏ τ, (τ a)^{k - 2}`. -/
theorem indefQuatForms_central_principal [NumberField.IsTotallyReal F] {D : QuatAlg F}
    {τ₀ : InfinitePlace F} {hsplit : D.IsSplitAtInfPlace τ₀} {k : ℕ} {w : QuatWeight F}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_wt : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {K : Subgroup D.QuatAdelic} {f_D : IndefQuatFn D τ₀ w}
    (hf_D : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (a : Fˣ) (z : UpperHalfPlane) (g : D.QuatAdelic) :
    f_D z (D.diagEmb (centralUnit D a) * g) =
      (∏ τ : InfinitePlace F, (τ.embedding a.val) ^ ((k : ℤ) - 2)) • f_D z g := by
  have heq := hf_D.1 (centralUnit D a) (centralUnit_mem_plusGroup D τ₀ a) g z
  let φ := Classical.choice hsplit
  have hmatR : (D.toGL2Real τ₀ hsplit (centralUnit D a) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.scalar (Fin 2) (realEmb τ₀ a.val) := by
    change φ (quatMap (realEmb τ₀) (algebraMap F D.Carrier a.val)) = _
    rw [show quatMap (realEmb τ₀) (algebraMap F D.Carrier a.val) =
        algebraMap ℝ (D.atInfPlace τ₀) (realEmb τ₀ a.val) by ext <;> simp [quatMap], φ.commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
  have hden : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit (centralUnit D a)) z = (realEmb τ₀ a.val : ℂ) := by
    simp [UpperHalfPlane.denom, hmatR, Matrix.scalar_apply]
  have hτ₀_emb (τ : InfinitePlace F) : (realEmb τ a.val : ℂ) = τ.embedding a.val := by
    rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
  have ha_ne (τ : InfinitePlace F) : τ.embedding a.val ≠ 0 :=
    (map_ne_zero_iff _ τ.embedding.injective).mpr a.ne_zero
  have hlhs : indefSlash D τ₀ hsplit w (centralUnit D a)
      (fun u ↦ f_D u (D.diagEmb (centralUnit D a) * g)) z =
      (τ₀.embedding a.val ^ (2 - (k : ℤ))) • f_D z (D.diagEmb (centralUnit D a) * g) := by
    unfold indefSlash; dsimp only
    rw [toGL2Real_centralUnit, nrd_centralUnit, map_pow, Complex.ofReal_pow, hden, hτ₀_emb τ₀,
      ← zpow_natCast (τ₀.embedding a.val) 2, ← _root_.zpow_mul, ← zpow_add₀ (ha_ne τ₀)]
    congr 2; have := hw_wt τ₀; omega
  have hrhs : D.indefWeightRep τ₀ w (centralUnit D a) (f_D z g) =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, τ.1.embedding a.val ^ ((k : ℤ) - 2)) • f_D z g := by
    ext idx
    change (∑ idx', ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        ((D.toGL2Complex τ.1 (centralUnit D a)).det.val) ^ w.detPow τ.1) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 (centralUnit D a)).val (idx τ) (idx' τ)) *
        f_D z g idx') = _
    have hterm (idx') : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 (centralUnit D a)).val (idx τ) (idx' τ)) =
        if idx = idx' then ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, τ.1.embedding a.val ^ (w.k τ.1 - 2) else 0 := by
      simp_rw [toGL2Complex_centralUnit, symMatrix_scalar, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : idx = idx'
      · subst h; simp
      · rw [ite_eq_right h]; obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ])
    simp only [hterm, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul]; congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    have hdet : (D.toGL2Complex τ.1 (centralUnit D a)).det.val = τ.1.embedding a.val ^ 2 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, toGL2Complex_centralUnit, Matrix.scalar_apply,
        Matrix.det_diagonal, Fin.prod_univ_two, sq]
    rw [hdet, ← zpow_natCast _ 2, ← _root_.zpow_mul, ← zpow_natCast _ (w.k τ.1 - 2), ← zpow_add₀ (ha_ne τ.1)]
    congr 1; have := hw_ge τ.1; have := hw_wt τ.1; omega
  rw [hlhs, hrhs] at heq
  have h1 := congrArg ((τ₀.embedding a.val ^ ((k : ℤ) - 2)) • ·) heq
  rw [smul_smul, smul_smul, ← zpow_add₀ (ha_ne τ₀),
    show ((k : ℤ) - 2) + (2 - (k : ℤ)) = 0 by ring, zpow_zero, one_smul] at h1
  rw [h1]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀),
    Finset.prod_subtype (Finset.univ.erase τ₀) (p := (· ≠ τ₀))
      (fun τ ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])]

/-- Any central character `ω : (𝔸_F^f)ˣ →* ℂˣ` on a nonzero `f_D ∈ IndefQuatForms D τ₀ hsplit w K`
of constant weight `k` defines an algebraic Hecke character `New.AlgHeckeChar F` of parallel
infinity type `2 - k`. -/
def algHeckeChar_of_indefQuatCentralChar [NumberField.IsTotallyReal F] {D : QuatAlg F}
    {τ₀ : InfinitePlace F} {hsplit : D.IsSplitAtInfPlace τ₀} {k : ℕ} {w : QuatWeight F}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_wt : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    {K : Subgroup D.QuatAdelic} (hK : IsOpen (K : Set D.QuatAdelic))
    {f_D : IndefQuatFn D τ₀ w} (hf_D : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0)
    (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * quatScalarAdelic D c) = (ω c : ℂ) • f_D z g) :
    New.AlgHeckeChar F :=
  have hne : ∃ z g, f_D z g ≠ 0 := by
    by_contra h; push Not at h; exact hf_ne (funext fun z ↦ funext fun g ↦ h z g)
  let z₀ := hne.choose; let g₀ := hne.choose_spec.choose
  have hfg₀ : f_D z₀ g₀ ≠ 0 := hne.choose_spec.choose_spec
  ⟨(ω, Multiplicative.ofAdd (fun _ : F →+* ℂ ↦ 2 - (k : ℤ))), by
    have hU : IsOpen ((K.comap (quatScalarAdelic D) : Subgroup (New.𝔸f F)ˣ) : Set (New.𝔸f F)ˣ) :=
      hK.preimage (continuous_quatScalarAdelic D)
    refine ⟨Subgroup.isOpen_mono (H₁ := K.comap (quatScalarAdelic D)) ?_ hU, fun a ↦ ?_⟩
    · intro c hc
      have h1 : (ω c : ℂ) • f_D z₀ g₀ = (1 : ℂ) • f_D z₀ g₀ := by
        rw [one_smul, ← hω c z₀ g₀, hf_D.2.1 _ hc]
      exact Units.ext (smul_left_injective ℂ hfg₀ h1)
    · have h1 : (ω (New.principalIdele a) : ℂ) • f_D z₀ g₀ =
          (∏ τ : InfinitePlace F, (τ.embedding a.val) ^ ((k : ℤ) - 2)) • f_D z₀ g₀ := by
        rw [← hω _ z₀ g₀, quatScalarAdelic_comm, quatScalarAdelic_principalIdele,
          indefQuatForms_central_principal hw_ge hw_wt hf_D]
      rw [smul_left_injective ℂ hfg₀ h1]
      let e : InfinitePlace F ≃ (F →+* ℂ) :=
        { toFun := InfinitePlace.embedding, invFun := InfinitePlace.mk
          left_inv := InfinitePlace.mk_embedding
          right_inv := fun σ ↦ by
            have hreal : InfinitePlace.IsReal (InfinitePlace.mk σ) := IsTotallyReal.isReal _
            rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ)) with h | h
            · exact h
            · have hself : ComplexEmbedding.conjugate (InfinitePlace.mk σ).embedding =
                  (InfinitePlace.mk σ).embedding := RingHom.ext fun x ↦ by
                change starRingEnd ℂ ((InfinitePlace.mk σ).embedding x) = _
                rw [← InfinitePlace.embedding_of_isReal_apply hreal x, Complex.conj_ofReal]
              exact hself.symm.trans h }
      change ∏ τ : InfinitePlace F, τ.embedding a.val ^ ((k : ℤ) - 2) =
        ∏ σ : F →+* ℂ, σ a.val ^ (-(2 - (k : ℤ)))
      rw [← Equiv.prod_comp e (fun σ : F →+* ℂ ↦ σ a.val ^ (-(2 - (k : ℤ))))]
      exact Finset.prod_congr rfl fun τ _ ↦ by congr 1; ring⟩

end CentralCharacter

section EllipticScaling

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- For `e ∈ E_d` and `d₀ ∈ D`, `carayolRealEmb` pulls `cmEmbAt F d τ e` out as a scalar. -/
theorem carayolRealEmb_cm_mul_quat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (e : cmCompositum F d) (d₀ : D.Carrier) (τ : InfinitePlace F) :
    carayolRealEmb F d e₀ (e • quatMap (algebraMap F (cmCompositum F d)) d₀) τ =
      cmEmbAt F d τ e • carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) d₀) τ := by
  open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ
    simp only [carayolRealEmb, ↓reduceIte, splitQuatToMat, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      smul_eq_mul, map_mul, smul_add, smul_smul]
  · simp only [carayolRealEmb, hτ, ↓reduceIte, ramQuatToMat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imK_smul, smul_eq_mul, map_mul] <;> ring

/-- For `d₀ ∈ Dˣ`, `carayolRealEmb F d e₀ (ι d₀) τ` has identical `trace` and `det` to
`D.toGL2Complex τ d₀` at every real place `τ` of `F`. -/
theorem carayolRealEmb_quat_trace_det {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (d₀ : D.Carrierˣ) (τ : InfinitePlace F) :
    (carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) d₀.val) τ).trace =
        (D.toGL2Complex τ d₀).val.trace ∧
      (carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) d₀.val) τ).det =
        (D.toGL2Complex τ d₀).val.det := by
  have htr_emb (q : D.Carrier) :
      (carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) q) τ).trace =
        τ.embedding (D.trd q) := by
    have hbase := (cmEmbAt_spec d τ).1 (D.trd q)
    have hreal : (realEmb τ (D.trd q) : ℂ) = τ.embedding (D.trd q) := by
      rw [realEmb, InfinitePlace.embedding_of_isReal_apply]
    have htrq : quatTrd (quatMap (algebraMap F (cmCompositum F d)) q) =
        algebraMap F (cmCompositum F d) (D.trd q) := by
      simp [quatTrd, quatMap, QuatAlg.trd, map_mul, map_ofNat]
    open scoped Classical in by_cases hτ : τ = τ₀
    · subst hτ; rw [carayolRealEmb, ite_eq_left rfl, (splitQuatToMat_hom_and_trace d e₀).2.2.2, htrq, hbase, hreal]
    · rw [carayolRealEmb, ite_eq_right hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.2, htrq, hbase, hreal]
  have htr_gl (q : D.Carrier) :
      ((quatComplexSplit (τ.embedding D.a) (τ.embedding D.b)
        ((map_ne_zero_iff _ τ.embedding.injective).mpr D.ha)
        ((map_ne_zero_iff _ τ.embedding.injective).mpr D.hb)) (quatMap τ.embedding q)).trace =
        τ.embedding (D.trd q) := by
    simp [quatComplexSplit, Matrix.trace, Fin.sum_univ_two, quatMap, QuatAlg.trd, quatTrd,
      map_mul, map_ofNat]; ring
  have hmul_emb (q : D.Carrier) :
      carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) (q * q)) τ =
        carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) q) τ ^ 2 := by
    rw [map_mul, sq]
    open scoped Classical in by_cases hτ : τ = τ₀
    · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.1 _ _
    · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1 _ _
  refine ⟨(htr_emb d₀.val).trans (htr_gl d₀.val).symm, ?_⟩
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul_det_eq_trace_sq_sub_trace_sq, two_mul_det_eq_trace_sq_sub_trace_sq,
    ← hmul_emb d₀.val, htr_emb d₀.val, htr_emb (d₀.val * d₀.val)]
  have hsq_gl : (D.toGL2Complex τ d₀).val ^ 2 = (quatComplexSplit (τ.embedding D.a) (τ.embedding D.b)
      ((map_ne_zero_iff _ τ.embedding.injective).mpr D.ha)
      ((map_ne_zero_iff _ τ.embedding.injective).mpr D.hb)) (quatMap τ.embedding (d₀.val * d₀.val)) := by
    rw [sq, map_mul, map_mul]; rfl
  rw [hsq_gl, htr_gl (d₀.val * d₀.val)]; exact congrArg (· ^ 2 - _) (htr_gl d₀.val).symm

/-- Diagonal CM weight factor for `e ∈ E_d` acting on `carayolTangentSpace F` with signature `-1`. -/
def carayolCMWeightNeg (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    (c : cmCompositum F d) (τ : InfinitePlace F) (j : Fin 2) : ℂ :=
  open scoped Classical in
  if τ = τ₀ then (if j = 0 then cmEmbAt F d τ₀ c else star (cmEmbAt F d τ₀ c))
  else star (cmEmbAt F d τ c)

/-- On `carayolTangentSpace F`, `carayolQuatActionHom` on `e • ι(d₀)` scales the action of `ι(d₀)`
diagonally by `carayolCMWeightNeg τ₀ d e τ j`. -/
theorem carayolQuatActionHom_cm_mul_quat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z : UpperHalfPlane)
    (e : cmCompositum F d) (d₀ : D.Carrier) (u : carayolTangentSpace F)
    (τ : InfinitePlace F) (i j : Fin 2) :
    carayolQuatActionHom hindef d e₀ z (e • quatMap (algebraMap F (cmCompositum F d)) d₀) u τ i j =
      carayolCMWeightNeg τ₀ d e τ j *
        carayolQuatActionHom hindef d e₀ z (quatMap (algebraMap F (cmCompositum F d)) d₀) u τ i j := by
  let X : carayolComplexMatrix F := fun τ' ↦
    carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) d₀) τ' *
      carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')) τ'
  have hsig := carayolTangentMap_cm_signature τ₀ (fun _ ↦ -1) d z e X
  have hneg : ¬((0 : ℝ) < -1) := by norm_num
  have hfun : (fun τ' ↦ carayolRealEmb F d e₀ (e • quatMap (algebraMap F (cmCompositum F d)) d₀) τ' *
      carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')) τ') =
      fun τ' ↦ cmEmbAt F d τ' e • X τ' := funext fun τ' ↦ by rw [carayolRealEmb_cm_mul_quat, smul_mul_assoc]
  have hact (q : carayolAlg D (cmCompositum F d)) :
      carayolQuatActionHom hindef d e₀ z q u = carayolQuatActionFun d e₀ z q u := rfl
  rw [hact, hact]; unfold carayolQuatActionFun; rw [hfun]
  open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ; fin_cases j
    · simpa [carayolCMWeightNeg, hneg, X] using hsig.1 i
    · simpa [carayolCMWeightNeg, hneg, X] using hsig.2.1 i
  · simpa [carayolCMWeightNeg, hτ, hneg, X] using hsig.2.2 τ hτ i j

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
theorem carayolCompleteHomog2_scale (c a b : ℂ) (n : ℕ) :
    carayolCompleteHomog2 (c * a) (c * b) n = c ^ n * carayolCompleteHomog2 a b n := by
  unfold carayolCompleteHomog2; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hi']

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- **Elliptic Morita-`2` scaling formula**: scaling `(μ₁ τ, μ₂ τ)` by `c τ` (`c τ ≠ 0`) multiplies
the separated Morita-`2` Cauchy summand (weighted by `det^{detPow}`) by `∏ τ, (c τ)^{k - 2}`,
independent of the Cauchy index `b`. -/
theorem carayol_elliptic_morita_scale {τ₀ : InfinitePlace F} {k : ℕ} {w : QuatWeight F}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_wt : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (c μ₁ μ₂ : InfinitePlace F → ℂ) (hc : ∀ τ, c τ ≠ 0)
    (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) (hb : ∀ τ, 2 * b τ ≤ w.k τ.1 - 2) :
    ((c τ₀ * μ₁ τ₀) * (c τ₀ * μ₂ τ₀)) ^ w.detPow τ₀ *
        ((c τ₀ * μ₁ τ₀) ^ (w.k τ₀ - 1) / (c τ₀ * μ₁ τ₀ - c τ₀ * μ₂ τ₀)) *
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          ((c τ.1 * μ₁ τ.1) * (c τ.1 * μ₂ τ.1)) ^ w.detPow τ.1 *
            ((c τ.1 * μ₁ τ.1) * (c τ.1 * μ₂ τ.1)) ^ b τ *
            carayolCompleteHomog2 (c τ.1 * μ₁ τ.1) (c τ.1 * μ₂ τ.1) (w.k τ.1 - 2 - 2 * b τ)) =
      (∏ τ : InfinitePlace F, c τ ^ ((k : ℤ) - 2)) *
        ((μ₁ τ₀ * μ₂ τ₀) ^ w.detPow τ₀ * (μ₁ τ₀ ^ (w.k τ₀ - 1) / (μ₁ τ₀ - μ₂ τ₀)) *
          ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
            (μ₁ τ.1 * μ₂ τ.1) ^ w.detPow τ.1 * (μ₁ τ.1 * μ₂ τ.1) ^ b τ *
              carayolCompleteHomog2 (μ₁ τ.1) (μ₂ τ.1) (w.k τ.1 - 2 - 2 * b τ)) := by
  have h0_frac : (c τ₀ * μ₁ τ₀) ^ (w.k τ₀ - 1) / (c τ₀ * μ₁ τ₀ - c τ₀ * μ₂ τ₀) =
      c τ₀ ^ (w.k τ₀ - 2) * (μ₁ τ₀ ^ (w.k τ₀ - 1) / (μ₁ τ₀ - μ₂ τ₀)) := by
    have hk0 := hw_ge τ₀
    rw [mul_pow, ← mul_sub, show w.k τ₀ - 1 = (w.k τ₀ - 2) + 1 by omega, pow_succ', mul_assoc,
      mul_div_mul_left _ _ (hc τ₀), mul_div_assoc]
  have h0_det : ((c τ₀ * μ₁ τ₀) * (c τ₀ * μ₂ τ₀)) ^ w.detPow τ₀ =
      c τ₀ ^ ((2 : ℤ) * w.detPow τ₀) * (μ₁ τ₀ * μ₂ τ₀) ^ w.detPow τ₀ := by
    rw [show (c τ₀ * μ₁ τ₀) * (c τ₀ * μ₂ τ₀) = c τ₀ ^ 2 * (μ₁ τ₀ * μ₂ τ₀) by ring,
      mul_zpow, ← zpow_natCast (c τ₀) 2, ← _root_.zpow_mul]; norm_cast
  have h0_pow : c τ₀ ^ ((2 : ℤ) * w.detPow τ₀) * c τ₀ ^ (w.k τ₀ - 2) = c τ₀ ^ ((k : ℤ) - 2) := by
    rw [← zpow_natCast (c τ₀) (w.k τ₀ - 2), ← zpow_add₀ (hc τ₀)]
    congr 1; have := hw_ge τ₀; have := hw_wt τ₀; omega
  have hτ_fac (τ : {τ : InfinitePlace F // τ ≠ τ₀}) :
      ((c τ.1 * μ₁ τ.1) * (c τ.1 * μ₂ τ.1)) ^ w.detPow τ.1 *
          ((c τ.1 * μ₁ τ.1) * (c τ.1 * μ₂ τ.1)) ^ b τ *
          carayolCompleteHomog2 (c τ.1 * μ₁ τ.1) (c τ.1 * μ₂ τ.1) (w.k τ.1 - 2 - 2 * b τ) =
        c τ.1 ^ ((k : ℤ) - 2) *
          ((μ₁ τ.1 * μ₂ τ.1) ^ w.detPow τ.1 * (μ₁ τ.1 * μ₂ τ.1) ^ b τ *
            carayolCompleteHomog2 (μ₁ τ.1) (μ₂ τ.1) (w.k τ.1 - 2 - 2 * b τ)) := by
    rw [carayolCompleteHomog2_scale,
      show (c τ.1 * μ₁ τ.1) * (c τ.1 * μ₂ τ.1) = c τ.1 ^ 2 * (μ₁ τ.1 * μ₂ τ.1) by ring,
      mul_zpow, mul_pow, ← pow_mul, ← zpow_natCast (c τ.1) 2, ← _root_.zpow_mul]
    have hexp : c τ.1 ^ (((2 : ℕ) : ℤ) * w.detPow τ.1) * c τ.1 ^ (2 * b τ) *
        c τ.1 ^ (w.k τ.1 - 2 - 2 * b τ) = c τ.1 ^ ((k : ℤ) - 2) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (hb τ), ← zpow_natCast (c τ.1) (w.k τ.1 - 2),
        ← zpow_add₀ (hc τ.1)]
      congr 1; have := hw_ge τ.1; have := hw_wt τ.1; omega
    rw [← hexp]; ring
  have hprod_split : (∏ τ : InfinitePlace F, c τ ^ ((k : ℤ) - 2)) =
      c τ₀ ^ ((k : ℤ) - 2) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, c τ.1 ^ ((k : ℤ) - 2) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀),
      Finset.prod_subtype (Finset.univ.erase τ₀) (p := (· ≠ τ₀))
        (fun τ ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])]
  simp_rw [hτ_fac, Finset.prod_mul_distrib]
  rw [h0_det, h0_frac, hprod_split, ← h0_pow]; ring

end EllipticScaling

end Lib.HilbertGalois.Carayol
