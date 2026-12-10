module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
public import Lib.HilbertGalois.Quaternion.QuatPadicDefs
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC


variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section WeightMatrixHelpers

omit [IsTotallyReal F] in
lemma quatPadicWeightMatrix_one' (ℓ : ℕ) [New.ThePrime ℓ] (w : QuatWeight F) :
    quatPadicWeightMatrix ℓ w (fun _ ↦ 1) = 1 := by
  ext idx idx'
  simp only [quatPadicWeightMatrix, Units.val_one, map_one, _root_.one_zpow,
    Finset.prod_const_one, one_mul, symMatrix_one, Matrix.one_apply]
  by_cases h : idx = idx'
  · subst h; simp
  · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ])

omit [IsTotallyReal F] in
lemma quatPadicWeightMatrix_mul' (ℓ : ℕ) [New.ThePrime ℓ] (w : QuatWeight F)
    (A B : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ)) :
    quatPadicWeightMatrix ℓ w (fun τ ↦ A τ * B τ) =
      quatPadicWeightMatrix ℓ w A * quatPadicWeightMatrix ℓ w B := by
  ext idx idx'
  simp only [quatPadicWeightMatrix, Matrix.mul_apply, map_mul, Units.val_mul, mul_zpow,
    Finset.prod_mul_distrib, symMatrix_mul]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring

omit [IsTotallyReal F] in
lemma symMatrix_diagonal' {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    symMatrix n (Matrix.diagonal fun _ : Fin 2 ↦ c) =
      c ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  have hmon : MvPolynomial.monomial (symExp n j) (1 : R) =
      MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have heval : symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c)
      (MvPolynomial.monomial (symExp n j) (1 : R)) =
      MvPolynomial.monomial (symExp n j) (c ^ n) := by
    rw [hmon, map_mul, map_pow, map_pow,
      show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (0 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 0 by simp [symLinHom],
      show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 1 by simp [symLinHom],
      mul_pow, mul_pow,
      show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
          (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
        MvPolynomial.C (c ^ (n - j.1) * c ^ j.1) *
          (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by
        simp only [map_mul, map_pow]; ring,
      ← pow_add, show n - j.1 + j.1 = n by omega, ← hmon, MvPolynomial.C_mul_monomial, mul_one]
  simp only [symMatrix, heval, MvPolynomial.coeff_monomial, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : j = i
  · subst hij; simp
  · simp [show symExp n j ≠ symExp n i from fun h ↦
      hij (Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)), Ne.symm hij]

omit [IsTotallyReal F] in
lemma quatPadicWeightMatrix_scalar (ℓ : ℕ) [New.ThePrime ℓ] (w : QuatWeight F)
    {k : ℕ} (hk : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hconst : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (c : InfinitePlace F → (PadicAlgCl ℓ)ˣ) :
    quatPadicWeightMatrix ℓ w (fun τ ↦ Matrix.GeneralLinearGroup.scalar (Fin 2) (c τ)) =
      (∏ τ : InfinitePlace F, ((c τ : PadicAlgCl ℓ) ^ ((k : ℤ) - 2))) •
        (1 : Matrix (QuatWeightIdx F w) (QuatWeightIdx F w) (PadicAlgCl ℓ)) := by
  ext idx idx'
  have hdet (τ : InfinitePlace F) :
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) (c τ)).det : PadicAlgCl ℓ) = (c τ : PadicAlgCl ℓ) ^ 2 := by
    change Matrix.det (Matrix.scalar (Fin 2) (c τ : PadicAlgCl ℓ)) = _
    simp [sq]
  have hsym (τ : InfinitePlace F) :
      symMatrix (w.k τ - 2) (Matrix.GeneralLinearGroup.scalar (Fin 2) (c τ)).val =
        (c τ : PadicAlgCl ℓ) ^ (w.k τ - 2) • (1 : Matrix (Fin (w.k τ - 2 + 1)) (Fin (w.k τ - 2 + 1)) _) := by
    change symMatrix (w.k τ - 2) (Matrix.diagonal fun _ : Fin 2 ↦ (c τ : PadicAlgCl ℓ)) = _
    exact symMatrix_diagonal' (w.k τ - 2) (c τ : PadicAlgCl ℓ)
  simp only [quatPadicWeightMatrix, hdet, hsym, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have hprod_pow :
      (∏ τ : InfinitePlace F, ((c τ : PadicAlgCl ℓ) ^ 2) ^ w.detPow τ) *
        (∏ τ : InfinitePlace F, (c τ : PadicAlgCl ℓ) ^ (w.k τ - 2)) =
        ∏ τ : InfinitePlace F, (c τ : PadicAlgCl ℓ) ^ ((k : ℤ) - 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← _root_.zpow_natCast (c τ : PadicAlgCl ℓ) 2, ← _root_.zpow_mul,
      ← _root_.zpow_natCast (c τ : PadicAlgCl ℓ) (w.k τ - 2), ← zpow_add₀ (c τ).ne_zero]
    congr 1; have := hk τ; have := hconst τ; omega
  by_cases h : idx = idx'
  · subst h; simp [← hprod_pow]
  · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ]))

lemma weightRep_centerUnitsHom_eq (D : QuatAlg F) (w : QuatWeight F) {k : ℕ}
    (hk2 : 2 ≤ k) (hk : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hconst : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (a : Fˣ) :
    D.weightRep w (D.centerUnitsHom a) =
      ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) • (1 : Module.End ℂ (QuatWeightSpace F w)) := by
  have hgl (τ : InfinitePlace F) :
      (D.toGL2Complex τ (D.centerUnitsHom a)).val = Matrix.diagonal fun _ : Fin 2 ↦ τ.embedding (a : F) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [QuatAlg.toGL2Complex, QuatAlg.centerUnitsHom, quatMap, quatComplexSplit]
  have hdet (τ : InfinitePlace F) :
      ((D.toGL2Complex τ (D.centerUnitsHom a)).det : ℂ) = (τ.embedding (a : F)) ^ 2 := by
    change Matrix.det (D.toGL2Complex τ (D.centerUnitsHom a)).val = _
    rw [hgl τ, Matrix.det_diagonal]; simp [sq]
  have hprod : ∏ τ : InfinitePlace F, τ.embedding (a : F) = (Algebra.norm ℚ (a : F) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (a : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (a : F))
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ (a : F)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      (fun w ↦ w.embedding (a : F)) (fun φ ↦ φ (a : F)) fun _ ↦ rfl
  apply LinearMap.ext; intro v; ext idx
  dsimp [QuatAlg.weightRep, QuatAlg.weightRepOn]
  erw [Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct, hdet, hgl, symMatrix_diagonal', Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single idx (fun idx' _ hne ↦ by
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hne
    have h0 : (∏ τ : InfinitePlace F,
        if idx τ = idx' τ then τ.embedding (a : F) ^ (w.k τ - 2) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [Ne.symm hτ])
    rw [h0]; simp)
    (fun h ↦ absurd (Finset.mem_univ idx) h)]
  simp only [↓reduceIte]
  change _ = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2) * v idx
  congr 1
  rw [← hprod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hne : τ.embedding (a : F) ≠ 0 := (map_ne_zero_iff _ τ.embedding.injective).mpr a.ne_zero
  rw [← _root_.zpow_natCast (τ.embedding (a : F)) 2, ← _root_.zpow_mul,
    ← _root_.zpow_natCast (τ.embedding (a : F)) (w.k τ - 2),
    ← zpow_add₀ hne, ← _root_.zpow_natCast (τ.embedding (a : F)) (k - 2)]
  congr 1; have := hk τ; have := hconst τ; omega

lemma norm_sq_eq_one_of_centerUnitsIn (D : QuatAlg F)
    {K' : Subgroup D.QuatAdelic} (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    {a : Fˣ} (ha : D.centerUnitsHom a ∈ D.centerUnitsIn K') :
    (Algebra.norm ℚ (a : F) : ℂ) ^ 2 = 1 := by
  have hnrd1 : finIdeleNorm (D.adelicNrd (D.diagEmb (D.centerUnitsHom a))) = 1 :=
    finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K' hK'_cpt ha.2
  have hnrd_eq : D.adelicNrd (D.diagEmb (D.centerUnitsHom a)) = New.principalIdele (a ^ 2) :=
    Units.ext <| by
      change quatNrd (quatMap (algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.1)) =
        algebraMap F (New.𝔸f F) (a.1 ^ 2)
      simp [quatNrd, quatMap, sq]
  rw [hnrd_eq] at hnrd1
  have hpf := finIdeleNorm_principal_mul_norm (a ^ 2)
  rw [hnrd1, one_mul] at hpf
  have hnorm_sq : (Algebra.norm ℚ (a : F) : ℝ) ^ 2 = |(Algebra.norm ℚ ((a ^ 2 : Fˣ) : F) : ℝ)| := by
    rw [Units.val_pow_eq_pow_val, map_pow, Rat.cast_pow, abs_pow, sq_abs]
  have h1 : (Algebra.norm ℚ (a : F) : ℝ) ^ 2 = 1 := hnorm_sq.trans hpf
  exact_mod_cast h1

omit [IsTotallyReal F] in
lemma quatPadicSplitAdelic_evalAt (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (τ : InfinitePlace F) (g : D.QuatAdelic) :
    let v := New.placeOfEmb (quatPadicEmb ℓ τ)
    let e := New.placeOfEmbExtension (quatPadicEmb ℓ τ)
    let q : D.atFinPlace v := ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v)
    let s : PadicAlgCl ℓ := New.ιℓ ((IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose)
    let b : PadicAlgCl ℓ := quatPadicEmb ℓ τ D.b
    (quatPadicComponent D ℓ τ g).val =
      !![e q.re + s * e q.imI, b * (e q.imJ + s * e q.imK);
        e q.imJ - s * e q.imK, e q.re - s * e q.imI] := by
  rfl

omit [IsTotallyReal F] in
lemma evalAt_eq_one_of_quatPadicComponent_eq_one (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ]
    [New.PadicIso ℓ] (τ : InfinitePlace F) {v₀ : New.FinPlace F}
    (hv₀ : New.inducedPrime (p := ℓ) τ.embedding = v₀) {d : D.QuatAdelic}
    (hd : quatPadicComponent D ℓ τ d = 1) : D.evalAt v₀ d = 1 := by
  have hv_eq : New.placeOfEmb (quatPadicEmb ℓ τ) = v₀ := hv₀
  subst hv_eq
  set v := New.placeOfEmb (quatPadicEmb ℓ τ)
  set e := New.placeOfEmbExtension (quatPadicEmb ℓ τ)
  set q : D.atFinPlace v := ((D.evalAt v d : (D.atFinPlace v)ˣ) : D.atFinPlace v)
  set s : PadicAlgCl ℓ := New.ιℓ ((IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose)
  set b : PadicAlgCl ℓ := quatPadicEmb ℓ τ D.b
  have hs0 : s ≠ 0 := fun h ↦ by
    have h2 : s ^ 2 = New.ιℓ (τ.embedding D.a) := by
      rw [← map_pow, (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec]
    rw [h, zero_pow two_ne_zero] at h2
    exact (map_ne_zero _).mpr ((map_ne_zero _).mpr D.ha) h2.symm
  have hb0 : b ≠ 0 := (map_ne_zero (quatPadicEmb ℓ τ)).mpr D.hb
  have hmat := congrArg Units.val hd
  rw [quatPadicSplitAdelic_evalAt] at hmat
  have h00 : e q.re + s * e q.imI = 1 := congrFun (congrFun hmat 0) 0
  have h01 : b * (e q.imJ + s * e q.imK) = 0 := congrFun (congrFun hmat 0) 1
  have h10 : e q.imJ - s * e q.imK = 0 := congrFun (congrFun hmat 1) 0
  have h11 : e q.re - s * e q.imI = 1 := congrFun (congrFun hmat 1) 1
  have himI : q.imI = 0 := e.injective (by
    have h2s : (2 : PadicAlgCl ℓ) * s * e q.imI = 0 := by linear_combination h00 - h11
    simpa [hs0] using h2s)
  have hre : q.re = 1 := e.injective (by
    have h2 : (2 : PadicAlgCl ℓ) * e q.re = 2 := by linear_combination h00 + h11
    simpa using h2)
  have himJ : q.imJ = 0 := e.injective (by
    have h01' : e q.imJ + s * e q.imK = 0 := (mul_eq_zero.mp h01).resolve_left hb0
    have h2J : (2 : PadicAlgCl ℓ) * e q.imJ = 0 := by linear_combination h01' + h10
    simpa using h2J)
  have himK : q.imK = 0 := e.injective (by
    have h01' : e q.imJ + s * e q.imK = 0 := (mul_eq_zero.mp h01).resolve_left hb0
    have h2sK : (2 : PadicAlgCl ℓ) * s * e q.imK = 0 := by linear_combination h01' - h10
    simpa [hs0] using h2sK)
  exact Units.ext (QuaternionAlgebra.ext hre himI himJ himK)

omit [IsTotallyReal F] in
lemma evalAt_eq_scalar_of_quatPadicComponent_eq_scalar (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ]
    [New.PadicIso ℓ] (τ : InfinitePlace F) {v₀ : New.FinPlace F}
    (hv₀ : New.inducedPrime (p := ℓ) τ.embedding = v₀) {d : D.QuatAdelic}
    {μ : (PadicAlgCl ℓ)ˣ} (hd : quatPadicComponent D ℓ τ d = Matrix.GeneralLinearGroup.scalar (Fin 2) μ) :
    ∃ r : (New.LocField v₀)ˣ,
      (D.evalAt v₀ d : D.atFinPlace v₀) = algebraMap (New.LocField v₀) (D.atFinPlace v₀) r.1 := by
  have hv_eq : New.placeOfEmb (quatPadicEmb ℓ τ) = v₀ := hv₀
  subst hv_eq
  set v := New.placeOfEmb (quatPadicEmb ℓ τ)
  set e := New.placeOfEmbExtension (quatPadicEmb ℓ τ)
  set q : D.atFinPlace v := ((D.evalAt v d : (D.atFinPlace v)ˣ) : D.atFinPlace v)
  set s : PadicAlgCl ℓ := New.ιℓ ((IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose)
  set b : PadicAlgCl ℓ := quatPadicEmb ℓ τ D.b
  have hs0 : s ≠ 0 := fun h ↦ by
    have h2 : s ^ 2 = New.ιℓ (τ.embedding D.a) := by
      rw [← map_pow, (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec]
    rw [h, zero_pow two_ne_zero] at h2
    exact (map_ne_zero _).mpr ((map_ne_zero _).mpr D.ha) h2.symm
  have hb0 : b ≠ 0 := (map_ne_zero (quatPadicEmb ℓ τ)).mpr D.hb
  have hmat := congrArg Units.val hd
  rw [quatPadicSplitAdelic_evalAt] at hmat
  have h00 : e q.re + s * e q.imI = μ.1 := congrFun (congrFun hmat 0) 0
  have h01 : b * (e q.imJ + s * e q.imK) = 0 := congrFun (congrFun hmat 0) 1
  have h10 : e q.imJ - s * e q.imK = 0 := congrFun (congrFun hmat 1) 0
  have h11 : e q.re - s * e q.imI = μ.1 := congrFun (congrFun hmat 1) 1
  have himI : q.imI = 0 := e.injective (by
    have h2s : (2 : PadicAlgCl ℓ) * s * e q.imI = 0 := by linear_combination h00 - h11
    simpa [hs0] using h2s)
  have himJ : q.imJ = 0 := e.injective (by
    have h01' : e q.imJ + s * e q.imK = 0 := (mul_eq_zero.mp h01).resolve_left hb0
    have h2J : (2 : PadicAlgCl ℓ) * e q.imJ = 0 := by linear_combination h01' + h10
    simpa using h2J)
  have himK : q.imK = 0 := e.injective (by
    have h01' : e q.imJ + s * e q.imK = 0 := (mul_eq_zero.mp h01).resolve_left hb0
    have h2sK : (2 : PadicAlgCl ℓ) * s * e q.imK = 0 := by linear_combination h01' - h10
    simpa [hs0] using h2sK)
  have hre0 : q.re ≠ 0 := fun h ↦ by
    have hmu : (μ.1 : PadicAlgCl ℓ) = 0 := by
      have : e q.re = μ.1 := by simpa [himI] using h00
      simpa [h] using this.symm
    exact μ.ne_zero hmu
  refine ⟨Units.mk0 q.re hre0, QuaternionAlgebra.ext rfl himI himJ himK⟩

omit [IsTotallyReal F] in
lemma evalAt_singleQuatUnit_eq (D : QuatAlg F) (v : New.FinPlace F) (x : (D.atFinPlace v)ˣ) :
    D.evalAt v (D.singleQuatUnit v x) = x :=
  Units.ext (QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) v = x.val.re; simp)
    (by change (New.singleAdele v x.val.imI) v = x.val.imI; simp)
    (by change (New.singleAdele v x.val.imJ) v = x.val.imJ; simp)
    (by change (New.singleAdele v x.val.imK) v = x.val.imK; simp))

omit [IsTotallyReal F] in
lemma evalAt_singleQuatUnit_ne (D : QuatAlg F) {v w : New.FinPlace F} (h : w ≠ v)
    (x : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v x) = 1 :=
  Units.ext (QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) w = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v x.val.imI) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v x.val.imJ) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v x.val.imK) w = 0; simp [New.singleAdele_of_ne h]))

omit [IsTotallyReal F] in
lemma quatPadicComponent_singleQuatUnit_scalar (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ]
    [New.PadicIso ℓ] {v₀ : New.FinPlace F}
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (u : (New.LocInt v₀)ˣ) (τ : InfinitePlace F) :
    ∃ lam_τ : (PadicAlgCl ℓ)ˣ,
      quatPadicComponent D ℓ τ (D.singleQuatUnit v₀ (Units.map φ_v₀.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u)))) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) lam_τ ∧
      (New.inducedPrime (p := ℓ) τ.embedding = v₀ →
        ∀ h : New.placeOfEmb (quatPadicEmb ℓ τ) = v₀,
          (lam_τ : PadicAlgCl ℓ) =
            New.placeOfEmbExtension (quatPadicEmb ℓ τ) (h ▸ (u : New.LocField v₀))) ∧
      (New.inducedPrime (p := ℓ) τ.embedding ≠ v₀ → lam_τ = 1) := by
  let x_u : D.atFinPlace v₀ := algebraMap (New.LocField v₀) (D.atFinPlace v₀) (u : New.LocField v₀)
  let x_unit : (D.atFinPlace v₀)ˣ := Units.map φ_v₀.symm.toMonoidHom
    (Matrix.GeneralLinearGroup.scalar (Fin 2)
      (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u))
  have hx_eq : (x_unit : D.atFinPlace v₀) = x_u := by
    change φ_v₀.symm (algebraMap (New.LocField v₀) (Matrix (Fin 2) (Fin 2) (New.LocField v₀)) (u : New.LocField v₀)) = x_u
    exact AlgEquiv.commutes φ_v₀.symm (u : New.LocField v₀)
  let d := D.singleQuatUnit v₀ x_unit
  by_cases hτ : New.inducedPrime (p := ℓ) τ.embedding = v₀
  · have hv₀_eq : v₀ = New.placeOfEmb (quatPadicEmb ℓ τ) := hτ.symm
    subst hv₀_eq
    have h_ev : (D.evalAt (New.placeOfEmb (quatPadicEmb ℓ τ)) d : D.atFinPlace _) = x_u := by
      rw [evalAt_singleQuatUnit_eq, hx_eq]
    have hu0 : New.placeOfEmbExtension (quatPadicEmb ℓ τ) (u : New.LocField _) ≠ 0 :=
      (map_ne_zero _).mpr (by simp)
    refine ⟨Units.mk0 _ hu0, Units.ext ?_, fun _ h ↦ ?_, fun hne ↦ absurd rfl hne⟩
    · rw [quatPadicSplitAdelic_evalAt, h_ev]
      ext i j; fin_cases i <;> fin_cases j <;> simp [x_u, Matrix.scalar, Matrix.diagonal]
    · rfl
  · have hτ' : New.placeOfEmb (quatPadicEmb ℓ τ) ≠ v₀ := hτ
    have h_ev : D.evalAt (New.placeOfEmb (quatPadicEmb ℓ τ)) d = 1 :=
      evalAt_singleQuatUnit_ne D hτ' x_unit
    refine ⟨1, Units.ext ?_, fun h ↦ absurd h hτ, fun _ ↦ rfl⟩
    rw [quatPadicSplitAdelic_evalAt, h_ev]
    ext i j; fin_cases i <;> fin_cases j <;> simp

omit [IsTotallyReal F] in
lemma gl2_eq_scalar_mul_of_adj_eq {K : Type*} [Field K]
    {g₁ g₂ : GL (Fin 2) K}
    (h : ∀ a b a' b' : Fin 2,
      (g₁.det : K)⁻¹ * g₁.val a b * g₁.val a' b' = (g₂.det : K)⁻¹ * g₂.val a b * g₂.val a' b') :
    ∃ μ : Kˣ, g₁ = Matrix.GeneralLinearGroup.scalar (Fin 2) μ * g₂ := by
  have hne : ∃ a₀ b₀ : Fin 2, g₁.val a₀ b₀ ≠ 0 := by
    by_contra! h0
    have hdet : g₁.val.det = 0 := by simp [Matrix.det_fin_two, h0]
    exact g₁.det.ne_zero hdet
  obtain ⟨a₀, b₀, ha₀b₀⟩ := hne
  have hsq : (g₁.det : K)⁻¹ * g₁.val a₀ b₀ * g₁.val a₀ b₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero g₁.det.ne_zero) ha₀b₀) ha₀b₀
  have h2_ne : g₂.val a₀ b₀ ≠ 0 := fun h0 ↦ hsq (by simpa [h0] using h a₀ b₀ a₀ b₀)
  let μ_val : K := (g₁.det : K) / (g₂.det : K) * (g₂.val a₀ b₀ / g₁.val a₀ b₀)
  have hμ_ne : μ_val ≠ 0 :=
    mul_ne_zero (div_ne_zero g₁.det.ne_zero g₂.det.ne_zero) (div_ne_zero h2_ne ha₀b₀)
  refine ⟨Units.mk0 μ_val hμ_ne, Units.ext (Matrix.ext fun a' b' ↦ ?_)⟩
  have hmul : (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 μ_val hμ_ne) * g₂).val a' b' =
      μ_val * g₂.val a' b' := by
    simp only [Matrix.GeneralLinearGroup.scalar]
    fin_cases a' <;> simp
  rw [hmul]
  have heq := h a₀ b₀ a' b'
  have hd1 : (g₁.det : K) ≠ 0 := g₁.det.ne_zero
  have hd2 : (g₂.det : K) ≠ 0 := g₂.det.ne_zero
  dsimp [μ_val]
  field_simp [hd1, hd2, ha₀b₀, h2_ne] at heq ⊢
  linear_combination heq

section SymWronskian

variable {K : Type*} [Field K] [CharZero K]

def symWronskian (P Q : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
    MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q

end SymWronskian
end WeightMatrixHelpers

end Lib.HilbertGalois.QWC
