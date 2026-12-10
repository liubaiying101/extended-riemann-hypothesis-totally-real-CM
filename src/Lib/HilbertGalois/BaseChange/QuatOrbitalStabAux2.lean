module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Auxiliary weight-scalar and Galois intertwiner proofs for `QuatOrbitalStab`

Provides `stabAux_weightRep_central_scalar`, `stabAux_galoisWeightMap_comp_weightRep`,
`stabAux_galoisIntertwiner_mem_formsChar`, and `stabAux_trace_comp_galoisIntertwiner_comm`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section QuatOrbitalStabAux2

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- On a central scalar `a ∈ Fˣ`, parallel weight `k` acts by `(Algebra.norm ℚ (a : F))^(k - 2)`. -/
theorem stabAux_weightRep_central_scalar (D : QuatAlg F) (k : ℕ) (a : Fˣ) :
    D.weightRep (QuatWeight.parallel k) (Units.map (algebraMap F D.Carrier).toMonoidHom a) =
      ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) •
        (1 : Module.End ℂ (QuatWeightSpace F (QuatWeight.parallel k))) := by
  have hsym (n : ℕ) (c : ℂ) (i j : Fin (n + 1)) :
      symMatrix n (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j = if i = j then c ^ n else 0 := by
    have hmon : MvPolynomial.monomial (symExp n j) (1 : ℂ) =
        MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    have hx0 : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X 0) =
        MvPolynomial.C c * MvPolynomial.X 0 := by simp [symLinHom]
    have hx1 : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X 1) =
        MvPolynomial.C c * MvPolynomial.X 1 := by simp [symLinHom]
    have hhom : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.monomial (symExp n j) (1 : ℂ)) =
        MvPolynomial.monomial (symExp n j) (c ^ n) := by
      rw [hmon, map_mul, map_pow, map_pow, hx0, hx1, mul_pow, mul_pow, mul_mul_mul_comm,
        ← map_pow, ← map_pow, ← map_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt),
        ← hmon, MvPolynomial.C_mul_monomial, mul_one]
    have hinj : Function.Injective (symExp n) := fun _ _ h ↦
      Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
    rw [symMatrix, hhom, MvPolynomial.coeff_monomial]; simp only [hinj.eq_iff, eq_comm]
  have htoGL (τ : InfinitePlace F) :
      (D.toGL2Complex τ (Units.map (algebraMap F D.Carrier).toMonoidHom a)).val =
        τ.embedding (a : F) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change quatComplexSplit _ _ ((map_ne_zero_iff _ τ.embedding.injective).mpr D.ha)
      ((map_ne_zero_iff _ τ.embedding.injective).mpr D.hb)
      (quatMap τ.embedding (algebraMap F D.Carrier (a : F))) = _
    have hq : quatMap τ.embedding (algebraMap F D.Carrier (a : F)) =
        algebraMap ℂ (D.atComplex τ) (τ.embedding (a : F)) := by ext <;> simp [quatMap]
    rw [hq, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  let ePlace : InfinitePlace F ≃ (F →ₐ[ℚ] ℂ) :=
    { toFun := fun τ ↦ { toRingHom := τ.embedding, commutes' := fun q ↦ by simp }
      invFun := fun φ ↦ InfinitePlace.mk φ.toRingHom
      left_inv := InfinitePlace.mk_embedding
      right_inv := fun φ ↦ AlgHom.ext fun x ↦ by
        change (InfinitePlace.mk φ.toRingHom).embedding x = φ x
        rw [InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]; rfl }
  have hnorm : ∏ τ : InfinitePlace F, τ.embedding (a : F) = (Algebra.norm ℚ (a : F) : ℂ) := by
    rw [Fintype.prod_equiv ePlace (fun τ ↦ τ.embedding (a : F)) (fun φ : F →ₐ[ℚ] ℂ ↦ φ (a : F)) (fun _ ↦ rfl)]
    simpa using (Algebra.norm_eq_prod_embeddings ℚ ℂ (a : F)).symm
  have hsym' (τ : InfinitePlace F) (i j : Fin ((QuatWeight.parallel k).k τ - 2 + 1)) :
      symMatrix ((QuatWeight.parallel k).k τ - 2)
          (τ.embedding (a : F) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j =
        if i = j then (τ.embedding (a : F)) ^ (k - 2) else 0 :=
    hsym (k - 2) (τ.embedding (a : F)) i j
  have hdetPow (τ : InfinitePlace F) : (QuatWeight.parallel k).detPow τ = 0 := rfl
  refine LinearMap.ext fun v ↦ funext fun idx ↦ ?_
  have hrhs : (((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2) •
      (1 : Module.End ℂ (QuatWeightSpace F (QuatWeight.parallel k)))) v) idx =
      ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) * v idx := rfl
  rw [hrhs]
  dsimp only [QuatAlg.weightRep, QuatAlg.weightRepOn]
  erw [Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct, id_eq, hdetPow, zpow_zero, Finset.prod_const_one, one_mul,
    htoGL, hsym']
  rw [Finset.sum_eq_single idx]
  · simp only [↓reduceIte]; rw [Finset.prod_pow, hnorm]
  · intro idx' _ hne
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ τ) (by simp [hτ.symm]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx) h

variable [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]

/-- `galoisWeightMap σ k` intertwines `weightRep δ` with `weightRep (galoisCarrier D σ δ)`. -/
theorem stabAux_galoisWeightMap_comp_weightRep (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ)
    (δ : (baseChangeQuat D L).Carrierˣ) :
    (galoisWeightMap σ k).comp ((baseChangeQuat D L).weightRep (QuatWeight.parallel k) δ) =
      ((baseChangeQuat D L).weightRep (QuatWeight.parallel k) (galoisCarrier D σ δ)).comp
        (galoisWeightMap σ k) := by
  let _ := ‹NumberField F›
  let _ := ‹NumberField.IsTotallyReal F›
  have hemb (τ : InfinitePlace L) : (infPlaceComap σ τ).embedding = τ.embedding.comp σ.toRingHom :=
    InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)
  have hemb_symm (τ : InfinitePlace L) : (infPlaceComap σ.symm τ).embedding = τ.embedding.comp σ.symm.toRingHom :=
    InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)
  have hinf_symm (τ : InfinitePlace L) : infPlaceComap σ (infPlaceComap σ.symm τ) = τ :=
    InfinitePlace.embedding_injective L (by ext x; simp [hemb, hemb_symm])
  have hinf_mul (τ : InfinitePlace L) : infPlaceComap σ.symm (infPlaceComap σ τ) = τ :=
    InfinitePlace.embedding_injective L (by ext x; simp [hemb, hemb_symm])
  have htoGL (τ : InfinitePlace L) :
      (baseChangeQuat D L).toGL2Complex τ (galoisCarrier D σ δ) =
        (baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ) δ := by
    have hcongr {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        {ha₁ : a₁ ≠ 0} {hb₁ : b₁ ≠ 0} {ha₂ : a₂ ≠ 0} {hb₂ : b₂ ≠ 0}
        {x₁ : ℍ[ℂ, a₁, b₁]} {x₂ : ℍ[ℂ, a₂, b₂]}
        (hre : x₁.re = x₂.re) (hi : x₁.imI = x₂.imI) (hj : x₁.imJ = x₂.imJ) (hk : x₁.imK = x₂.imK) :
        (quatComplexSplit a₁ b₁ ha₁ hb₁).toMulEquiv x₁ =
          (quatComplexSplit a₂ b₂ ha₂ hb₂).toMulEquiv x₂ := by
      subst ha hb; congr 1; exact QuaternionAlgebra.ext hre hi hj hk
    apply Units.ext
    simp only [QuatAlg.toGL2Complex, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map,
      MulEquiv.coe_toMonoidHom]
    have hcomp (c : F) : τ.embedding (algebraMap F L c) = (infPlaceComap σ τ).embedding (algebraMap F L c) := by
      rw [hemb]; change τ.embedding (algebraMap F L c) = τ.embedding (σ (algebraMap F L c)); rw [σ.commutes]
    exact hcongr (hcomp D.a) (hcomp D.b)
      (by simp [hemb, quatMap, galoisCarrier]) (by simp [hemb, quatMap, galoisCarrier])
      (by simp [hemb, quatMap, galoisCarrier]) (by simp [hemb, quatMap, galoisCarrier])
  let eInf : InfinitePlace L ≃ InfinitePlace L :=
    { toFun := infPlaceComap σ, invFun := infPlaceComap σ.symm, left_inv := hinf_mul, right_inv := hinf_symm }
  let eIdx : (InfinitePlace L → Fin (k - 2 + 1)) ≃ (InfinitePlace L → Fin (k - 2 + 1)) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin (k - 2 + 1)) eInf
  refine LinearMap.ext fun v ↦ funext fun idx ↦ ?_
  dsimp only [LinearMap.comp_apply, galoisWeightMap, LinearMap.coe_mk, AddHom.coe_mk,
    QuatAlg.weightRep, QuatAlg.weightRepOn, QuatWeight.parallel]
  erw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct, zpow_zero, Finset.prod_const_one, one_mul, htoGL]
  rw [← eIdx.sum_comp]
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  have h2 : (∏ τ : InfinitePlace L, symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex τ δ).val
      (idx (infPlaceComap σ.symm τ)) (idx' (infPlaceComap σ.symm τ))) =
      ∏ τ : InfinitePlace L, symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ) δ).val
        (idx τ) (idx' τ) :=
    Fintype.prod_equiv eInf.symm
      (fun τ ↦ symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex τ δ).val (idx (infPlaceComap σ.symm τ)) (idx' (infPlaceComap σ.symm τ)))
      (fun τ ↦ symMatrix (k - 2) ((baseChangeQuat D L).toGL2Complex (infPlaceComap σ τ) δ).val (idx τ) (idx' τ))
      fun τ ↦ by simp [eInf, hinf_symm]
  exact congrArg (· * v (fun τ ↦ idx' (infPlaceComap σ.symm τ))) h2

/-- `galoisIntertwiner D σ k` preserves `DefiniteQuatFormsChar` for `σ`-stable open `K_L`. -/
theorem stabAux_galoisIntertwiner_mem_formsChar (D : QuatAlg F) [IsGalois F L] {p : ℕ} (hp : 0 < p)
    (σ : L ≃ₐ[F] L) (hσ_pow : σ ^ p = 1) (k : ℕ)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_open : IsOpen (K_L : Set (baseChangeQuat D L).QuatAdelic))
    (hK_gal : ∀ g ∈ K_L, galoisAdelic D σ g ∈ K_L) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    {f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L)))) :
    galoisIntertwiner D σ k f ∈ DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L))) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have _ := hK_open
  have hcont_gal (τ : L ≃ₐ[F] L) : Continuous (galoisAdelic D τ) := by
    let : ContinuousMul (baseChangeQuat D L).AdelicRing := continuousMul_quatAdelicRing (baseChangeQuat D L)
    have h0 : Continuous (QuaternionAlgebra.equivTuple
        (algebraMap L (New.𝔸f L) (baseChangeQuat D L).a) 0
        (algebraMap L (New.𝔸f L) (baseChangeQuat D L).b)) := continuous_induced_dom
    have hre : Continuous fun y : (baseChangeQuat D L).AdelicRing ↦ y.re := (continuous_apply 0).comp h0
    have himI : Continuous fun y : (baseChangeQuat D L).AdelicRing ↦ y.imI := (continuous_apply 1).comp h0
    have himJ : Continuous fun y : (baseChangeQuat D L).AdelicRing ↦ y.imJ := (continuous_apply 2).comp h0
    have himK : Continuous fun y : (baseChangeQuat D L).AdelicRing ↦ y.imK := (continuous_apply 3).comp h0
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
      fin_cases i <;> simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply] <;>
        exact (New.continuous_adeleMap (τ : L →+* L)).comp (by fun_prop)
    · refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
      fin_cases i <;> simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply]
      · exact (New.continuous_adeleMap (τ : L →+* L)).comp (hre.comp (Units.continuous_val.comp continuous_inv))
      · exact (New.continuous_adeleMap (τ : L →+* L)).comp (himI.comp (Units.continuous_val.comp continuous_inv))
      · exact (New.continuous_adeleMap (τ : L →+* L)).comp (himJ.comp (Units.continuous_val.comp continuous_inv))
      · exact (New.continuous_adeleMap (τ : L →+* L)).comp (himK.comp (Units.continuous_val.comp continuous_inv))
  have hsymm_eq : σ.symm = σ ^ (p - 1) := by
    apply mul_left_cancel (a := σ)
    rw [show σ * σ.symm = 1 from AlgEquiv.ext fun x ↦ σ.apply_symm_apply x,
      ← pow_succ', Nat.sub_add_cancel hp, hσ_pow]
  have hK_pow (n : ℕ) : ∀ g ∈ K_L, galoisAdelic D (σ ^ n) g ∈ K_L := by
    induction n with
    | zero =>
      intro g hg
      have h1 : galoisAdelic D (σ ^ 0) g = g := by
        apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          exact New.adeleMap_id _
      rwa [h1]
    | succ n ih =>
      intro g hg
      have hcomp : galoisAdelic D (σ ^ (n + 1)) g = galoisAdelic D σ (galoisAdelic D (σ ^ n) g) := by
        apply Units.ext; ext <;> simp [galoisAdelic, pow_succ', New.adeleMap_adeleMap] <;> rfl
      rw [hcomp]; exact hK_gal _ (ih g hg)
  have hK_symm (u : (baseChangeQuat D L).QuatAdelic) (hu : u ∈ K_L) :
      galoisAdelic D σ.symm u ∈ K_L := hsymm_eq ▸ hK_pow (p - 1) u hu
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hf.1.1.comp_continuous (hcont_gal σ.symm)).comp (galoisWeightMap σ k)
  · intro δ g
    have hdiag : galoisAdelic D σ.symm ((baseChangeQuat D L).diagEmb δ) =
        (baseChangeQuat D L).diagEmb (galoisCarrier D σ.symm δ) := by
      apply Units.ext; ext <;> simp [galoisAdelic, QuatAlg.diagEmb, quatMap, galoisCarrier]
    have hcar : galoisCarrier D σ (galoisCarrier D σ.symm δ) = δ := by
      apply Units.ext; ext <;> simp [galoisCarrier]
    change galoisWeightMap σ k (f (galoisAdelic D σ.symm ((baseChangeQuat D L).diagEmb δ * g))) = _
    rw [map_mul, hdiag, hf.1.2.1]
    have hcomp := congrFun (congrArg DFunLike.coe (stabAux_galoisWeightMap_comp_weightRep D σ k (galoisCarrier D σ.symm δ)))
      (f (galoisAdelic D σ.symm g))
    rw [hcar] at hcomp
    exact hcomp
  · intro u hu g
    change galoisWeightMap σ k (f (galoisAdelic D σ.symm (g * u))) = _
    rw [map_mul, hf.1.2.2 _ (hK_symm u hu)]; rfl
  · intro z g
    let z' : (New.𝔸f L)ˣ := Units.map (New.adeleMap (σ.symm : L →+* L)).toMonoidHom z
    have hsc : galoisAdelic D σ.symm ((baseChangeQuat D L).scalarAdelic z) =
        (baseChangeQuat D L).scalarAdelic z' := by
      apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [galoisAdelic, QuatAlg.scalarAdelic, z']
    have hnorm : Units.map (New.adeleNorm F L) z' = Units.map (New.adeleNorm F L) z := by
      apply Units.ext
      exact New.denseRange_algebraMap_finAdele.eq
        (f := fun x : New.𝔸f L ↦ New.adeleNorm F L (New.adeleMap (σ.symm : L →+* L) x))
        (g := New.adeleNorm F L)
        (fun a : L ↦ by simp [Algebra.norm_eq_of_algEquiv σ.symm])
        ((New.continuous_adeleNorm F L).comp (New.continuous_adeleMap _))
        (New.continuous_adeleNorm F L) z.val
    change galoisWeightMap σ k (f (galoisAdelic D σ.symm (g * (baseChangeQuat D L).scalarAdelic z))) = _
    rw [map_mul, hsc, hf.2 z' _, map_smul]
    simp only [MonoidHom.comp_apply, hnorm]; rfl

/-- Commuting `galoisIntertwiner` past `H` inside `LinearMap.trace` on `V_L(ω_L)`. -/
theorem stabAux_trace_comp_galoisIntertwiner_comm (D : QuatAlg F) [IsGalois F L] {p : ℕ} (hp : 0 < p)
    (σ : L ≃ₐ[F] L) (hσ_pow : σ ^ p = 1) (k : ℕ)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_open : IsOpen (K_L : Set (baseChangeQuat D L).QuatAdelic))
    (hK_gal : ∀ g ∈ K_L, galoisAdelic D σ g ∈ K_L) (ω : (New.𝔸f F)ˣ →* ℂˣ) :
    let V := DefiniteQuatFormsChar (baseChangeQuat D L) k K_L
      (ω.comp (Units.map (New.adeleNorm F L)))
    ∀ [Module.Finite ℂ V] (op_L : Module.End ℂ V)
      (H : Module.End ℂ (DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k))),
      (∀ f : V, (op_L f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)) =
        (galoisIntertwiner D σ k ∘ₗ H) f.1) →
      ∃ op_L' : Module.End ℂ V,
        (∀ f : V, (op_L' f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k)) =
          (H ∘ₗ galoisIntertwiner D σ k) f.1) ∧
        LinearMap.trace ℂ V op_L = LinearMap.trace ℂ V op_L' := by
  intro V _ op_L H hop
  have hsymm_eq : σ.symm = σ ^ (p - 1) := by
    apply mul_left_cancel (a := σ)
    rw [show σ * σ.symm = 1 from AlgEquiv.ext fun x ↦ σ.apply_symm_apply x,
      ← pow_succ', Nat.sub_add_cancel hp, hσ_pow]
  have hK_pow (n : ℕ) : ∀ g ∈ K_L, galoisAdelic D (σ ^ n) g ∈ K_L := by
    induction n with
    | zero =>
      intro g hg
      have h1 : galoisAdelic D (σ ^ 0) g = g := by
        apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          exact New.adeleMap_id _
      rwa [h1]
    | succ n ih =>
      intro g hg
      have hcomp : galoisAdelic D (σ ^ (n + 1)) g = galoisAdelic D σ (galoisAdelic D (σ ^ n) g) := by
        apply Units.ext; ext <;> simp [galoisAdelic, pow_succ', New.adeleMap_adeleMap] <;> rfl
      rw [hcomp]; exact hK_gal _ (ih g hg)
  have hK_symm : ∀ g ∈ K_L, galoisAdelic D σ.symm g ∈ K_L := fun g hg ↦ hsymm_eq ▸ hK_pow (p - 1) g hg
  have hσ_symm_pow : σ.symm ^ p = 1 := by rw [hsymm_eq, ← pow_mul, mul_comm, pow_mul, hσ_pow, one_pow]
  let I : Module.End ℂ V := (galoisIntertwiner D σ k).restrict fun f hf ↦
    stabAux_galoisIntertwiner_mem_formsChar D hp σ hσ_pow k K_L hK_open hK_gal ω hf
  let I_inv : Module.End ℂ V := (galoisIntertwiner D σ.symm k).restrict fun f hf ↦
    stabAux_galoisIntertwiner_mem_formsChar D hp σ.symm hσ_symm_pow k K_L hK_open hK_symm ω hf
  have hemb (τ₀ : L ≃ₐ[F] L) (τ : InfinitePlace L) :
      (infPlaceComap τ₀ τ).embedding = τ.embedding.comp τ₀.toRingHom :=
    InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)
  have hinf_lr (τ : InfinitePlace L) : infPlaceComap σ.symm (infPlaceComap σ τ) = τ :=
    InfinitePlace.embedding_injective L (by ext x; simp [hemb])
  have hinf_rl (τ : InfinitePlace L) : infPlaceComap σ (infPlaceComap σ.symm τ) = τ :=
    InfinitePlace.embedding_injective L (by ext x; simp [hemb])
  have hinv_comp : ∀ f : DefiniteQuatFn (baseChangeQuat D L) (QuatWeight.parallel k),
      galoisIntertwiner D σ.symm k (galoisIntertwiner D σ k f) = f := fun f ↦ by
    ext g idx
    let idx' : InfinitePlace L → Fin (k - 2 + 1) := idx
    simp only [galoisIntertwiner, galoisWeightMap, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.symm_symm]
    rw [show galoisAdelic D σ.symm (galoisAdelic D σ g) = g from (galoisAdelic D σ).left_inv g]
    have hτ : (fun τ ↦ idx' (infPlaceComap σ (infPlaceComap σ.symm τ))) = idx' :=
      funext fun τ ↦ congrArg idx' (hinf_rl τ)
    exact congrArg (f g) hτ
  have hI_inv : I ∘ₗ I_inv = 1 := by
    ext f g idx
    let idx' : InfinitePlace L → Fin (k - 2 + 1) := idx
    simp only [LinearMap.comp_apply, one_apply_eq_self]
    change galoisIntertwiner D σ k (galoisIntertwiner D σ.symm k f.1) g idx = f.1 g idx
    simp only [galoisIntertwiner, galoisWeightMap, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.symm_symm]
    rw [show galoisAdelic D σ (galoisAdelic D σ.symm g) = g from (galoisAdelic D σ).right_inv g]
    have hτ : (fun τ ↦ idx' (infPlaceComap σ.symm (infPlaceComap σ τ))) = idx' :=
      funext fun τ ↦ congrArg idx' (hinf_lr τ)
    exact congrArg (f.1 g) hτ
  refine ⟨I_inv ∘ₗ op_L ∘ₗ I, fun f ↦ ?_, ?_⟩
  · change galoisIntertwiner D σ.symm k (op_L (I f)).1 = H (galoisIntertwiner D σ k f.1)
    rw [hop (I f)]; exact hinv_comp (H (I f).1)
  · calc LinearMap.trace ℂ V op_L
        = LinearMap.trace ℂ V (op_L ∘ₗ (I ∘ₗ I_inv)) := by rw [hI_inv]; rfl
      _ = LinearMap.trace ℂ V ((op_L ∘ₗ I) ∘ₗ I_inv) := by rw [LinearMap.comp_assoc]
      _ = LinearMap.trace ℂ V (I_inv ∘ₗ (op_L ∘ₗ I)) := LinearMap.trace_mul_comm ℂ (op_L ∘ₗ I) I_inv
      _ = LinearMap.trace ℂ V (I_inv ∘ₗ op_L ∘ₗ I) := rfl

end QuatOrbitalStabAux2
end Lib.HilbertGalois.BaseChange
