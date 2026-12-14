module

public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
import Lib.Adelic.Adeles.StrongApproximation
import Lib.HilbertGalois.Glue.EvenDegreeLimit
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit

/-!
# Central character extension via weak approximation

Uses weak approximation `(New.𝔸f F)ˣ = Fˣ · U_𝔫 · K_Z` to extend the off-`𝔫` scalar action on
`f_D` (from `QuaternionJLProp.shimizu_bergman_jl_even`) to a continuous finite-idele central
character `ω : (New.𝔸f F)ˣ →* ℂˣ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois TauCeti.GlobalNumberFields
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section CentralCharWeakApprox

variable {F : Type} [Field F] [NumberField F]

private lemma algebraMap_loc_ne_zero {b₀ : 𝓞 F} (hb₀ : b₀ ≠ 0) (v : New.FinPlace F) :
    algebraMap (𝓞 F) (New.LocField v) b₀ ≠ 0 := by
  rw [IsScalarTower.algebraMap_eq (𝓞 F) F (New.LocField v)]
  exact (map_ne_zero_iff _ (algebraMap F (New.LocField v)).injective).mpr (Subtype.coe_injective.ne hb₀)

private lemma valued_lt_mem_nhds (v : New.FinPlace F) (c : New.LocField v) {d : New.LocField v} (hd : d ≠ 0) :
    {w : New.LocField v | Valued.v (w - c) < Valued.v d} ∈ nhds c := by
  have h1 : {y : New.LocField v | Valued.v (y - d⁻¹ * c) < 1} ∈ nhds (d⁻¹ * c) :=
    Valued.mem_nhds.mpr ⟨1, fun y hy ↦ by simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hy⟩
  refine Filter.mem_of_superset ((continuous_const_mul d⁻¹).continuousAt.preimage_mem_nhds h1) fun w hw ↦ ?_
  have hdv : Valued.v d ≠ 0 := (Valued.v).ne_zero_iff.mpr hd
  rw [Set.mem_preimage, Set.mem_ofPred_eq, show d⁻¹ * w - d⁻¹ * c = d⁻¹ * (w - c) by ring,
    Valuation.map_mul, map_inv₀] at hw
  calc Valued.v (w - c) = Valued.v d * ((Valued.v d)⁻¹ * Valued.v (w - c)) := by rw [← mul_assoc, mul_inv_cancel₀ hdv, one_mul]
    _ < Valued.v d * 1 := mul_lt_mul_of_pos_left hw (pos_iff_ne_zero.mpr hdv)
    _ = Valued.v d := mul_one _

private lemma symMatrix_scalar_eq {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    symMatrix n (algebraMap R (Matrix (Fin 2) (Fin 2) R) c) = c ^ n • 1 := by
  ext i j
  have hlin (k : Fin 2) : symLinHom (algebraMap R (Matrix (Fin 2) (Fin 2) R) c) (MvPolynomial.X k) =
      MvPolynomial.C c * MvPolynomial.X k := by fin_cases k <;> simp [symLinHom, Matrix.algebraMap_eq_diagonal]
  have hmon : MvPolynomial.monomial (symExp n j) (1 : R) = MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have heval : symLinHom (algebraMap R (Matrix (Fin 2) (Fin 2) R) c) (MvPolynomial.monomial (symExp n j) (1 : R)) =
      MvPolynomial.monomial (symExp n j) (c ^ n) := by
    rw [hmon, map_mul, map_pow, map_pow, hlin 0, hlin 1, mul_pow, mul_pow, mul_mul_mul_comm, ← MvPolynomial.C_pow,
      ← MvPolynomial.C_pow, ← MvPolynomial.C_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt),
      ← hmon, MvPolynomial.C_mul_monomial, mul_one]
  have hinj : Function.Injective (symExp n) := fun _ _ hab ↦
    Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hab)
  simp only [symMatrix, heval, MvPolynomial.coeff_monomial, hinj.eq_iff, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]

private lemma weightRep_parallel_central [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (k : ℕ) (z : Fˣ) (v : QuatWeightSpace F (QuatWeight.parallel k)) :
    D.weightRep (QuatWeight.parallel k) (Units.map (algebraMap F D.Carrier).toMonoidHom z) v =
      ((Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2)) • v := by
  classical
  let γ : D.Carrierˣ := Units.map (algebraMap F D.Carrier).toMonoidHom z
  have htoGL (τ : InfinitePlace F) : (D.toGL2Complex τ γ : Matrix (Fin 2) (Fin 2) ℂ) =
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (τ.embedding (z : F)) := by
    have hq : quatMap τ.embedding (γ : D.Carrier) = algebraMap ℂ (D.Over τ.embedding) (τ.embedding (z : F)) := by
      ext <;> simp [γ, quatMap, Algebra.algebraMap_eq_smul_one]
    change quatComplexSplit (τ.embedding D.a) (τ.embedding D.b) ((map_ne_zero_iff _ τ.embedding.injective).mpr D.ha)
      ((map_ne_zero_iff _ τ.embedding.injective).mpr D.hb) (quatMap τ.embedding (γ : D.Carrier)) = _
    rw [hq, AlgEquiv.commutes]
  have hnorm : ∏ τ : InfinitePlace F, τ.embedding (z : F) = (Algebra.norm ℚ (z : F) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ (z : F)), Algebra.norm_eq_prod_embeddings ℚ ℂ (z : F),
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ (z : F))
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ (z : F)) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _ fun _ ↦ rfl
  ext idx; dsimp only [QuatWeightSpace, QuatWeight.parallel] at idx
  change (∑ idx' : InfinitePlace F → Fin (k - 2 + 1), (∏ _ : InfinitePlace F, (1 : ℂ)) *
      (∏ τ : InfinitePlace F, symMatrix (k - 2) (D.toGL2Complex τ γ).val (idx τ) (idx' τ)) * v idx') = _
  have hprod (idx' : InfinitePlace F → Fin (k - 2 + 1)) :
      (∏ τ : InfinitePlace F, symMatrix (k - 2) (D.toGL2Complex τ γ).val (idx τ) (idx' τ)) =
      if idx' = idx then (Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2) else 0 := by
    simp_rw [show ∀ τ, symMatrix (k - 2) (D.toGL2Complex τ γ).val (idx τ) (idx' τ) =
        if idx' τ = idx τ then τ.embedding (z : F) ^ (k - 2) else 0 from fun τ ↦ by
      rw [htoGL, symMatrix_scalar_eq]; simp [Matrix.smul_apply, Matrix.one_apply, eq_comm]]
    by_cases h : idx' = idx
    · subst h; simp [Finset.prod_pow, hnorm]
    · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]; exact Finset.prod_eq_zero (Finset.mem_univ τ) (ite_eq_right hτ)
  simp [hprod, ite_mul, zero_mul]; rfl

private lemma quatRightTranslate_principal (D : QuatAlg F) {k : ℕ}
    {K : Subgroup D.QuatAdelic} {f_D : DefiniteQuatFn D (QuatWeight.parallel k)} [NumberField.IsTotallyReal F]
    (hf_mem : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (z : Fˣ) :
    quatRightTranslate (D.scalarAdelic (New.principalIdele z)) f_D = ((Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2)) • f_D := by
  have hsc : D.scalarAdelic (New.principalIdele z) = D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom z) :=
    Units.ext (QuaternionAlgebra.ext rfl (by simp [QuatAlg.scalarAdelic, QuatAlg.diagEmb, quatMap])
      (by simp [QuatAlg.scalarAdelic, QuatAlg.diagEmb, quatMap]) (by simp [QuatAlg.scalarAdelic, QuatAlg.diagEmb, quatMap]))
  ext g idx; change f_D (g * D.scalarAdelic (New.principalIdele z)) idx = _
  have hcomm : g * D.scalarAdelic (New.principalIdele z) = D.scalarAdelic (New.principalIdele z) * g :=
    Units.ext (Algebra.commutes _ _).symm
  rw [hcomm, hsc, hf_mem.2.1 _ g, weightRep_parallel_central D k z (f_D g)]; rfl

private lemma scalarAdelic_mem_K_of_near {𝔫 : (Ideal (𝓞 F))⁰} {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {K : Subgroup D.QuatAdelic} (hK : IsExactQuatLevelK1 D 𝒪 𝔫 φ K)
    {b₀ : 𝓞 F} (hb₀_mem : b₀ ∈ 𝔫.1) (hb₀_ne : b₀ ≠ 0) {x : (New.𝔸f F)ˣ} (hx_unit : x ∈ New.idelesUnitOff ∅)
    (hx_cong : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      Valued.v ((x : New.𝔸f F) v - 1) ≤ Valued.v (algebraMap (𝓞 F) (New.LocField v) b₀)) : D.scalarAdelic x ∈ K := by
  have hval_one (y : (New.𝔸f F)ˣ) (hy : y ∈ New.idelesUnitOff ∅) (v : New.FinPlace F) : (y : New.𝔸f F) v ∈ New.LocInt v :=
    New.mem_LocInt.mpr (New.mem_idelesUnitOff.mp hy v (Set.notMem_empty v)).le
  have hx_int := hval_one x hx_unit; have hx_inv_int := hval_one x⁻¹ (inv_mem hx_unit)
  have hev_scal (y : (New.𝔸f F)ˣ) (v : New.FinPlace F) :
      ((D.evalAt v (D.scalarAdelic y) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        algebraMap (New.LocField v) (D.atFinPlace v) ((y : New.𝔸f F) v) :=
    QuaternionAlgebra.ext rfl (by change New.evalAt v (0 : New.𝔸f F) = 0; simp)
      (by change New.evalAt v (0 : New.𝔸f F) = 0; simp) (by change New.evalAt v (0 : New.𝔸f F) = 0; simp)
  refine (hK.2.2 _).mpr ⟨fun v ↦ ⟨by rw [hev_scal]; exact Subring.subset_closure (Or.inl ⟨⟨_, hx_int v⟩, rfl⟩),
    by rw [← map_inv D.scalarAdelic, hev_scal]; exact Subring.subset_closure (Or.inl ⟨⟨_, hx_inv_int v⟩, rfl⟩)⟩, fun v ↦ ?_⟩
  let u_v : (New.LocInt v)ˣ := ⟨⟨_, hx_int v⟩, ⟨_, hx_inv_int v⟩,
    Subtype.ext (by change New.evalAt v (x * x⁻¹ : New.𝔸f F) = 1; simp),
    Subtype.ext (by change New.evalAt v (x⁻¹ * x : New.𝔸f F) = 1; simp)⟩
  let M : GL (Fin 2) (New.LocInt v) := Matrix.GeneralLinearGroup.scalar (Fin 2) u_v
  refine ⟨M, ?_, by simp [M], ?_⟩
  · ext i j
    have hev : (Units.map (φ v).toMonoidHom (D.evalAt v (D.scalarAdelic x))).val =
        algebraMap (New.LocField v) (Matrix (Fin 2) (Fin 2) (New.LocField v)) ((x : New.𝔸f F) v) := by
      change (φ v) ((D.evalAt v (D.scalarAdelic x) : (D.atFinPlace v)ˣ) : D.atFinPlace v) = _; rw [hev_scal x v, (φ v).commutes]
    rw [hev]; fin_cases i <;> fin_cases j <;> simp [M, u_v, Matrix.algebraMap_eq_diagonal]
  · by_cases hv : v.asIdeal ∣ 𝔫.1
    · have hq_int : ((x : New.𝔸f F) v - 1) / algebraMap (𝓞 F) (New.LocField v) b₀ ∈ New.LocInt v := by
        rw [New.mem_LocInt, map_div₀]; exact div_le_one_of_le₀ (hx_cong v hv) (by simp)
      rw [show (M.val 1 1 - 1 : New.LocInt v) = ⟨_, hq_int⟩ * algebraMap (𝓞 F) (New.LocInt v) b₀ from
        Subtype.ext (div_mul_cancel₀ _ (algebraMap_loc_ne_zero hb₀_ne v)).symm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hb₀_mem)
    · obtain ⟨a, ha𝔫, hav⟩ := IsConcreteLE.not_le_iff_exists.mp fun hle ↦ hv (Ideal.dvd_iff_le.mpr hle)
      have hval : Valued.v (algebraMap F (New.LocField v) (a : F)) = 1 := New.v_algebraMap_eq_one hav
      have ha_ne : algebraMap F (New.LocField v) (a : F) ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hval; exact zero_ne_one hval
      rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha𝔫) ⟨⟨algebraMap (𝓞 F) (New.LocInt v) a,
        ⟨_, by change Valued.v (algebraMap F (New.LocField v) (a : F))⁻¹ ≤ 1; rw [map_inv₀, hval, inv_one]⟩,
        Subtype.ext (mul_inv_cancel₀ ha_ne),
        Subtype.ext (inv_mul_cancel₀ ha_ne)⟩, rfl⟩]; trivial

private lemma weakApprox_decomp {𝔫 : (Ideal (𝓞 F))⁰} {b₀ : 𝓞 F} (hb₀_ne : b₀ ≠ 0) (x : (New.𝔸f F)ˣ) :
    ∃ (z : Fˣ) (y k_Z : (New.𝔸f F)ˣ) (𝔞 : (Ideal (𝓞 F))⁰),
      x = New.principalIdele z * y * k_Z ∧ k_Z ∈ New.idelesUnitOff ∅ ∧
      (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
        Valued.v ((k_Z : New.𝔸f F) v - 1) ≤ Valued.v (algebraMap (𝓞 F) (New.LocField v) b₀)) ∧
      (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1) ∧
      IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y = FractionalIdeal.mk0 F 𝔞 ∧
      (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → (y : New.𝔸f F) v = 1) := by
  classical
  let S : Finset (New.FinPlace F) := (narrowRayModulus 𝔫).support ∪ (New.finite_setOf_valued_val_ne_one x⁻¹).toFinset
  have hxi_ne (v : New.FinPlace F) : (x⁻¹ : (New.𝔸f F)ˣ).val v ≠ 0 := (New.ideleAt v x⁻¹).ne_zero
  let d (v : New.FinPlace F) : New.LocField v := algebraMap (𝓞 F) (New.LocField v) b₀ * (x⁻¹ : (New.𝔸f F)ˣ).val v
  have hO : {a : New.𝔸f F | a - (x⁻¹ : (New.𝔸f F)ˣ).val ∈ New.Ô F} ∈ nhds (x⁻¹ : (New.𝔸f F)ˣ).val :=
    (New.isOpen_Ô.preimage (continuous_id.sub continuous_const)).mem_nhds (by simp [zero_mem])
  have hS : ∀ᶠ a in nhds (x⁻¹ : (New.𝔸f F)ˣ).val, ∀ v ∈ S, Valued.v (a v - (x⁻¹ : (New.𝔸f F)ˣ).val v) < Valued.v (d v) := by
    rw [Filter.eventually_all_finset]; exact fun v _ ↦ (New.continuous_evalAt v).tendsto _
      (valued_lt_mem_nhds v _ (mul_ne_zero (algebraMap_loc_ne_zero hb₀_ne v) (hxi_ne v)))
  obtain ⟨z, hz_ne, hz_int, hz_near⟩ := New.denseRange_algebraMap_finAdele.mem_nhds
    (Filter.Eventually.and (eventually_ne_nhds (x⁻¹).ne_zero) (Filter.Eventually.and hO hS))
  let z_u : Fˣ := Units.mk0 z fun h0 ↦ hz_ne (by simp [h0])
  let u : (New.𝔸f F)ˣ := New.principalIdele z_u * x
  let k_Z : (New.𝔸f F)ˣ := ∏ v ∈ S, New.locIdele v (New.ideleAt v u)
  let y : (New.𝔸f F)ˣ := u * k_Z⁻¹
  have hk_at (v : New.FinPlace F) : New.ideleAt v k_Z = if v ∈ S then New.ideleAt v u else 1 :=
    New.ideleAt_prod_locIdele S fun w ↦ New.ideleAt w u
  have hxx_inv (v : New.FinPlace F) : (x⁻¹ : (New.𝔸f F)ˣ).val v * (x : New.𝔸f F) v = 1 := by
    change New.evalAt v (x⁻¹ * x : New.𝔸f F) = 1; simp
  have hx_inv_v (v : New.FinPlace F) : Valued.v ((x : New.𝔸f F) v) = (Valued.v ((x⁻¹ : (New.𝔸f F)ˣ).val v))⁻¹ := by
    rw [← map_inv₀]; exact congrArg Valued.v (eq_inv_of_mul_eq_one_right (hxx_inv v))
  have hu_lt (v : New.FinPlace F) (hv : v ∈ S) :
      Valued.v ((u : New.𝔸f F) v - 1) < Valued.v (algebraMap (𝓞 F) (New.LocField v) b₀) := by
    have hmul : (u : New.𝔸f F) v - 1 = (algebraMap F (New.𝔸f F) z v - (x⁻¹ : (New.𝔸f F)ˣ).val v) * (x : New.𝔸f F) v := by
      change algebraMap F (New.LocField v) z * (x : New.𝔸f F) v - 1 = _; rw [sub_mul, hxx_inv v]; rfl
    have hne : Valued.v ((x⁻¹ : (New.𝔸f F)ˣ).val v) ≠ 0 := (Valued.v).ne_zero_iff.mpr (hxi_ne v)
    rw [hmul, Valuation.map_mul, hx_inv_v v]
    calc Valued.v (algebraMap F (New.𝔸f F) z v - (x⁻¹ : (New.𝔸f F)ˣ).val v) * (Valued.v ((x⁻¹ : (New.𝔸f F)ˣ).val v))⁻¹
        < Valued.v (d v) * (Valued.v ((x⁻¹ : (New.𝔸f F)ˣ).val v))⁻¹ :=
          mul_lt_mul_of_pos_right (hz_near v hv) (inv_pos.mpr (pos_iff_ne_zero.mpr hne))
      _ = Valued.v (algebraMap (𝓞 F) (New.LocField v) b₀) := by dsimp [d]; rw [Valuation.map_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hk_unit : k_Z ∈ New.idelesUnitOff ∅ := by
    rw [New.mem_idelesUnitOff]; intro v _; by_cases hv : v ∈ S
    · have hval : (k_Z : New.𝔸f F) v = (u : New.𝔸f F) v := by
        change (New.ideleAt v k_Z : New.LocField v) = _; rw [hk_at v, ite_eq_left hv]; rfl
      have hlt := (hu_lt v hv).trans_le (New.mem_LocInt.mp (algebraMap (𝓞 F) (New.LocInt v) b₀).2)
      rw [hval, show (u : New.𝔸f F) v = ((u : New.𝔸f F) v - 1) + 1 by ring,
        (Valued.v).map_add_of_distinct_val (by rw [map_one]; exact hlt.ne), map_one, max_eq_right hlt.le]
    · change Valued.v (New.ideleAt v k_Z : New.LocField v) = 1; rw [hk_at v, ite_eq_right hv]; simp
  have hy_one (v : New.FinPlace F) (hv : v ∈ S) : (y : New.𝔸f F) v = 1 := by
    change (New.ideleAt v (u * k_Z⁻¹) : New.LocField v) = 1
    rw [map_mul, map_inv, hk_at v, ite_eq_left hv, mul_inv_cancel, Units.val_one]
  have hy_int : (y : New.𝔸f F) ∈ New.Ô F := by
    rw [New.mem_Ô]; intro v; by_cases hv : v ∈ S
    · rw [hy_one v hv, map_one]
    · have hnot : Valued.v ((x⁻¹ : (New.𝔸f F)ˣ).val v) = 1 := by
        by_contra hne; exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hne))
      have hy_eq : (y : New.𝔸f F) v = algebraMap F (New.𝔸f F) z v * (x : New.𝔸f F) v := by
        change (New.ideleAt v (u * k_Z⁻¹) : New.LocField v) = _; rw [map_mul, map_inv, hk_at v, ite_eq_right hv, inv_one, mul_one]; rfl
      have hz_v : Valued.v (algebraMap F (New.𝔸f F) z v) ≤ 1 := by
        rw [show algebraMap F (New.𝔸f F) z v = (algebraMap F (New.𝔸f F) z v - (x⁻¹ : (New.𝔸f F)ˣ).val v) + (x⁻¹ : (New.𝔸f F)ˣ).val v by ring]
        exact (Valuation.map_add _ _ _).trans (max_le (New.mem_Ô.mp hz_int v) hnot.le)
      rw [hy_eq, Valuation.map_mul, hx_inv_v v, hnot, inv_one, mul_one]; exact hz_v
  obtain ⟨𝔞_id, h𝔞_id⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    ((IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal_le_one_iff y).mpr hy_int)
  have h𝔞_ne : 𝔞_id ≠ ⊥ := fun h0 ↦ Units.ne_zero (IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y)
    (by rw [← h𝔞_id, h0, FractionalIdeal.coeIdeal_bot])
  let 𝔞 : (Ideal (𝓞 F))⁰ := ⟨𝔞_id, mem_nonZeroDivisors_of_ne_zero h𝔞_ne⟩
  have h𝔞_eq : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y = FractionalIdeal.mk0 F 𝔞 := Units.ext (by rw [FractionalIdeal.coe_mk0, h𝔞_id])
  refine ⟨z_u⁻¹, y, k_Z, 𝔞, by simp only [y, u, map_inv, mul_assoc, inv_mul_cancel, mul_one]; group,
    hk_unit, fun v hv ↦ ?_, fun v hv hdvd ↦ ?_, h𝔞_eq, fun v hv ↦ ?_⟩
  · have hvS : v ∈ S := Finset.mem_union_left _ ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)
    have hk_eq : (k_Z : New.𝔸f F) v = (u : New.𝔸f F) v := by change (New.ideleAt v k_Z : New.LocField v) = _; rw [hk_at v, ite_eq_left hvS]; rfl
    rw [hk_eq]; exact (hu_lt v hvS).le
  · have hvS : v ∈ S := Finset.mem_union_left _ ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)
    have hcnt : FractionalIdeal.count F v (IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
      rw [IsDedekindDomain.FiniteAdeleRing.count_coe_toFractionalIdeal]; exact IsDedekindDomain.FiniteAdeleRing.adicOrd_eq_zero_iff.mpr (by rw [hy_one v hvS]; simp)
    rw [h𝔞_eq, FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔞_ne] at hcnt; exact hcnt hdvd
  · exact hy_one v (Finset.mem_union_left _ ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv))

private lemma charOnIdeal_isUnit_of_not_dvd {A : Type*} [CommRing A] {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) {𝔞 : (Ideal (𝓞 F))⁰} (h_cop : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1) :
    ∃ c : Aˣ, (c : A) = charOnIdeal ψ 𝔞.1 := by
  classical
  have hmem : 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    refine ⟨nonZeroDivisors.ne_zero 𝔞.2, by_contra fun hne ↦ ?_⟩
    obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hne
    have hM_ne : M ≠ ⊥ := fun h0 ↦ nonZeroDivisors.ne_zero 𝔞.2 (le_bot_iff.mp (h0 ▸ le_sup_left.trans hM_le))
    exact h_cop ⟨M, hM_max.isPrime, hM_ne⟩ (Ideal.dvd_iff_le.mpr (le_sup_right.trans hM_le)) (Ideal.dvd_iff_le.mpr (le_sup_left.trans hM_le))
  exact ⟨ψ (idealClass (narrowRayModulus 𝔫) ⟨𝔞.1, hmem⟩), by simp [charOnIdeal, hmem]⟩

/-- Extends the off-`𝔫` scalar action on `f_D` (from `shimizu_bergman_jl_even`) to a full
finite-idele central character `ω : (New.𝔸f F)ˣ →* ℂˣ` via weak approximation. -/
theorem centralChar_of_shimizu_bergman_jl_even [NumberField.IsTotallyReal F]
    {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {𝔫 : (Ideal (𝓞 F))⁰}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ}
    {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {K : Subgroup D.QuatAdelic} (hK : IsExactQuatLevelK1 D 𝒪 𝔫 φ K)
    {f_D : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf_mem : f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K) (hf_ne : f_D ≠ 0)
    (h_scal : ∀ (𝔞 : (Ideal (𝓞 F))⁰) (x : (New.𝔸f F)ˣ),
      (∀ u : New.FinPlace F, u.asIdeal ∣ 𝔫.1 → ¬ u.asIdeal ∣ 𝔞.1) →
      IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F 𝔞 →
      (∀ u : New.FinPlace F, u.asIdeal ∣ 𝔫.1 → (x : New.𝔸f F) u = 1) →
      quatRightTranslate (D.scalarAdelic x) f_D =
        (ι (charOnIdeal ψ 𝔞.1) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) • f_D) :
    ∃ ω : (New.𝔸f F)ˣ →* ℂˣ,
      IsOpen (ω.ker : Set (New.𝔸f F)ˣ) ∧
      f_D ∈ DefiniteQuatFormsChar D k K ω ∧
      (∀ z : Fˣ, (ω (New.principalIdele z) : ℂ) = (Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2)) ∧
      (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
        (∀ u : (New.LocInt v)ˣ, ∃ c : O'ˣ,
          ι (c : O') = ω (New.locIdele v (Units.map (New.LocInt v).subtype.toMonoidHom u))) ∧
        (∃ c : O'ˣ,
          (ω (New.locIdele v (New.uniformizer v)) : ℂ) = ι (c : O') * (v.q : ℂ) ^ (k - 2))) ∧
      (∀ u : New.FinPlace F, ¬ u.asIdeal ∣ 𝔫.1 →
        (ω (New.locIdele u (New.uniformizer u)) : ℂ) =
          ι (charOnIdeal ψ u.asIdeal) * (u.q : ℂ) ^ (k - 2)) := by
  have _ := And.intro hk_odd (And.intro hk3 hι)
  obtain ⟨b₀, hb₀_mem, hb₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have h_fix (x : (New.𝔸f F)ˣ) (hx : D.scalarAdelic x ∈ K) : quatRightTranslate (D.scalarAdelic x) f_D = f_D :=
    funext fun g ↦ hf_mem.2.2 _ hx g
  have h_eig (x : (New.𝔸f F)ˣ) : ∃ c : ℂˣ, quatRightTranslate (D.scalarAdelic x) f_D = (c : ℂ) • f_D := by
    obtain ⟨z, y, k_Z, 𝔞, hxyz, hk_unit, hk_cong, h𝔞_cop, hy_id, hy_one⟩ := weakApprox_decomp hb₀_ne x
    have hk_mem := scalarAdelic_mem_K_of_near hK hb₀_mem hb₀_ne hk_unit hk_cong
    obtain ⟨c_𝔞, hc_𝔞⟩ := charOnIdeal_isUnit_of_not_dvd ψ h𝔞_cop
    let c₀ : ℂ := (Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2) * (ι (c_𝔞 : O') * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2))
    have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr z.ne_zero))
      (mul_ne_zero (c_𝔞.isUnit.map ι).ne_zero
        (pow_ne_zero _ (by exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero 𝔞.2))))
    refine ⟨Units.mk0 c₀ hc₀_ne, ?_⟩; rw [hxyz, map_mul, map_mul]; ext g idx
    change f_D (g * (D.scalarAdelic (New.principalIdele z) * D.scalarAdelic y * D.scalarAdelic k_Z)) idx = _
    rw [← mul_assoc, hf_mem.2.2 _ hk_mem, ← mul_assoc]
    change quatRightTranslate (D.scalarAdelic y) f_D (g * D.scalarAdelic (New.principalIdele z)) idx = _
    rw [congrFun (h_scal 𝔞 y h𝔞_cop hy_id hy_one) (g * D.scalarAdelic (New.principalIdele z)), Pi.smul_apply]
    change (ι (charOnIdeal ψ 𝔞.1) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) *
      quatRightTranslate (D.scalarAdelic (New.principalIdele z)) f_D g idx = _
    rw [congrFun (quatRightTranslate_principal D hf_mem z) g]; simp only [c₀, Units.val_mk0, Pi.smul_apply, smul_eq_mul, hc_𝔞]; ring
  have h_uniq {c₁ c₂ : ℂ} (h : c₁ • f_D = c₂ • f_D) : c₁ = c₂ :=
    sub_eq_zero.mp ((smul_eq_zero.mp (show (c₁ - c₂) • f_D = 0 by rw [sub_smul, h, sub_self])).resolve_right hf_ne)
  let ω : (New.𝔸f F)ˣ →* ℂˣ :=
    { toFun := fun x ↦ (h_eig x).choose
      map_one' := Units.ext (h_uniq (by rw [← (h_eig 1).choose_spec, Units.val_one, one_smul, map_one]; ext; simp [quatRightTranslate]))
      map_mul' := fun x₁ x₂ ↦ Units.ext (h_uniq (by
        let c₁ := (h_eig x₁).choose; let c₂ := (h_eig x₂).choose
        have h1 : quatRightTranslate (D.scalarAdelic x₁) f_D = (c₁ : ℂ) • f_D := (h_eig x₁).choose_spec
        have h2 : quatRightTranslate (D.scalarAdelic x₂) f_D = (c₂ : ℂ) • f_D := (h_eig x₂).choose_spec
        calc ((h_eig (x₁ * x₂)).choose : ℂ) • f_D = quatRightTranslate (D.scalarAdelic (x₁ * x₂)) f_D := (h_eig _).choose_spec.symm
          _ = quatRightTranslate (D.scalarAdelic x₂) (quatRightTranslate (D.scalarAdelic x₁) f_D) := by
            ext g idx; change f_D (g * D.scalarAdelic (x₁ * x₂)) idx = f_D (g * D.scalarAdelic x₂ * D.scalarAdelic x₁) idx
            rw [mul_comm x₁ x₂, map_mul, mul_assoc]
          _ = ((c₁ * c₂ : ℂˣ) : ℂ) • f_D := by rw [h1, map_smul, h2, smul_smul, Units.val_mul])) }
  have hω_act (x : (New.𝔸f F)ˣ) := (h_eig x).choose_spec
  have hω_eq {x : (New.𝔸f F)ˣ} {c : ℂ} (h : quatRightTranslate (D.scalarAdelic x) f_D = c • f_D) : (ω x : ℂ) = c :=
    h_uniq ((hω_act x).symm.trans h)
  have htoFrac_one_of_unitOff {y : (New.𝔸f F)ˣ} (hy : y ∈ New.idelesUnitOff ∅) : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal y = 1 :=
    (IsDedekindDomain.FiniteAdeleRing.ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge
      (IsDedekindDomain.FiniteAdeleRing.mem_integralUnits_iff_val_mem_and_inv_mem.mpr
        ⟨IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ New.mem_LocInt.mpr (New.mem_idelesUnitOff.mp hy w (Set.notMem_empty w)).le,
         IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ New.mem_LocInt.mpr (New.mem_idelesUnitOff.mp (inv_mem hy) w (Set.notMem_empty w)).le⟩)
  refine ⟨ω, ?_, ⟨hf_mem, fun z g ↦ congrFun (hω_act z) g⟩, fun z ↦ hω_eq (quatRightTranslate_principal D hf_mem z), ?_, ?_⟩
  · have hS : ∀ᶠ x : (New.𝔸f F)ˣ in nhds 1, ∀ v ∈ (narrowRayModulus 𝔫).support,
        Valued.v ((x : New.𝔸f F) v - 1) < Valued.v (algebraMap (𝓞 F) (New.LocField v) b₀) := by
      rw [Filter.eventually_all_finset]; intro v _; exact (New.continuous_ideleAt v).tendsto 1 (by
        simpa using Units.continuous_val.tendsto 1 (valued_lt_mem_nhds v 1 (algebraMap_loc_ne_zero hb₀_ne v)))
    exact ω.ker.isOpen_of_mem_nhds (Filter.mem_of_superset (Filter.Eventually.and ((New.isOpen_idelesUnitOff ∅).mem_nhds (one_mem _)) hS)
      fun x hx ↦ Units.ext <| hω_eq <| by
        rw [Units.val_one, one_smul]; exact h_fix x (scalarAdelic_mem_K_of_near hK hb₀_mem hb₀_ne hx.1
          fun v hv ↦ (hx.2 v ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mpr hv)).le))
  · intro v _
    have h_abs (x : (New.𝔸f F)ˣ) (I : (Ideal (𝓞 F))⁰) (hxI : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F I) :
        ∃ c : O'ˣ, (ω x : ℂ) = ι (c : O') * (Ideal.absNorm I.1 : ℂ) ^ (k - 2) := by
      obtain ⟨z, y, k_Z, 𝔞, hxyz, hk_unit, hk_cong, h𝔞_cop, hy_id, hy_one⟩ := weakApprox_decomp hb₀_ne x
      have hk_mem := scalarAdelic_mem_K_of_near hK hb₀_mem hb₀_ne hk_unit hk_cong
      have hfrac : (I.1 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (z : F) * (𝔞.1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1 := congrArg (fun t ↦ (IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal t : FractionalIdeal (𝓞 F)⁰ F)) hxyz
        have hz_id : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal (New.principalIdele z) = _root_.toPrincipalIdeal (𝓞 F) F z :=
          IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal_unitEmbedding z
        rw [hxI, map_mul, map_mul, hz_id, hy_id, htoFrac_one_of_unitOff hk_unit, mul_one, Units.val_mul,
          _root_.coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0] at h1; exact h1
      have hnorm_rat : (Ideal.absNorm I.1 : ℚ) = |Algebra.norm ℚ (z : F)| * (Ideal.absNorm 𝔞.1 : ℚ) := by
        have hn := congrArg FractionalIdeal.absNorm hfrac
        rwa [map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm] at hn
      let ε : O'ˣ := if 0 ≤ Algebra.norm ℚ (z : F) then 1 else -1
      have hε_eq : (Algebra.norm ℚ (z : F) : ℂ) * (Ideal.absNorm 𝔞.1 : ℂ) = ι (ε : O') * (Ideal.absNorm I.1 : ℂ) := by
        have hnormC : (Ideal.absNorm I.1 : ℂ) = |(Algebra.norm ℚ (z : F) : ℝ)| * (Ideal.absNorm 𝔞.1 : ℂ) := by exact_mod_cast hnorm_rat
        by_cases hpos : 0 ≤ Algebra.norm ℚ (z : F)
        · simp only [ε, hpos, ↓reduceIte, Units.val_one, map_one, one_mul, hnormC,
            abs_of_nonneg (show (0 : ℝ) ≤ Algebra.norm ℚ (z : F) by exact_mod_cast hpos), Complex.ofReal_ratCast]
        · simp only [ε, hpos, ↓reduceIte, Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul, hnormC,
            abs_of_neg (show (Algebra.norm ℚ (z : F) : ℝ) < 0 by exact_mod_cast lt_of_not_ge hpos), Complex.ofReal_neg, Complex.ofReal_ratCast]; ring
      obtain ⟨c_𝔞, hc_𝔞⟩ := charOnIdeal_isUnit_of_not_dvd ψ h𝔞_cop
      refine ⟨ε ^ (k - 2) * c_𝔞, ?_⟩
      have hω_x : (ω x : ℂ) = (Algebra.norm ℚ (z : F) : ℂ) ^ (k - 2) * (ι (charOnIdeal ψ 𝔞.1) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) := by
        rw [hxyz, map_mul, map_mul, Units.val_mul, Units.val_mul, hω_eq (quatRightTranslate_principal D hf_mem z),
          hω_eq (h_scal 𝔞 y h𝔞_cop hy_id hy_one), hω_eq (by rw [one_smul]; exact h_fix k_Z hk_mem), mul_one]
      rw [hω_x, ← hc_𝔞, mul_left_comm, ← mul_pow, hε_eq, mul_pow, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]; ring
    refine ⟨fun u ↦ ?_, ?_⟩
    · let u_f := Units.map (New.LocInt v).subtype.toMonoidHom u
      have hv_unit : Valued.v (u_f : New.LocField v) = 1 := le_antisymm (New.mem_LocInt.mp u.1.2) (by
        by_contra hlt; push Not at hlt
        have hmul : (u_f : New.LocField v) * ((u⁻¹ : (New.LocInt v)ˣ).1 : New.LocField v) = 1 := by
          change ((u : New.LocInt v) : New.LocField v) * ((u⁻¹ : (New.LocInt v)ˣ) : New.LocField v) = 1
          exact_mod_cast congrArg Subtype.val (Units.mul_inv u)
        have : Valued.v (1 : New.LocField v) < 1 := by rw [← hmul, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt (New.mem_LocInt.mp (u⁻¹ : (New.LocInt v)ˣ).1.2)
        simp at this)
      have hx1 : IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal (New.locIdele v u_f) = FractionalIdeal.mk0 F 1 := by
        rw [show FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 from Units.ext (by simp)]
        exact htoFrac_one_of_unitOff (New.locIdele_mem_idelesUnitOff (x := u_f) hv_unit)
      obtain ⟨c, hc⟩ := h_abs (New.locIdele v u_f) 1 hx1; exact ⟨c, by rw [hc]; simp [Ideal.absNorm_top]⟩
    · exact h_abs (New.locIdele v (New.uniformizer v)) (primeIdeal0 v) (Glue.diagAtPlace_uniformizer_eq_scalarAdelic D v (φ v)).2
  · intro u hu
    have hcop : ∀ w : New.FinPlace F, w.asIdeal ∣ 𝔫.1 → ¬ w.asIdeal ∣ (primeIdeal0 u).1 :=
      fun w hw hdvd ↦ hu (HeightOneSpectrum.ext (u.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm ▸ hw)
    have hone : ∀ w : New.FinPlace F, w.asIdeal ∣ 𝔫.1 → (New.locIdele u (New.uniformizer u) : New.𝔸f F) w = 1 :=
      fun w hw ↦ New.locIdele_apply_of_ne (fun heq : w = u ↦ hu (heq ▸ hw)) _
    exact hω_eq (h_scal (primeIdeal0 u) (New.locIdele u (New.uniformizer u)) hcop (Glue.diagAtPlace_uniformizer_eq_scalarAdelic D u (φ u)).2 hone)

end CentralCharWeakApprox

end Lib.HilbertGalois.BaseChange
