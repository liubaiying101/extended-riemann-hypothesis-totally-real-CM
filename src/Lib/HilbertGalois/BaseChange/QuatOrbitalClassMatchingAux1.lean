module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormula
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit

/-!
# Basic adelic, local, and finsum helpers for `QuatOrbitalClassMatching`
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section ClassMatchingAux1

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

lemma classMatchingAux_isOpen_ker_mul_pow {F : Type} [Field F] [NumberField F]
    (χ₁ χ₂ : (New.𝔸f F)ˣ →* ℂˣ) (h₁ : IsOpen (χ₁.ker : Set (New.𝔸f F)ˣ))
    (h₂ : IsOpen (χ₂.ker : Set (New.𝔸f F)ˣ)) (n : ℕ) :
    IsOpen (((χ₁ * χ₂ ^ n).ker : Subgroup (New.𝔸f F)ˣ) : Set (New.𝔸f F)ˣ) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦
    Filter.mem_of_superset (((h₁.inter h₂).preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)) fun y hy ↦ ?_
  rw [← mul_inv_cancel_left x y]
  simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker] at hy
  exact (χ₁ * χ₂ ^ n).ker.mul_mem hx (by simp [MonoidHom.mem_ker, hy.1, hy.2])

lemma classMatchingAux_adeleNorm_adeleMap [IsGalois F L] (σ : L ≃ₐ[F] L) (x : (New.𝔸f L)ˣ) :
    Units.map (New.adeleNorm F L) (x.map (New.adeleMap σ.toRingHom).toMonoidHom) =
      Units.map (New.adeleNorm F L) x := by
  apply Units.ext; apply New.adeleMap_injective (algebraMap F L)
  change New.finAdeleIncl F L (New.adeleNorm F L (New.adeleMap σ.toRingHom x.val)) =
    New.finAdeleIncl F L (New.adeleNorm F L x.val)
  rw [New.finAdeleIncl_adeleNorm, New.finAdeleIncl_adeleNorm]
  refine Fintype.prod_equiv (Equiv.mulRight σ) _ _ fun τ ↦ ?_
  change New.adeleMap (τ : L →+* L) (New.adeleMap σ.toRingHom x.val) =
    New.adeleMap ((τ * σ : L ≃ₐ[F] L) : L →+* L) x.val
  rw [New.adeleMap_adeleMap]; rfl

lemma classMatchingAux_adeleNorm_principalIdele [IsGalois F L] (a : Lˣ) :
    Units.map (New.adeleNorm F L) (New.principalIdele a) =
      New.principalIdele (a.map (Algebra.norm F : L →* F)) := by
  apply Units.ext; apply New.adeleMap_injective (algebraMap F L)
  change New.finAdeleIncl F L (New.adeleNorm F L (algebraMap L (New.𝔸f L) a.val)) =
    New.finAdeleIncl F L (algebraMap F (New.𝔸f F) (Algebra.norm F a.val))
  rw [New.finAdeleIncl_adeleNorm]
  simp_rw [New.adeleMap_algebraMap]
  rw [← map_prod, show (∏ τ : L ≃ₐ[F] L, (τ : L →+* L) a.val) = ∏ τ : L ≃ₐ[F] L, τ a.val from rfl,
    ← Algebra.norm_eq_prod_automorphisms F a.val]

lemma classMatchingAux_diagEmb_scalar {E : Type} [Field E] [NumberField E] (D : QuatAlg E) (a : Eˣ) :
    D.diagEmb (Units.map (algebraMap E D.Carrier).toMonoidHom a) = D.scalarAdelic (New.principalIdele a) :=
  Units.ext (QuaternionAlgebra.ext rfl (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap])
    (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap]) (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap]))

lemma classMatchingAux_mem_sup_scalarAdelic {E : Type} [Field E] [NumberField E] (D : QuatAlg E)
    (K : Subgroup D.QuatAdelic) {k : D.QuatAdelic} (hk : k ∈ D.scalarAdelic.range ⊔ K) :
    ∃ (z : (New.𝔸f E)ˣ) (k₀ : D.QuatAdelic), k₀ ∈ K ∧ k = D.scalarAdelic z * k₀ := by
  have hcent : ∀ (z : (New.𝔸f E)ˣ) (g : D.QuatAdelic), D.scalarAdelic z * g = g * D.scalarAdelic z :=
    fun z g ↦ Units.ext (Algebra.commutes (z : New.𝔸f E) (g : D.AdelicRing))
  rw [Subgroup.sup_eq_closure] at hk
  refine Subgroup.closure_induction ?_ ⟨1, 1, K.one_mem, by simp⟩ ?_ ?_ hk
  · rintro y (⟨z, rfl⟩ | hy)
    · exact ⟨z, 1, K.one_mem, (mul_one _).symm⟩
    · exact ⟨1, y, hy, by simp⟩
  · rintro _ _ _ _ ⟨z₁, k₁, hk₁, rfl⟩ ⟨z₂, k₂, hk₂, rfl⟩
    exact ⟨z₁ * z₂, k₁ * k₂, K.mul_mem hk₁ hk₂, by rw [mul_assoc, ← mul_assoc k₁, ← hcent z₂ k₁, map_mul]; group⟩
  · rintro _ _ ⟨z, k₀, hk₀, rfl⟩
    exact ⟨z⁻¹, k₀⁻¹, K.inv_mem hk₀, by rw [mul_inv_rev, ← map_inv, ← hcent z⁻¹ k₀⁻¹]⟩

lemma classMatchingAux_cosetFn_left_inv_doubleCoset {E : Type} [Field E] [NumberField E] (D : QuatAlg E)
    (K : Subgroup D.QuatAdelic) (a : MonoidAlgebra ℂ D.QuatAdelic) (g₀ : D.QuatAdelic)
    (ha : ∀ q : D.QuatAdelic ⧸ K, New.Variety.cosetFn K a q =
      open scoped Classical in if q.out ∈ (K : Set D.QuatAdelic) * {g₀} * (K : Set D.QuatAdelic) then 1 else 0)
    (k : D.QuatAdelic) (hk : k ∈ K) (q : D.QuatAdelic ⧸ K) :
    New.Variety.cosetFn K a (k • q) = New.Variety.cosetFn K a q := by
  classical
  rw [ha (k • q), ha q]
  have hmk : QuotientGroup.mk (s := K) (k * q.out) = QuotientGroup.mk (s := K) (k • q).out := by
    change (k • (QuotientGroup.mk (s := K) q.out) : D.QuatAdelic ⧸ K) = QuotientGroup.mk (s := K) (k • q).out
    rw [QuotientGroup.out_eq' q, QuotientGroup.out_eq' (k • q)]
  let k' := (k * q.out)⁻¹ * (k • q).out
  have hk' : k' ∈ K := QuotientGroup.eq.mp hmk
  have hout : (k • q).out = k * q.out * k' := by dsimp [k']; group
  have hmem : (k • q).out ∈ (K : Set D.QuatAdelic) * {g₀} * (K : Set D.QuatAdelic) ↔
      q.out ∈ (K : Set D.QuatAdelic) * {g₀} * (K : Set D.QuatAdelic) := by
    refine ⟨fun ⟨_, ⟨a₁, ha₁, _, hx, rfl⟩, a₂, ha₂, h⟩ ↦ ?_, fun ⟨_, ⟨a₁, ha₁, _, hx, rfl⟩, a₂, ha₂, h⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hx] at h
      exact ⟨k⁻¹ * a₁ * g₀, ⟨k⁻¹ * a₁, K.mul_mem (K.inv_mem hk) ha₁, g₀, rfl, rfl⟩,
        a₂ * k'⁻¹, K.mul_mem ha₂ (K.inv_mem hk'), by
          change k⁻¹ * a₁ * g₀ * (a₂ * k'⁻¹) = q.out
          rw [show k⁻¹ * a₁ * g₀ * (a₂ * k'⁻¹) = k⁻¹ * (a₁ * g₀ * a₂) * k'⁻¹ by group,
            show a₁ * g₀ * a₂ = (k • q).out from h, hout]; group⟩
    · rw [Set.mem_singleton_iff.mp hx] at h
      exact ⟨k * a₁ * g₀, ⟨k * a₁, K.mul_mem hk ha₁, g₀, rfl, rfl⟩, a₂ * k', K.mul_mem ha₂ hk', by
        change k * a₁ * g₀ * (a₂ * k') = (k • q).out
        rw [show k * a₁ * g₀ * (a₂ * k') = k * (a₁ * g₀ * a₂) * k' by group,
          show a₁ * g₀ * a₂ = q.out from h, hout]⟩
  simp only [hmem]

lemma classMatchingAux_trace_det_quat_algEquiv {K : Type*} [Field K] [CharZero K] {a b : K}
    (φ : ℍ[K, a, b] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (x : ℍ[K, a, b]) :
    (φ x).trace = 2 * x.re ∧ (φ x).det = quatNrd x := by
  by_cases hc : x = algebraMap K ℍ[K, a, b] x.re
  · have hφ : φ x = x.re • 1 := by conv_lhs => rw [hc, φ.commutes, Algebra.algebraMap_eq_smul_one]
    rw [hφ]
    refine ⟨by simp [Matrix.trace], ?_⟩
    conv_rhs => rw [hc]
    simp [quatNrd]; ring
  · have hq : φ x ^ 2 - (2 * x.re) • φ x + (quatNrd x) • 1 = 0 := by
      rw [← map_one φ, ← map_smul, ← map_smul, ← map_pow, ← map_sub, ← map_add]
      convert map_zero φ; ext <;> simp [quatNrd, sq] <;> ring
    have hm : φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two] <;> ring
    have hdiff : ((φ x).trace - 2 * x.re) • φ x = ((φ x).det - quatNrd x) • 1 := by
      have hsub := congrArg₂ (· - ·) hq hm; rw [sub_zero] at hsub
      ext i j; have hij := congrFun (congrFun hsub i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Matrix.zero_apply] at hij ⊢; linear_combination hij
    have htr : (φ x).trace = 2 * x.re := by
      by_contra hne; have ht : (φ x).trace - 2 * x.re ≠ 0 := sub_ne_zero.mpr hne
      let c := ((φ x).trace - 2 * x.re)⁻¹ * ((φ x).det - quatNrd x)
      have hx : x = algebraMap K ℍ[K, a, b] c := φ.injective <| by
        rw [φ.commutes, Algebra.algebraMap_eq_smul_one, ← inv_smul_smul₀ ht (φ x), hdiff, smul_smul]
      exact hc ((congrArg QuaternionAlgebra.re hx).symm ▸ hx)
    refine ⟨htr, ?_⟩
    rw [htr, sub_self, zero_smul] at hdiff
    have h00 := congrFun (congrFun hdiff 0) 0
    simp only [Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one] at h00
    exact sub_eq_zero.mp h00.symm

lemma classMatchingAux_scalar_mem_locMaxCompact {E : Type} [Field E] [NumberField E] (u : New.FinPlace E)
    (z : (New.LocField u)ˣ) (hz : Valued.v z.val = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ locMaxCompact u :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin 2)
    ⟨⟨z.val, New.mem_LocInt.mpr hz.le⟩, ⟨z⁻¹.val, New.mem_LocInt.mpr (by simp [hz])⟩,
      Subtype.ext z.val_inv, Subtype.ext z.inv_val⟩,
    Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

lemma classMatchingAux_localDoubleCosetTestFn_eq_one_of_unram {E : Type} [Field E] [NumberField E]
    {u : New.FinPlace E} (χ_u : (New.LocField u)ˣ →* ℂˣ)
    (hχ : ∀ z : (New.LocField u)ˣ, Valued.v z.val = 1 → χ_u z = 1)
    {g : GL (Fin 2) (New.LocField u)} (hg : g ∈ locMaxCompact u) :
    localDoubleCosetTestFn χ_u (locMaxCompact u) 1 g = 1 := by
  classical
  have hmem0 : (1 : GL (Fin 2) (New.LocField u))⁻¹ * g ∈
      (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) *
        {(1 : GL (Fin 2) (New.LocField u))} *
        (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) := by
    simpa using Set.mul_mem_mul
      (Set.mul_mem_mul (locMaxCompact u).one_mem (Set.mem_singleton (1 : GL (Fin 2) (New.LocField u)))) hg
  have hex : ∃ z : (New.LocField u)ˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * g ∈
      (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) *
        {(1 : GL (Fin 2) (New.LocField u))} *
        (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) :=
    ⟨1, (map_one (Matrix.GeneralLinearGroup.scalar (Fin 2) :
      (New.LocField u)ˣ →* GL (Fin 2) (New.LocField u))).symm ▸ hmem0⟩
  dsimp only [localDoubleCosetTestFn]; simp only [hex, ↓reduceDIte]
  obtain ⟨_, ⟨k₁, hk₁, _, hx, rfl⟩, k₂, hk₂, heq⟩ := hex.choose_spec
  dsimp only at heq; rw [Set.mem_singleton_iff.mp hx, mul_one] at heq
  have hz_mem : Matrix.GeneralLinearGroup.scalar (Fin 2) hex.choose ∈ locMaxCompact u := by
    have hinv : (Matrix.GeneralLinearGroup.scalar (Fin 2) hex.choose)⁻¹ = (k₁ * k₂) * g⁻¹ := by rw [heq]; group
    have h2 : (Matrix.GeneralLinearGroup.scalar (Fin 2) hex.choose)⁻¹ ∈ locMaxCompact u :=
      hinv ▸ mul_mem (mul_mem hk₁ hk₂) (inv_mem hg)
    simpa only [inv_inv] using inv_mem h2
  have hv1 : Valued.v (hex.choose : New.LocField u) = 1 := by
    rcases hz_mem with ⟨M₁, hM₁⟩
    have hM₂ : Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) M₁⁻¹ =
        (Matrix.GeneralLinearGroup.scalar (Fin 2) hex.choose)⁻¹ := by
      rw [map_inv, hM₁]
    have hle : Valued.v (hex.choose : New.LocField u) ≤ 1 := by
      have h00 := congrArg (fun X : GL (Fin 2) (New.LocField u) ↦ X.val 0 0) hM₁
      simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.GeneralLinearGroup.map_apply, Matrix.diagonal_apply_eq] at h00
      rw [← h00]; exact New.mem_LocInt.mp (M₁.val 0 0).prop
    have hle_inv : Valued.v ((hex.choose : New.LocField u)⁻¹) ≤ 1 := by
      have h00 := congrArg (fun X : GL (Fin 2) (New.LocField u) ↦ X.val 0 0) hM₂
      simp only [← map_inv, Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.GeneralLinearGroup.map_apply, Matrix.diagonal_apply_eq] at h00
      erw [← h00]; exact New.mem_LocInt.mp ((M₁⁻¹).val 0 0).prop
    refine le_antisymm hle ?_; by_contra! hlt
    have : Valued.v (1 : New.LocField u) < 1 := by
      rw [← mul_inv_cancel₀ hex.choose.ne_zero, Valuation.map_mul]; exact mul_lt_one_of_lt_of_le hlt hle_inv
    simp at this
  rw [hχ hex.choose hv1]; simp

lemma classMatchingAux_finprod_ne_zero_of_finite_mulSupport {α : Type*} (f : α → ℂ)
    (hf : (Function.mulSupport f).Finite) (hne : ∏ᶠ x, f x ≠ 0) (x : α) : f x ≠ 0 := by
  rw [finprod_eq_prod f hf, Finset.prod_ne_zero_iff] at hne
  by_cases hx : x ∈ hf.toFinset
  · exact hne x hx
  · have : f x = 1 := by by_contra h1; exact hx (hf.mem_toFinset.mpr h1)
    simp [this]

lemma classMatchingAux_mul_finsum_complex {α : Type*} (c : ℂ) (f : α → ℂ) :
    c * ∑ᶠ x, f x = ∑ᶠ x, c * f x := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hf : (Function.support f).Finite
    · rw [finsum_eq_sum _ hf, Finset.mul_sum, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)
        fun x hx ↦ hf.mem_toFinset.mpr fun h0 ↦ hx (by simp [h0])]
    · have hcf : ¬ (Function.support fun x ↦ c * f x).Finite := fun h ↦ hf <| h.subset fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hx ⊢; exact ⟨hc, hx⟩
      rw [finsum_of_infinite_support hf, finsum_of_infinite_support hcf, mul_zero]

lemma classMatchingAux_finsum_exists_ne_zero {α : Type*} (f : α → ℂ) (hf : ∑ᶠ x, f x ≠ 0) :
    ∃ x, f x ≠ 0 := by
  by_contra h; push Not at h; exact hf (by simp [h])

lemma classMatchingAux_re_conj_eq {E : Type} [Field E] (D : QuatAlg E) (h x : D.Carrierˣ) :
    (h⁻¹ * x * h).val.re = x.val.re := by
  have hre : ∀ u v : D.Carrier, (u * v).re = (v * u).re := fun u v ↦ by
    rcases u with ⟨⟩; rcases v with ⟨⟩; simp; ring
  rw [Units.val_mul, hre, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]

lemma classMatchingAux_quatNrd_conj_eq {E : Type} [Field E] (D : QuatAlg E) (h x : D.Carrierˣ) :
    quatNrd (h⁻¹ * x * h).val = quatNrd x.val := by
  have hn : ∀ u v : D.Carrier, quatNrd (u * v) = quatNrd u * quatNrd v := fun u v ↦ by
    rcases u with ⟨⟩; rcases v with ⟨⟩; simp [quatNrd]; ring
  rw [Units.val_mul, Units.val_mul, hn, hn]
  have hi : quatNrd (h⁻¹ : D.Carrierˣ).val * quatNrd h.val = 1 := by
    rw [← hn, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [quatNrd]
  linear_combination quatNrd x.val * hi

lemma classMatchingAux_finsum_swap_weighted {α : Type*} {p : ℕ} (c : ℂ) (f : Fin p → α → ℂ)
    (hf : ∀ i : Fin p, (Function.support (f i)).Finite)
    (hsum : (Function.support fun a ↦ c * ∑ i : Fin p, f i a).Finite) :
    c * ∑ i : Fin p, ∑ᶠ a : α, f i a = ∑ a ∈ hsum.toFinset, c * ∑ i : Fin p, f i a := by
  classical
  let S : Finset α := Finset.univ.biUnion fun i : Fin p ↦ (hf i).toFinset
  have h1 : (∑ i : Fin p, ∑ᶠ a : α, f i a) = ∑ a ∈ S, ∑ i : Fin p, f i a := by
    rw [Finset.sum_congr rfl fun i _ ↦ finsum_eq_sum_of_support_subset _ (s := S)
      (fun a ha ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hf i).mem_toFinset.mpr ha⟩)]
    exact Finset.sum_comm
  rw [h1, Finset.mul_sum]
  refine (Finset.sum_subset (fun a ha ↦ Finset.mem_biUnion.mpr (by
    by_contra h0; push Not at h0
    have hz : ∑ i : Fin p, f i a = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_contra hne; exact h0 i (Finset.mem_univ i) ((hf i).mem_toFinset.mpr hne)
    have hmem := hsum.mem_toFinset.mp ha; simp [hz] at hmem))
    fun a _ hnot ↦ ?_).symm
  by_contra hz
  exact hnot (hsum.mem_toFinset.mpr hz)

lemma classMatchingAux_support_weighted_sum_finite {α : Type*} {p : ℕ} (c : ℂ) (f : Fin p → α → ℂ)
    (hf : ∀ i : Fin p, (Function.support (f i)).Finite) :
    (Function.support fun a ↦ c * ∑ i : Fin p, f i a).Finite := by
  refine (Set.finite_iUnion fun i ↦ hf i).subset fun a ha ↦ ?_
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at ha
  by_contra hnot; simp only [Set.mem_iUnion, Function.mem_support, ne_eq, not_exists, not_not] at hnot
  exact ha.2 (Finset.sum_eq_zero fun i _ ↦ hnot i)

omit [NumberField F] in
lemma classMatchingAux_galoisAdelic_diagEmb (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    (δ : (baseChangeQuat D L).Carrierˣ) :
    galoisAdelic D σ ((baseChangeQuat D L).diagEmb δ) =
      (baseChangeQuat D L).diagEmb (galoisCarrier D σ δ) :=
  Units.ext <| by
    ext <;> simp [galoisAdelic, QuatAlg.diagEmb, galoisCarrier, quatMap, New.adeleMap_algebraMap]

omit [NumberField F] in
lemma classMatchingAux_galoisAdelic_mem_ZK (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    (K_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hK_L_gal : ∀ k ∈ K_L, galoisAdelic D σ k ∈ K_L)
    (m : (baseChangeQuat D L).QuatAdelic)
    (hm : m ∈ (baseChangeQuat D L).scalarAdelic.range ⊔ K_L) :
    galoisAdelic D σ m ∈ (baseChangeQuat D L).scalarAdelic.range ⊔ K_L := by
  let D_L := baseChangeQuat D L
  obtain ⟨z, k₀, hk₀, rfl⟩ := classMatchingAux_mem_sup_scalarAdelic D_L K_L hm
  rw [map_mul]
  have hsc : galoisAdelic D σ (D_L.scalarAdelic z) =
      D_L.scalarAdelic (z.map (New.adeleMap σ.toRingHom).toMonoidHom) :=
    Units.ext (QuaternionAlgebra.ext rfl (by simp [galoisAdelic, QuatAlg.scalarAdelic])
      (by simp [galoisAdelic, QuatAlg.scalarAdelic]) (by simp [galoisAdelic, QuatAlg.scalarAdelic]))
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨_, hsc.symm⟩) (Subgroup.mem_sup_right (hK_L_gal k₀ hk₀))

lemma classMatchingAux_w_L_conj [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) (k : ℕ) (h δ : (baseChangeQuat D L).Carrierˣ) :
    let D_L := baseChangeQuat D L
    LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
        ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) (h⁻¹ * δ * galoisCarrier D σ h))) =
      LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
        ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) δ)) := by
  let D_L := baseChangeQuat D L
  change LinearMap.trace ℂ (QuatWeightSpace L (QuatWeight.parallel k))
      ((galoisWeightMap σ k).comp (D_L.weightRep (QuatWeight.parallel k) (h⁻¹ * δ * galoisCarrier D σ h))) = _
  rw [(D_L.weightRep (QuatWeight.parallel k)).map_mul,
    Module.End.mul_eq_comp (D_L.weightRep (QuatWeight.parallel k) (h⁻¹ * δ)),
    ← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
    ← galoisWeightMap_comp_weightRep, LinearMap.comp_assoc,
    ← Module.End.mul_eq_comp (D_L.weightRep (QuatWeight.parallel k) h),
    (D_L.weightRep (QuatWeight.parallel k)).map_mul, ← mul_assoc,
    ← (D_L.weightRep (QuatWeight.parallel k)).map_mul, mul_inv_cancel, map_one, one_mul]

lemma classMatchingAux_Phi_F_ZK (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (a : MonoidAlgebra ℂ D.QuatAdelic) (g0 : D.QuatAdelic)
    (ha : ∀ q : D.QuatAdelic ⧸ K, New.Variety.cosetFn K a q =
      open scoped Classical in if q.out ∈ (K : Set D.QuatAdelic) * {g0} * (K : Set D.QuatAdelic) then 1 else 0)
    (m : D.QuatAdelic) (hm : m ∈ D.scalarAdelic.range ⊔ K) (g : D.QuatAdelic) :
    quatCentralTestFn D K χ a (m⁻¹ * g * m) = quatCentralTestFn D K χ a g := by
  obtain ⟨z, k₀, hk₀, rfl⟩ := classMatchingAux_mem_sup_scalarAdelic D K hm
  have hcent : ∀ (u : (New.𝔸f F)ˣ) (y : D.QuatAdelic), D.scalarAdelic u * y = y * D.scalarAdelic u :=
    fun u y ↦ Units.ext (Algebra.commutes (u : New.𝔸f F) (y : D.AdelicRing))
  have harg : k₀⁻¹ * (D.scalarAdelic z)⁻¹ * g * (D.scalarAdelic z * k₀) =
      k₀⁻¹ * (D.scalarAdelic (1 : (New.𝔸f F)ˣ) * g) * k₀ := by
    calc k₀⁻¹ * (D.scalarAdelic z)⁻¹ * g * (D.scalarAdelic z * k₀)
        = k₀⁻¹ * (D.scalarAdelic z⁻¹ * (g * D.scalarAdelic z)) * k₀ := by rw [← map_inv]; group
      _ = k₀⁻¹ * (D.scalarAdelic z⁻¹ * (D.scalarAdelic z * g)) * k₀ := by rw [← hcent _ g]
      _ = k₀⁻¹ * (D.scalarAdelic (1 : (New.𝔸f F)ˣ) * g) * k₀ := by
          rw [← mul_assoc (D.scalarAdelic z⁻¹), ← map_mul, inv_mul_cancel]
  rw [mul_inv_rev, harg]
  rw [quatCentralTestFn_equivariant D K χ hχ_K a
    (fun k hk q ↦ classMatchingAux_cosetFn_left_inv_doubleCoset D K a g0 ha k hk q)
    (K.inv_mem hk₀) hk₀]; simp

lemma classMatchingAux_Phi_F_center [NumberField.IsTotallyReal F] (D : QuatAlg F) (k : ℕ)
    (K : Subgroup D.QuatAdelic) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (hχ_principal : ∀ a : Fˣ, (χ (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))
    (a : MonoidAlgebra ℂ D.QuatAdelic) (g0 : D.QuatAdelic)
    (ha : ∀ q : D.QuatAdelic ⧸ K, New.Variety.cosetFn K a q =
      open scoped Classical in if q.out ∈ (K : Set D.QuatAdelic) * {g0} * (K : Set D.QuatAdelic) then 1 else 0)
    (z : D.Carrierˣ) (hz : z ∈ quatCenterSubgroup D) (δ : D.Carrierˣ) (g : D.QuatAdelic) :
    let w_F : D.Carrierˣ → ℂ := fun γ ↦
      LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k)) (D.weightRep (QuatWeight.parallel k) γ)
    quatCentralTestFn D K χ a (D.diagEmb z * g) * w_F (z * δ) =
      quatCentralTestFn D K χ a g * w_F δ := by
  let w_F : D.Carrierˣ → ℂ := fun γ ↦
    LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k)) (D.weightRep (QuatWeight.parallel k) γ)
  rcases hz with ⟨c, rfl⟩
  change quatCentralTestFn D K χ a (D.diagEmb _ * g) * w_F (_ * δ) = quatCentralTestFn D K χ a g * w_F δ
  rw [classMatchingAux_diagEmb_scalar, ← one_mul (D.scalarAdelic _ * g), ← mul_one (1 * _),
    quatCentralTestFn_equivariant D K χ hχ_K a
      (fun k hk q ↦ classMatchingAux_cosetFn_left_inv_doubleCoset D K a g0 ha k hk q)
      K.one_mem K.one_mem (New.principalIdele c) g]
  have hw : w_F (Units.map (algebraMap F D.Carrier).toMonoidHom c * δ) =
      ((Algebra.norm ℚ (c : F) : ℂ) ^ (k - 2)) * w_F δ := by
    dsimp only [w_F]
    rw [(D.weightRep (QuatWeight.parallel k)).map_mul, weightRep_central_scalar,
      smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  rw [hw, ← hχ_principal c]
  have hne0 : ((χ (New.principalIdele c) : ℂˣ) : ℂ) ≠ 0 := (χ (New.principalIdele c)).ne_zero
  field_simp [hne0]

lemma classMatchingAux_w_F_conj [NumberField.IsTotallyReal F] (D : QuatAlg F) (k : ℕ)
    (h δ : D.Carrierˣ) :
    LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
        (D.weightRep (QuatWeight.parallel k) (h⁻¹ * δ * h)) =
      LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
        (D.weightRep (QuatWeight.parallel k) δ) := by
  rw [(D.weightRep (QuatWeight.parallel k)).map_mul, (D.weightRep (QuatWeight.parallel k)).map_mul,
    Module.End.mul_eq_comp, LinearMap.trace_comp_comm', ← Module.End.mul_eq_comp, ← mul_assoc,
    ← (D.weightRep (QuatWeight.parallel k)).map_mul, mul_inv_cancel, map_one, one_mul]

end ClassMatchingAux1
end Lib.HilbertGalois.BaseChange
