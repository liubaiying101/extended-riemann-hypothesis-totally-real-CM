module

public import Lib.HilbertGalois.BaseChange.QuatHaarScaling
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Archimedean boxes of small quaternions and the product formula

Elementary global inputs of the Minkowski argument for a totally definite `D` over `F`:
* `exists_nat_pow_mul_bounds`: choice of the box size `T`;
* `exists_field_box`: `(T + 1)^[F:ℚ]` elements of `F` inside an open subgroup of `𝔸_F^f` whose
  differences have all archimedean absolute values `≤ W T`;
* `quatNrdAbs_diagEmb`: the product formula `|nrd γ|_f = |N_{F/ℚ}(nrd γ)|⁻¹` for `γ ∈ Dˣ`;
* `isUnit_of_ne_zero_of_isDefiniteQuat`: a totally definite `D` is a division algebra;
* `exists_abs_norm_nrd_le`, `exists_quat_box`: `(T + 1)^(4[F:ℚ])` elements of `D` inside an open
  lattice whose differences `x` satisfy `|N_{F/ℚ}(nrd x)| ≤ C T^(2[F:ℚ])`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section Box

/-- For `δ > 0` and `n > 0` there is `T : ℕ` with `T^n δ ≤ 1 < (T + 1)^n δ`. -/
theorem exists_nat_pow_mul_bounds {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    ∃ T : ℕ, 1 < ((T : ℝ) + 1) ^ n * δ ∧ (T : ℝ) ^ n * δ ≤ 1 := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM1 : 1 ≤ max 1 M := le_max_left 1 M
  have hM_real : 1 < ((max 1 M : ℕ) : ℝ) * δ := by
    have : 1 / δ < ((max 1 M : ℕ) : ℝ) :=
      hM.trans_le (Nat.cast_le.mpr (le_max_right 1 M))
    exact (div_lt_iff₀ hδ).mp this
  have h_ex : ∃ k : ℕ, 1 < (k : ℝ) ^ n * δ := by
    refine ⟨max 1 M, hM_real.trans_le ?_⟩
    have h1 : (1 : ℝ) ≤ ((max 1 M : ℕ) : ℝ) := by exact_mod_cast hM1
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 hn.ne') hδ.le
  let m := Nat.find h_ex
  have hm_spec : 1 < (m : ℝ) ^ n * δ := Nat.find_spec h_ex
  have hm_ne : m ≠ 0 := by
    rintro hm0
    rw [hm0] at hm_spec
    simp [hn.ne'] at hm_spec
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hsucc : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)
      exact_mod_cast this
    rwa [hsucc]
  · exact not_lt.mp (Nat.find_min h_ex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) one_pos))

variable {F : Type} [Field F] [NumberField F]

/-- **Field box**: for an open additive subgroup `U ⊆ 𝔸_F^f` there is `W ≥ 0` such that for every
`T` there are `(T + 1)^[F:ℚ]` distinct elements of `F` lying in `U` whose pairwise differences
have absolute value `≤ W T` at every infinite place. -/
theorem exists_field_box (U : AddSubgroup (New.𝔸f F)) (hU : IsOpen (U : Set (New.𝔸f F))) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ T : ℕ, ∃ β : (Fin (Module.finrank ℚ F) → Fin (T + 1)) → F,
      Function.Injective β ∧ (∀ e, algebraMap F (New.𝔸f F) (β e) ∈ U) ∧
      ∀ (e e' : Fin (Module.finrank ℚ F) → Fin (T + 1)) (w : InfinitePlace F),
        w (β e - β e') ≤ W * T := by
  obtain ⟨N, hN, hNU⟩ := New.mem_nhds_zero_finAdele_iff.mp (hU.mem_nhds U.zero_mem)
  let b₀ := NumberField.integralBasis F
  let eIdx := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b : Module.Basis (Fin (Module.finrank ℚ F)) ℚ F := b₀.reindex eIdx
  let W : ℝ := ∑ w : InfinitePlace F, ∑ i : Fin (Module.finrank ℚ F), (N : ℝ) * w (b i)
  refine ⟨W, Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg N) (apply_nonneg w _), fun T ↦ ?_⟩
  let β : (Fin (Module.finrank ℚ F) → Fin (T + 1)) → F :=
    fun c ↦ ∑ i, (((N : ℕ) : ℚ) * ((c i : ℕ) : ℚ)) • b i
  refine ⟨β, fun c c' hcc' ↦ ?_, fun c ↦ ?_, fun c c' w ↦ ?_⟩
  · ext i
    have hi := congrArg (fun x ↦ b.repr x i) hcc'
    simp only [β, map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hi
    have hN0 : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    exact Nat.cast_injective (mul_left_cancel₀ hN0 hi)
  · have hsum_int : algebraMap F (New.𝔸f F) (∑ i, ((c i : ℕ) : F) * b i) ∈ New.Ô F := by
      rw [map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [map_mul, map_natCast]
      refine mul_mem (natCast_mem _ _) (New.algebraMap_mem_Ô.mpr ?_)
      rw [show b i = b₀ (eIdx.symm i) by simp [b], NumberField.integralBasis_apply]
      exact (NumberField.RingOfIntegers.basis F (eIdx.symm i)).isIntegral_coe
    have hβ_eq : β c = (N : F) * ∑ i, ((c i : ℕ) : F) * b i := by
      simp only [β, Algebra.smul_def, map_mul, map_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hβ_eq, map_mul, map_natCast]
    exact hNU _ hsum_int
  · have hdiff : β c - β c' =
        ∑ i, ((N : F) * (((c i : ℕ) : F) - ((c' i : ℕ) : F))) * b i := by
      simp only [β, ← Finset.sum_sub_distrib, Algebra.smul_def, map_mul, map_natCast]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    calc w (∑ i, ((N : F) * (((c i : ℕ) : F) - ((c' i : ℕ) : F))) * b i)
        ≤ ∑ i, w (((N : F) * (((c i : ℕ) : F) - ((c' i : ℕ) : F))) * b i) :=
          w.val.sum_le _ _
      _ = ∑ i, (N : ℝ) * w (((c i : ℕ) : F) - ((c' i : ℕ) : F)) * w (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, map_mul, ← InfinitePlace.norm_embedding_eq w]
          simp
      _ ≤ ∑ i, (N : ℝ) * (T : ℝ) * w (b i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsub : w (((c i : ℕ) : F) - ((c' i : ℕ) : F)) ≤ (T : ℝ) := by
            rw [← InfinitePlace.norm_embedding_eq w, map_sub, map_natCast, map_natCast,
              ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, abs_sub_le_iff]
            have hci : ((c i : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.lt_succ_iff.mp (c i).isLt
            have hc'i : ((c' i : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.lt_succ_iff.mp (c' i).isLt
            constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (c i : ℕ),
              Nat.cast_nonneg (α := ℝ) (c' i : ℕ)]
          gcongr
      _ = (∑ i, (N : ℝ) * w (b i)) * (T : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ W * (T : ℝ) := by
          gcongr
          exact Finset.single_le_sum (f := fun w' : InfinitePlace F ↦ ∑ i, (N : ℝ) * w' (b i))
            (fun w' _ ↦ Finset.sum_nonneg fun i _ ↦
              mul_nonneg (Nat.cast_nonneg N) (apply_nonneg w' _)) (Finset.mem_univ w)

/-- **Product formula**: `|nrd γ|_f = |N_{F/ℚ}(nrd γ)|⁻¹` for a global unit `γ ∈ Dˣ`. -/
theorem quatNrdAbs_diagEmb (D : QuatAlg F) (γ : D.Carrierˣ) :
    quatNrdAbs D (D.diagEmb γ) =
      |((Algebra.norm ℚ (D.nrd (γ : D.Carrier)) : ℚ) : ℝ)|⁻¹ := by
  have hnrd_unit : IsUnit (D.nrd (γ : D.Carrier)) := by
    have h1 : D.nrd (γ : D.Carrier) * D.nrd ((γ⁻¹ : D.Carrierˣ) : D.Carrier) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    exact IsUnit.of_mul_eq_one _ h1
  let u : Fˣ := hnrd_unit.unit
  have hu : (u : F) = D.nrd (γ : D.Carrier) := rfl
  have h_eq : Units.map (quatNrd : D.AdelicRing →*₀ New.𝔸f F).toMonoidHom (D.diagEmb γ) =
      New.principalIdele u := by
    refine Units.ext ?_
    change quatNrd (quatMap (algebraMap F (New.𝔸f F)) (γ : D.Carrier)) =
      algebraMap F (New.𝔸f F) (u : F)
    rw [hu]
    simp [quatNrd, quatMap, QuatAlg.nrd]
  rw [quatNrdAbs, MonoidHom.comp_apply, h_eq, New.finIdeleAbs_principalIdele, hu]
  simp only [Rat.cast_inv, Rat.cast_abs]

variable [NumberField.IsTotallyReal F]

/-- A totally definite quaternion algebra is a division algebra. -/
theorem isUnit_of_ne_zero_of_isDefiniteQuat (D : QuatAlg F) (hD : D.IsDefiniteQuat)
    {x : D.Carrier} (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hpos := Carayol.realEmb_nrd_pos_of_not_split (hD τ) hx
  have hn : D.nrd x ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hxy : x * ((D.nrd x)⁻¹ • star x) = 1 := by
    have hmul : x * star x = (D.nrd x : D.Carrier) := QuaternionAlgebra.mul_star_eq_coe x
    rw [mul_smul_comm, hmul]
    ext <;> simp [hn]
  have hyx : ((D.nrd x)⁻¹ • star x) * x = 1 := by
    have hstar : star x * x = (D.nrd x : D.Carrier) := by
      rcases x with ⟨_, _, _, _⟩
      ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
    rw [smul_mul_assoc, hstar]
    ext <;> simp [hn]
  exact ⟨⟨x, (D.nrd x)⁻¹ • star x, hxy, hyx⟩, rfl⟩

/-- **Archimedean norm bound**: if all four coordinates of `x ∈ D` have absolute value `≤ B` at
every infinite place of the totally real field `F`, then `|N_{F/ℚ}(nrd x)| ≤ C B^(2[F:ℚ])`. -/
theorem exists_abs_norm_nrd_le (D : QuatAlg F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (x : D.Carrier),
      (∀ w : InfinitePlace F, w x.re ≤ B ∧ w x.imI ≤ B ∧ w x.imJ ≤ B ∧ w x.imK ≤ B) →
      |((Algebra.norm ℚ (D.nrd x) : ℚ) : ℝ)| ≤ C * B ^ (2 * Module.finrank ℚ F) := by
  let C : ℝ := ∏ w : InfinitePlace F, (1 + w D.a + w D.b + w D.a * w D.b)
  have hC_pos : 0 < C := Finset.prod_pos fun w _ ↦ by
    have ha : 0 ≤ w D.a := apply_nonneg w _
    have hb : 0 ≤ w D.b := apply_nonneg w _
    positivity
  refine ⟨C, hC_pos, fun B x hB ↦ ?_⟩
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB0 : 0 ≤ B := (apply_nonneg w₀ x.re).trans (hB w₀).1
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [NumberField.IsTotallyReal.mult_eq] using
      (NumberField.InfinitePlace.sum_mult_eq (K := F))
  have hnorm : |((Algebra.norm ℚ (D.nrd x) : ℚ) : ℝ)| =
      ∏ w : InfinitePlace F, w (D.nrd x) := by
    simpa [NumberField.IsTotallyReal.mult_eq] using
      (NumberField.InfinitePlace.prod_eq_abs_norm (D.nrd x)).symm
  rw [hnorm]
  calc ∏ w : InfinitePlace F, w (D.nrd x)
      ≤ ∏ w : InfinitePlace F, ((1 + w D.a + w D.b + w D.a * w D.b) * B ^ 2) := by
        refine Finset.prod_le_prod₀ (fun w _ ↦ apply_nonneg w _) fun w _ ↦ ?_
        rcases hB w with ⟨hr, hi, hj, hk⟩
        have hnrd : D.nrd x =
            x.re ^ 2 - D.a * x.imI ^ 2 - D.b * x.imJ ^ 2 + D.a * D.b * x.imK ^ 2 := by
          simp [QuatAlg.nrd, quatNrd]; ring
        rw [hnrd]
        have hsub : ∀ p q : F, w (p - q) ≤ w p + w q := fun p q ↦ by
          rw [sub_eq_add_neg]
          exact (w.val.add_le p (-q)).trans (by rw [w.val.map_neg]; rfl)
        have htri : w (x.re ^ 2 - D.a * x.imI ^ 2 - D.b * x.imJ ^ 2 + D.a * D.b * x.imK ^ 2) ≤
            w (x.re ^ 2) + w (D.a * x.imI ^ 2) + w (D.b * x.imJ ^ 2) +
              w (D.a * D.b * x.imK ^ 2) := by
          calc _ ≤ w (x.re ^ 2 - D.a * x.imI ^ 2 - D.b * x.imJ ^ 2) +
                w (D.a * D.b * x.imK ^ 2) := w.val.add_le _ _
            _ ≤ (w (x.re ^ 2 - D.a * x.imI ^ 2) + w (D.b * x.imJ ^ 2)) +
                w (D.a * D.b * x.imK ^ 2) := by gcongr; exact hsub _ _
            _ ≤ ((w (x.re ^ 2) + w (D.a * x.imI ^ 2)) + w (D.b * x.imJ ^ 2)) +
                w (D.a * D.b * x.imK ^ 2) := by gcongr; exact hsub _ _
        refine htri.trans ?_
        simp only [map_pow, map_mul]
        have hr2 : w x.re ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (apply_nonneg w _) hr 2
        have hi2 : w x.imI ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (apply_nonneg w _) hi 2
        have hj2 : w x.imJ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (apply_nonneg w _) hj 2
        have hk2 : w x.imK ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (apply_nonneg w _) hk 2
        have ha : 0 ≤ w D.a := apply_nonneg w _
        have hb : 0 ≤ w D.b := apply_nonneg w _
        calc w x.re ^ 2 + w D.a * w x.imI ^ 2 + w D.b * w x.imJ ^ 2 +
              w D.a * w D.b * w x.imK ^ 2
            ≤ B ^ 2 + w D.a * B ^ 2 + w D.b * B ^ 2 + w D.a * w D.b * B ^ 2 := by gcongr
          _ = (1 + w D.a + w D.b + w D.a * w D.b) * B ^ 2 := by ring
    _ = C * B ^ (2 * Module.finrank ℚ F) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard, ← pow_mul, mul_comm]

/-- **Quaternion box**: for an open additive subgroup `Λ ⊆ D.AdelicRing` there is `C > 0` such
that for every `T` there are `(T + 1)^(4[F:ℚ])` distinct elements of `D` whose diagonal images lie
in `Λ` and whose pairwise differences `x` satisfy `|N_{F/ℚ}(nrd x)| ≤ C T^(2[F:ℚ])`. -/
theorem exists_quat_box (D : QuatAlg F) (Λ : AddSubgroup D.AdelicRing)
    (hΛo : IsOpen (Λ : Set D.AdelicRing)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ,
      ∃ f : (Fin 4 → Fin (Module.finrank ℚ F) → Fin (T + 1)) → D.Carrier,
        Function.Injective f ∧ (∀ c, quatMap (algebraMap F (New.𝔸f F)) (f c) ∈ Λ) ∧
        ∀ c c', |((Algebra.norm ℚ (D.nrd (f c - f c')) : ℚ) : ℝ)| ≤
          C * (T : ℝ) ^ (2 * Module.finrank ℚ F) := by
  let ι0 : New.𝔸f F →+ D.AdelicRing :=
    { toFun := fun u ↦ ⟨u, 0, 0, 0⟩, map_zero' := by ext <;> simp,
      map_add' := fun _ _ ↦ by ext <;> simp }
  let ι1 : New.𝔸f F →+ D.AdelicRing :=
    { toFun := fun u ↦ ⟨0, u, 0, 0⟩, map_zero' := by ext <;> simp,
      map_add' := fun _ _ ↦ by ext <;> simp }
  let ι2 : New.𝔸f F →+ D.AdelicRing :=
    { toFun := fun u ↦ ⟨0, 0, u, 0⟩, map_zero' := by ext <;> simp,
      map_add' := fun _ _ ↦ by ext <;> simp }
  let ι3 : New.𝔸f F →+ D.AdelicRing :=
    { toFun := fun u ↦ ⟨0, 0, 0, u⟩, map_zero' := by ext <;> simp,
      map_add' := fun _ _ ↦ by ext <;> simp }
  have hcont : ∀ (k : New.𝔸f F → D.AdelicRing),
      (∀ i : Fin 4, Continuous fun u ↦ QuaternionAlgebra.equivTuple _ _ _ (k u) i) →
      Continuous k :=
    fun _ hk ↦ continuous_induced_rng.mpr (continuous_pi hk)
  have hc0 : Continuous ι0 := hcont _ fun i ↦ by
    fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const;
      exact continuous_const]
  have hc1 : Continuous ι1 := hcont _ fun i ↦ by
    fin_cases i <;> [exact continuous_const; exact continuous_id; exact continuous_const;
      exact continuous_const]
  have hc2 : Continuous ι2 := hcont _ fun i ↦ by
    fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id;
      exact continuous_const]
  have hc3 : Continuous ι3 := hcont _ fun i ↦ by
    fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_const;
      exact continuous_id]
  let U : AddSubgroup (New.𝔸f F) :=
    (Λ.comap ι0 ⊓ Λ.comap ι1) ⊓ (Λ.comap ι2 ⊓ Λ.comap ι3)
  have hU : IsOpen (U : Set (New.𝔸f F)) :=
    ((hΛo.preimage hc0).inter (hΛo.preimage hc1)).inter
      ((hΛo.preimage hc2).inter (hΛo.preimage hc3))
  obtain ⟨W, hW0, hβ⟩ := exists_field_box U hU
  obtain ⟨C₀, hC₀, hnorm⟩ := exists_abs_norm_nrd_le D
  refine ⟨C₀ * (max W 1) ^ (2 * Module.finrank ℚ F), by positivity, fun T ↦ ?_⟩
  obtain ⟨β, hβ_inj, hβ_mem, hβ_bound⟩ := hβ T
  let f : (Fin 4 → Fin (Module.finrank ℚ F) → Fin (T + 1)) → D.Carrier :=
    fun c ↦ ⟨β (c 0), β (c 1), β (c 2), β (c 3)⟩
  refine ⟨f, fun c c' hcc' ↦ ?_, fun c ↦ ?_, fun c c' ↦ ?_⟩
  · funext j
    fin_cases j
    · exact hβ_inj (congrArg QuaternionAlgebra.re hcc')
    · exact hβ_inj (congrArg QuaternionAlgebra.imI hcc')
    · exact hβ_inj (congrArg QuaternionAlgebra.imJ hcc')
    · exact hβ_inj (congrArg QuaternionAlgebra.imK hcc')
  · have hsum : quatMap (algebraMap F (New.𝔸f F)) (f c) =
        ι0 (algebraMap F (New.𝔸f F) (β (c 0))) + ι1 (algebraMap F (New.𝔸f F) (β (c 1))) +
        ι2 (algebraMap F (New.𝔸f F) (β (c 2))) + ι3 (algebraMap F (New.𝔸f F) (β (c 3))) := by
      ext <;> simp [f, ι0, ι1, ι2, ι3, quatMap]
    rw [hsum]
    exact Λ.add_mem (Λ.add_mem (Λ.add_mem (hβ_mem (c 0)).1.1 (hβ_mem (c 1)).1.2)
      (hβ_mem (c 2)).2.1) (hβ_mem (c 3)).2.2
  · refine (hnorm (max W 1 * T) (f c - f c') fun w ↦ ?_).trans ?_
    · have hle : W * T ≤ max W 1 * T :=
        mul_le_mul_of_nonneg_right (le_max_left W 1) (Nat.cast_nonneg T)
      exact ⟨(hβ_bound (c 0) (c' 0) w).trans hle, (hβ_bound (c 1) (c' 1) w).trans hle,
             (hβ_bound (c 2) (c' 2) w).trans hle, (hβ_bound (c 3) (c' 3) w).trans hle⟩
    · rw [mul_pow, mul_assoc]

end Box

end Lib.HilbertGalois.BaseChange
