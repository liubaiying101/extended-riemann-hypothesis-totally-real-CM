module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.Adelic.Adeles.AdditiveCharacter
import Mathlib.Topology.Algebra.Group.Units

/-!
# Topology of `D.AdelicRing = ℍ[𝔸_F^f, a, b]` and of `D.QuatAdelic`

`D.AdelicRing` carries the scoped topology `Lib.HilbertGalois.instTopologicalSpaceQuat` (induced by
`QuaternionAlgebra.equivTuple` from `Fin 4 → 𝔸_F^f`) and `D.QuatAdelic = D.AdelicRingˣ` the units
topology (induced by `Units.embedProduct`). This file records the topological facts consumed by
the finiteness proof of the class set `Dˣ \ Dˣ(𝔸_F^f) / K`:
* `continuousMul_quatAdelicRing`, `continuousSMul_quatAdelicRing`, `t2Space_quatAdelicRing`;
* `isCompact_quatAdelic_setOf`: compactness of `{u | M • u ∈ S ∧ u⁻¹ ∈ T}` in the units topology;
* `exists_quat_compact_open_lattice`: a compact open multiplicatively closed lattice `Λ`;
* `exists_diagEmb_mul_lattice_subset`: every `g` can be scaled by `Dˣ` to preserve `Λ`;
* `quat_finite_doubleCoset_of_compact_cover`: a compact fundamental set gives finite class sets.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section AdelicTopology

variable {F : Type} [Field F] [NumberField F]

/-- Multiplication on `D.AdelicRing = ℍ[𝔸_F^f, a, b]` is continuous for the coordinatewise
(product) topology. -/
theorem continuousMul_quatAdelicRing (D : QuatAlg F) : ContinuousMul D.AdelicRing := by
  refine ⟨?_⟩
  have h0 : Continuous (QuaternionAlgebra.equivTuple
      (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)) := continuous_induced_dom
  have hre : Continuous fun y : D.AdelicRing ↦ y.re := (continuous_apply 0).comp h0
  have himI : Continuous fun y : D.AdelicRing ↦ y.imI := (continuous_apply 1).comp h0
  have himJ : Continuous fun y : D.AdelicRing ↦ y.imJ := (continuous_apply 2).comp h0
  have himK : Continuous fun y : D.AdelicRing ↦ y.imK := (continuous_apply 3).comp h0
  rw [continuous_induced_rng, continuous_pi_iff]
  intro i
  fin_cases i <;>
    simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    fun_prop

/-- Scalar multiplication `𝔸_F^f × D.AdelicRing → D.AdelicRing` is continuous. -/
theorem continuousSMul_quatAdelicRing (D : QuatAlg F) :
    ContinuousSMul (New.𝔸f F) D.AdelicRing := by
  refine ⟨?_⟩
  have h0 : Continuous (QuaternionAlgebra.equivTuple
      (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)) := continuous_induced_dom
  have hre : Continuous fun y : D.AdelicRing ↦ y.re := (continuous_apply 0).comp h0
  have himI : Continuous fun y : D.AdelicRing ↦ y.imI := (continuous_apply 1).comp h0
  have himJ : Continuous fun y : D.AdelicRing ↦ y.imJ := (continuous_apply 2).comp h0
  have himK : Continuous fun y : D.AdelicRing ↦ y.imK := (continuous_apply 3).comp h0
  rw [continuous_induced_rng, continuous_pi_iff]
  intro i
  fin_cases i <;>
    simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul] <;>
    fun_prop

/-- `D.AdelicRing` is Hausdorff. -/
theorem t2Space_quatAdelicRing (D : QuatAlg F) : T2Space D.AdelicRing :=
  let e := QuaternionAlgebra.equivTuple
    (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  (⟨Topology.IsInducing.induced e, e.injective⟩ : Topology.IsEmbedding e).t2Space

/-- **Compactness criterion in the units topology**: for compact `S T ⊆ D.AdelicRing` and
`M ≠ 0`, the set of `u ∈ Dˣ(𝔸_F^f)` with `M • u ∈ S` and `u⁻¹ ∈ T` is compact. -/
theorem isCompact_quatAdelic_setOf (D : QuatAlg F) {S T : Set D.AdelicRing}
    (hS : IsCompact S) (hT : IsCompact T) {M : ℕ} (hM : M ≠ 0) :
    IsCompact {u : D.QuatAdelic | M • (u : D.AdelicRing) ∈ S ∧
      ((u⁻¹ : D.QuatAdelic) : D.AdelicRing) ∈ T} := by
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  let : ContinuousSMul (New.𝔸f F) D.AdelicRing := continuousSMul_quatAdelicRing D
  let : T2Space D.AdelicRing := t2Space_quatAdelicRing D
  let c : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele hM).unit
  have hS' : IsCompact ((fun x : D.AdelicRing ↦ ((c⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) • x) '' S) :=
    hS.image (continuous_const_smul _)
  have hT' : IsCompact (MulOpposite.op '' T) := hT.image MulOpposite.continuous_op
  convert Units.isClosedEmbedding_embedProduct.isCompact_preimage (hS'.prod hT') using 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Units.embedProduct_apply,
    Set.mem_image, MulOpposite.op_inj, exists_eq_right]
  refine and_congr_left fun _ ↦ ⟨fun hu ↦ ⟨M • (u : D.AdelicRing), hu, ?_⟩, ?_⟩
  · have hM_smul : M • (u : D.AdelicRing) = (c : New.𝔸f F) • (u : D.AdelicRing) := by
      simp [c, Nat.cast_smul_eq_nsmul]
    rw [hM_smul, ← smul_assoc, smul_eq_mul, Units.inv_mul, one_smul]
  · rintro ⟨x, hx, hxu⟩
    have hM_smul : M • (u : D.AdelicRing) = (c : New.𝔸f F) • (u : D.AdelicRing) := by
      simp [c, Nat.cast_smul_eq_nsmul]
    rw [hM_smul, ← hxu, ← smul_assoc, smul_eq_mul, Units.mul_inv, one_smul]
    exact hx

/-- There is a compact open additive subgroup `Λ ⊆ D.AdelicRing` which is closed under
multiplication and contains a nonzero natural multiple of `1`
(e.g. `Λ = {N • z | z` with coordinates in `Ô}` for `N` clearing the denominators of `a, b, ab`). -/
theorem exists_quat_compact_open_lattice (D : QuatAlg F) :
    ∃ Λ : AddSubgroup D.AdelicRing, IsCompact (Λ : Set D.AdelicRing) ∧
      IsOpen (Λ : Set D.AdelicRing) ∧ (∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) ∧
      ∃ m : ℕ, m ≠ 0 ∧ m • (1 : D.AdelicRing) ∈ Λ := by
  let : ContinuousSMul (New.𝔸f F) D.AdelicRing := continuousSMul_quatAdelicRing D
  let a_ad : New.𝔸f F := algebraMap F (New.𝔸f F) D.a
  let b_ad : New.𝔸f F := algebraMap F (New.𝔸f F) D.b
  obtain ⟨N, hN, hN_mem⟩ := New.exists_forall_mul_mem_Ô ![a_ad, b_ad, a_ad * b_ad]
  have ha_mem : (N : New.𝔸f F) * a_ad ∈ New.Ô F := hN_mem 0
  have hb_mem : (N : New.𝔸f F) * b_ad ∈ New.Ô F := hN_mem 1
  have hab_mem : (N : New.𝔸f F) * (a_ad * b_ad) ∈ New.Ô F := hN_mem 2
  let Λ₀ : AddSubgroup D.AdelicRing :=
    { carrier := {z | z.re ∈ New.Ô F ∧ z.imI ∈ New.Ô F ∧ z.imJ ∈ New.Ô F ∧ z.imK ∈ New.Ô F}
      zero_mem' := ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
      add_mem' := fun hx hy ↦
        ⟨add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1, add_mem hx.2.2.1 hy.2.2.1,
          add_mem hx.2.2.2 hy.2.2.2⟩
      neg_mem' := fun hx ↦
        ⟨neg_mem hx.1, neg_mem hx.2.1, neg_mem hx.2.2.1, neg_mem hx.2.2.2⟩ }
  let e := QuaternionAlgebra.equivTuple a_ad 0 b_ad
  let O4 : Set (Fin 4 → New.𝔸f F) := Set.univ.pi fun _ ↦ (New.Ô F : Set (New.𝔸f F))
  have hΛ₀_pre : (Λ₀ : Set D.AdelicRing) = e ⁻¹' O4 := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_univ_pi,
      Λ₀, O4, e, QuaternionAlgebra.equivTuple_apply]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption,
      fun h ↦ ⟨h 0, h 1, h 2, h 3⟩⟩
  have hΛ₀_im : (Λ₀ : Set D.AdelicRing) = e.symm '' O4 := by
    ext z
    rw [hΛ₀_pre]
    exact ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩,
      fun ⟨w, hw, hwe⟩ ↦ by subst hwe; simpa using hw⟩
  have he_symm_cont : Continuous e.symm :=
    continuous_induced_rng.mpr (by
      change Continuous fun x : Fin 4 → New.𝔸f F ↦ e (e.symm x)
      simp only [Equiv.apply_symm_apply]
      exact continuous_id)
  have hΛ₀c : IsCompact (Λ₀ : Set D.AdelicRing) := by
    rw [hΛ₀_im]
    exact (isCompact_univ_pi fun _ ↦ New.isCompact_Ô).image he_symm_cont
  have hΛ₀o : IsOpen (Λ₀ : Set D.AdelicRing) := by
    rw [hΛ₀_pre]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô).preimage continuous_induced_dom
  let c : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele hN).unit
  let Λ : AddSubgroup D.AdelicRing :=
    { carrier := (fun z : D.AdelicRing ↦ (c : New.𝔸f F) • z) '' (Λ₀ : Set D.AdelicRing)
      zero_mem' := ⟨0, Λ₀.zero_mem, smul_zero _⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, Λ₀.add_mem hx hy, smul_add _ x y⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, Λ₀.neg_mem hx, smul_neg _ x⟩ }
  refine ⟨Λ, ?_, ?_, ?_, N, hN, ?_⟩
  · exact hΛ₀c.image (continuous_const_smul _)
  · have hΛ_eq : (Λ : Set D.AdelicRing) = Homeomorph.smul c '' (Λ₀ : Set D.AdelicRing) := rfl
    rw [hΛ_eq]
    exact (Homeomorph.smul c).isOpen_image.mpr hΛ₀o
  · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    refine ⟨(N : New.𝔸f F) • (z₁ * z₂), ?_, ?_⟩
    · have hN_O : (N : New.𝔸f F) ∈ New.Ô F := natCast_mem (New.Ô F) N
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (N : New.𝔸f F) * (z₁ * z₂).re ∈ New.Ô F
        have h_eq : (N : New.𝔸f F) * (z₁ * z₂).re =
            (N : New.𝔸f F) * (z₁.re * z₂.re) + ((N : New.𝔸f F) * a_ad) * (z₁.imI * z₂.imI) +
              ((N : New.𝔸f F) * b_ad) * (z₁.imJ * z₂.imJ) -
              ((N : New.𝔸f F) * (a_ad * b_ad)) * (z₁.imK * z₂.imK) := by
          simp only [QuaternionAlgebra.re_mul]; ring
        rw [h_eq]
        exact sub_mem (add_mem (add_mem (mul_mem hN_O (mul_mem hz₁.1 hz₂.1))
          (mul_mem ha_mem (mul_mem hz₁.2.1 hz₂.2.1)))
          (mul_mem hb_mem (mul_mem hz₁.2.2.1 hz₂.2.2.1)))
          (mul_mem hab_mem (mul_mem hz₁.2.2.2 hz₂.2.2.2))
      · change (N : New.𝔸f F) * (z₁ * z₂).imI ∈ New.Ô F
        have h_eq : (N : New.𝔸f F) * (z₁ * z₂).imI =
            (N : New.𝔸f F) * (z₁.re * z₂.imI + z₁.imI * z₂.re) -
              ((N : New.𝔸f F) * b_ad) * (z₁.imJ * z₂.imK) +
              ((N : New.𝔸f F) * b_ad) * (z₁.imK * z₂.imJ) := by
          simp only [QuaternionAlgebra.imI_mul]; ring
        rw [h_eq]
        exact add_mem (sub_mem (mul_mem hN_O (add_mem (mul_mem hz₁.1 hz₂.2.1) (mul_mem hz₁.2.1 hz₂.1)))
          (mul_mem hb_mem (mul_mem hz₁.2.2.1 hz₂.2.2.2)))
          (mul_mem hb_mem (mul_mem hz₁.2.2.2 hz₂.2.2.1))
      · change (N : New.𝔸f F) * (z₁ * z₂).imJ ∈ New.Ô F
        have h_eq : (N : New.𝔸f F) * (z₁ * z₂).imJ =
            (N : New.𝔸f F) * (z₁.re * z₂.imJ + z₁.imJ * z₂.re) +
              ((N : New.𝔸f F) * a_ad) * (z₁.imI * z₂.imK) -
              ((N : New.𝔸f F) * a_ad) * (z₁.imK * z₂.imI) := by
          simp only [QuaternionAlgebra.imJ_mul]; ring
        rw [h_eq]
        exact sub_mem (add_mem (mul_mem hN_O (add_mem (mul_mem hz₁.1 hz₂.2.2.1) (mul_mem hz₁.2.2.1 hz₂.1)))
          (mul_mem ha_mem (mul_mem hz₁.2.1 hz₂.2.2.2)))
          (mul_mem ha_mem (mul_mem hz₁.2.2.2 hz₂.2.1))
      · change (N : New.𝔸f F) * (z₁ * z₂).imK ∈ New.Ô F
        have h_eq : (N : New.𝔸f F) * (z₁ * z₂).imK =
            (N : New.𝔸f F) * (z₁.re * z₂.imK + z₁.imI * z₂.imJ -
              z₁.imJ * z₂.imI + z₁.imK * z₂.re) := by
          simp only [QuaternionAlgebra.imK_mul]; ring
        rw [h_eq]
        exact mul_mem hN_O (add_mem (sub_mem (add_mem (mul_mem hz₁.1 hz₂.2.2.2)
          (mul_mem hz₁.2.1 hz₂.2.2.1)) (mul_mem hz₁.2.2.1 hz₂.2.1))
          (mul_mem hz₁.2.2.2 hz₂.1))
    · simp only [c, IsUnit.unit_spec]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  · refine ⟨1, ⟨one_mem _, zero_mem _, zero_mem _, zero_mem _⟩, ?_⟩
    simp [c, Nat.cast_smul_eq_nsmul]

/-- For a compact open additive subgroup `Λ ⊆ D.AdelicRing` and `g ∈ Dˣ(𝔸_F^f)` there is a global
unit `γ ∈ Dˣ` (a nonzero natural number) with `(γ g) Λ ⊆ Λ`. -/
theorem exists_diagEmb_mul_lattice_subset (D : QuatAlg F) (Λ : AddSubgroup D.AdelicRing)
    (hΛc : IsCompact (Λ : Set D.AdelicRing)) (hΛo : IsOpen (Λ : Set D.AdelicRing))
    (g : D.QuatAdelic) :
    ∃ γ : D.Carrierˣ, ∀ y ∈ Λ, ((D.diagEmb γ * g : D.QuatAdelic) : D.AdelicRing) * y ∈ Λ := by
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  let : ContinuousSMul (New.𝔸f F) D.AdelicRing := continuousSMul_quatAdelicRing D
  have hK : IsCompact ((fun y : D.AdelicRing ↦ (g : D.AdelicRing) * y) '' (Λ : Set D.AdelicRing)) :=
    hΛc.image (continuous_const.mul continuous_id)
  obtain ⟨N, hN, hN_mem⟩ :=
    New.exists_natCast_smul_mem_of_isCompact F hK (hΛo.mem_nhds Λ.zero_mem)
  let γ : D.Carrierˣ :=
    ((Nat.cast_ne_zero.mpr hN).isUnit.map (algebraMap F D.Carrier)).unit
  refine ⟨γ, fun y hy ↦ ?_⟩
  have h_eq : ((D.diagEmb γ * g : D.QuatAdelic) : D.AdelicRing) * y =
      (N : New.𝔸f F) • ((g : D.AdelicRing) * y) := by
    have hγ : ((D.diagEmb γ : D.QuatAdelic) : D.AdelicRing) =
        algebraMap (New.𝔸f F) D.AdelicRing (N : New.𝔸f F) := by
      ext <;> simp [QuatAlg.diagEmb, γ, quatMap]
    rw [Units.val_mul, hγ, mul_assoc, Algebra.smul_def]
  rw [h_eq]
  exact hN_mem _ ⟨y, hy, rfl⟩

/-- **Finite class set from a compact fundamental set**: if `Dˣ(𝔸_F^f) = Dˣ · C` with `C` compact,
then `Dˣ \ Dˣ(𝔸_F^f) / H` is finite for every subgroup `H` containing an open subgroup `K`. -/
theorem quat_finite_doubleCoset_of_compact_cover (D : QuatAlg F) {C : Set D.QuatAdelic}
    (hC : IsCompact C) (hcov : ∀ g : D.QuatAdelic, ∃ γ : D.Carrierˣ, ∃ c ∈ C, g = D.diagEmb γ * c)
    {K H : Subgroup D.QuatAdelic} (hK : IsOpen (K : Set D.QuatAdelic)) (hKH : K ≤ H) :
    Finite (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (H : Set D.QuatAdelic)) := by
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  have hcov_open : C ⊆ ⋃ c ∈ C, (fun x : D.QuatAdelic ↦ c⁻¹ * x) ⁻¹' (K : Set D.QuatAdelic) := by
    intro c hc
    exact Set.mem_biUnion hc (by simp [K.one_mem])
  obtain ⟨s, _, hs_fin, hs_cov⟩ := hC.elim_finite_subcover_image
    (fun c _ ↦ hK.preimage (continuous_const.mul continuous_id)) hcov_open
  let : Finite s := hs_fin.to_subtype
  have h_surj : Function.Surjective
      (fun c : s ↦ DoubleCoset.mk D.diagEmb.range H c.1) := by
    intro q
    obtain ⟨γ, c', hc'C, hq_eq⟩ := hcov q.out
    obtain ⟨c, hc_mem, hc'_cov⟩ := Set.mem_iUnion₂.mp (hs_cov hc'C)
    refine ⟨⟨c, hc_mem⟩, ?_⟩
    rw [← DoubleCoset.out_eq' q, hq_eq]
    refine (DoubleCoset.eq (H := D.diagEmb.range) (K := H)
      (a := c) (b := D.diagEmb γ * c')).mpr ⟨D.diagEmb γ, ⟨γ, rfl⟩, c⁻¹ * c', hKH hc'_cov, ?_⟩
    group
  exact Finite.of_surjective _ h_surj

end AdelicTopology

end Lib.HilbertGalois.BaseChange
