module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalStab
public import Lib.Shimura.HeckeTower.HeckeData
import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormulaAux2
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit

/-!
# Twisted trace formula on `DefiniteQuatFormsChar` over the class set

Defines `quatCentralTestFn` (the central-character average of a group-ring operator `a`) and
proves `trace_definiteQuatFormsChar_eq_classSum`: the finite-dimensional trace of a (twisted)
Hecke operator on `DefiniteQuatFormsChar D k K χ` expands as a finite weighted sum over the
class set `Dˣ \ Dˣ(𝔸_F^f) / (Z · K)` of `quatCentralTestFn` times the weight-space trace.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TraceFormula

variable {F : Type} [Field F] [NumberField F]

/-- Central-character average on `Dˣ(𝔸_F^f)` of the right-`K`-invariant coset function
`New.Variety.cosetFn K a`: sums `cosetFn K a q * (χ z)⁻¹` over left `K`-cosets `q` meeting
`Z · g`. -/
def quatCentralTestFn (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (a : MonoidAlgebra ℂ D.QuatAdelic) (g : D.QuatAdelic) : ℂ :=
  ∑ᶠ q : D.QuatAdelic ⧸ K,
    New.Variety.cosetFn K a q *
      open scoped Classical in
      if h : ∃ z : (New.𝔸f F)ˣ,
          (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ * g) : D.QuatAdelic ⧸ K) = q
      then (χ h.choose : ℂ)⁻¹ else 0

/-- `quatCentralTestFn` is additive in the group-ring element `a`. -/
theorem quatCentralTestFn_add (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (a b : MonoidAlgebra ℂ D.QuatAdelic) (g : D.QuatAdelic) :
    quatCentralTestFn D K χ (a + b) g =
      quatCentralTestFn D K χ a g + quatCentralTestFn D K χ b g := by
  have hfin (x : MonoidAlgebra ℂ D.QuatAdelic) :
      (Function.support fun q ↦ New.Variety.cosetFn K x q * traceFormulaAux_testWeight D K χ g q).Finite :=
    (New.Variety.cosetFn K x).support.finite_toSet.subset fun q hq ↦
      Finsupp.mem_support_iff.mpr fun h0 ↦ hq (by simp [h0])
  have hadd (q : D.QuatAdelic ⧸ K) :
      New.Variety.cosetFn K (a + b) q = New.Variety.cosetFn K a q + New.Variety.cosetFn K b q := by
    simp [New.Variety.cosetFn, map_add]
  change ∑ᶠ q, New.Variety.cosetFn K (a + b) q * traceFormulaAux_testWeight D K χ g q =
    (∑ᶠ q, New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ g q) +
    (∑ᶠ q, New.Variety.cosetFn K b q * traceFormulaAux_testWeight D K χ g q)
  simp_rw [hadd, add_mul]
  exact finsum_add_distrib (hfin a) (hfin b)

/-- `quatCentralTestFn` is `ℂ`-homogeneous in the group-ring element `a`. -/
theorem quatCentralTestFn_smul (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (c : ℂ) (a : MonoidAlgebra ℂ D.QuatAdelic) (g : D.QuatAdelic) :
    quatCentralTestFn D K χ (c • a) g = c * quatCentralTestFn D K χ a g := by
  have hsmul (q : D.QuatAdelic ⧸ K) :
      New.Variety.cosetFn K (c • a) q = c * New.Variety.cosetFn K a q := by
    simp [New.Variety.cosetFn, map_smul, smul_eq_mul]
  change ∑ᶠ q, New.Variety.cosetFn K (c • a) q * traceFormulaAux_testWeight D K χ g q =
    c * ∑ᶠ q, New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ g q
  simp_rw [hsmul, mul_assoc]
  exact traceFormulaAux_finsum_mul_cosetFn D a _ c

/-- Bi-`K`-invariance and `χ⁻¹`-equivariance of `quatCentralTestFn` when `χ` kills `Z ∩ K` and
`cosetFn K a` is left-`K`-invariant. -/
theorem quatCentralTestFn_equivariant (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (a : MonoidAlgebra ℂ D.QuatAdelic)
    (ha_left : ∀ k ∈ K, ∀ q : D.QuatAdelic ⧸ K,
      New.Variety.cosetFn K a (k • q) = New.Variety.cosetFn K a q)
    {k₁ k₂ : D.QuatAdelic} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (z : (New.𝔸f F)ˣ) (g : D.QuatAdelic) :
    quatCentralTestFn D K χ a (k₁ * (D.scalarAdelic z * g) * k₂) =
      (χ z : ℂ)⁻¹ * quatCentralTestFn D K χ a g := by
  change ∑ᶠ q, New.Variety.cosetFn K a q *
      traceFormulaAux_testWeight D K χ (k₁ * (D.scalarAdelic z * g) * k₂) q =
    (χ z : ℂ)⁻¹ * ∑ᶠ q, New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ g q
  rw [← finsum_comp_equiv (MulAction.toPerm k₁)]
  have hterm (q : D.QuatAdelic ⧸ K) :
      New.Variety.cosetFn K a (k₁ • q) *
        traceFormulaAux_testWeight D K χ (k₁ * (D.scalarAdelic z * g) * k₂) (k₁ • q) =
      (χ z : ℂ)⁻¹ * (New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ g q) := by
    rw [ha_left k₁ hk₁ q, traceFormulaAux_testWeight_mul_eq D K χ hχ_K k₁ k₂ hk₁ hk₂ z g q]; ring
  simp only [MulAction.toPerm_apply]
  simp_rw [hterm]
  exact traceFormulaAux_finsum_mul_cosetFn D a _ _

private lemma quatCentralTestFn_scalar_mul (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (a : MonoidAlgebra ℂ D.QuatAdelic) (z : (New.𝔸f F)ˣ) (g : D.QuatAdelic) :
    quatCentralTestFn D K χ a (D.scalarAdelic z * g) =
      (χ z : ℂ)⁻¹ * quatCentralTestFn D K χ a g := by
  change ∑ᶠ q, New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ (D.scalarAdelic z * g) q =
    (χ z : ℂ)⁻¹ * ∑ᶠ q, New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ g q
  have hterm (q : D.QuatAdelic ⧸ K) :
      New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ (D.scalarAdelic z * g) q =
        (χ z : ℂ)⁻¹ * (New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ g q) := by
    have h := traceFormulaAux_testWeight_mul_eq D K χ hχ_K 1 1 K.one_mem K.one_mem z g q
    simp only [one_mul, mul_one, one_smul] at h; rw [h]; ring
  simp_rw [hterm]
  exact traceFormulaAux_finsum_mul_cosetFn D a _ _

private lemma quatCentralTestFn_eq_sum_support (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (χ : (New.𝔸f F)ˣ →* ℂˣ) (a : MonoidAlgebra ℂ D.QuatAdelic) (x : D.QuatAdelic) :
    quatCentralTestFn D K χ a x =
      ∑ g ∈ a.coeff.support, a.coeff g * traceFormulaAux_testWeight D K χ x (QuotientGroup.mk g) := by
  classical
  have hcoset (q : D.QuatAdelic ⧸ K) : New.Variety.cosetFn K a q =
      ∑ g ∈ a.coeff.support, if (g : D.QuatAdelic ⧸ K) = q then a.coeff g else 0 := by
    simp [New.Variety.cosetFn, New.Variety.asAlgebraHom_eq_sum_support, Finsupp.single_apply]
  let s : Finset (D.QuatAdelic ⧸ K) := a.coeff.support.image QuotientGroup.mk
  change ∑ᶠ q, New.Variety.cosetFn K a q * traceFormulaAux_testWeight D K χ x q = _
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun q hq ↦ by
    by_contra hnot
    have h0 : New.Variety.cosetFn K a q = 0 := by
      rw [hcoset]; refine Finset.sum_eq_zero fun g hg ↦ ?_
      split_ifs with heq
      · exact absurd (Finset.mem_image.mpr ⟨g, hg, heq⟩) hnot
      · rfl
    exact hq (by simp [h0]))]
  simp_rw [hcoset, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [Finset.sum_ite_eq s (QuotientGroup.mk g)]
  split_ifs with hmem
  · rfl
  · exact absurd (Finset.mem_image_of_mem _ hg) hmem

/-- **General twisted trace formula on `DefiniteQuatFormsChar`**: for totally definite `D`, open
compact `K ≤ D.adelicOrderUnits 𝒪`, compatible character `χ`, automorphism `(τ, τ_D)`, weight
intertwiner `s`, and group-ring operator `a`, expresses `Tr(T | V(K, χ))` over the class set. -/
theorem trace_definiteQuatFormsChar_eq_classSum [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (k : ℕ) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_prin : ∀ a : Fˣ, (χ (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))
    (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (τ : D.QuatAdelic ≃* D.QuatAdelic) (hτ_K : ∀ g ∈ K, τ g ∈ K)
    (hτ_K_inv : ∀ g ∈ K, τ.symm g ∈ K) (τ_D : D.Carrierˣ →* D.Carrierˣ)
    (hτ_D_bij : Function.Bijective τ_D)
    (hτ_diag : ∀ γ : D.Carrierˣ, τ (D.diagEmb γ) = D.diagEmb (τ_D γ))
    (hτ_scalar : ∀ z : (New.𝔸f F)ˣ,
      ∃ z' : (New.𝔸f F)ˣ, τ (D.scalarAdelic z) = D.scalarAdelic z' ∧ χ z' = χ z)
    (s : Module.End ℂ (QuatWeightSpace F (QuatWeight.parallel k)))
    (hs_intertwine : ∀ γ : D.Carrierˣ,
      s.comp (D.weightRep (QuatWeight.parallel k) γ) =
        (D.weightRep (QuatWeight.parallel k) (τ_D γ)).comp s)
    (a : MonoidAlgebra ℂ D.QuatAdelic)
    (T : Module.End ℂ (DefiniteQuatFormsChar D k K χ))
    (hT : ∀ f : DefiniteQuatFormsChar D k K χ,
      (T f : DefiniteQuatFn D (QuatWeight.parallel k)) =
        (New.rightRegular ℂ D.QuatAdelic
          (QuatWeightSpace F (QuatWeight.parallel k))).asAlgebraHom a
          (fun g ↦ s (f.1 (τ.symm g)))) :
    let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
    LinearMap.trace ℂ (DefiniteQuatFormsChar D k K χ) T =
      ∑ᶠ c : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
        ((quatCenterSubgroup D).relIndex
          ((ConjAct.toConjAct c.out • ZK).comap D.diagEmb) : ℂ)⁻¹ *
          ∑ᶠ q : D.Carrierˣ ⧸ quatCenterSubgroup D,
            quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb q.out * τ c.out) *
              LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
                (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) := by
  classical
  dsimp only
  rw [traceFormulaAux_trace_eq_sum_eval_J D hD 𝒪 K hK_open hK_le k χ hχ_prin hχ_K T]
  refine finsum_congr fun c ↦ congrArg _ ?_
  let S := traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le
  have hW_eq : traceFormulaAux_eval D K k χ c ∘ₗ T ∘ₗ
        traceFormulaAux_J D hD 𝒪 K hK_open hK_le k χ hχ_prin hχ_K c =
      ∑ g ∈ a.coeff.support, ∑ q ∈ S (τ.symm (c.out * g)) c.out,
        (a.coeff g * (χ (traceFormulaAux_zOfZK D K ((τ.symm (c.out * g))⁻¹ * (D.diagEmb q.out * c.out))) : ℂ)) •
          (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, traceFormulaAux_eval, LinearMap.coe_mk, AddHom.coe_mk, hT,
      New.Variety.asAlgebraHom_eq_sum_support, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, New.rightRegular_apply_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    dsimp only [traceFormulaAux_J, traceFormulaAux_quatJfun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_smul]
  have htr_W : LinearMap.trace ℂ _ (traceFormulaAux_eval D K k χ c ∘ₗ T ∘ₗ
        traceFormulaAux_J D hD 𝒪 K hK_open hK_le k χ hχ_prin hχ_K c) =
      ∑ᶠ q : D.Carrierˣ ⧸ quatCenterSubgroup D,
        quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) *
          LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) := by
    rw [hW_eq, map_sum]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    let Tc := a.coeff.support.biUnion fun g ↦ S (τ.symm (c.out * g)) c.out
    have hinv_eq (z : (New.𝔸f F)ˣ) (x g : D.QuatAdelic) :
        ((D.scalarAdelic z)⁻¹ * x)⁻¹ * g = (D.scalarAdelic z⁻¹ * (g⁻¹ * x))⁻¹ := by
      calc ((D.scalarAdelic z)⁻¹ * x)⁻¹ * g
          = x⁻¹ * D.scalarAdelic z * g := by rw [mul_inv_rev, inv_inv]
        _ = x⁻¹ * (g * D.scalarAdelic z) := by rw [mul_assoc, traceFormulaAux_scalarAdelic_comm]
        _ = (D.scalarAdelic z⁻¹ * (g⁻¹ * x))⁻¹ := by
              rw [mul_inv_rev, mul_inv_rev, inv_inv, map_inv, inv_inv, mul_assoc]
    have hq_iff (g : D.QuatAdelic) (q : D.Carrierˣ ⧸ quatCenterSubgroup D) :
        q ∈ S (τ.symm (c.out * g)) c.out ↔
          ∃ z : (New.𝔸f F)ˣ, (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ *
            (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out)) : D.QuatAdelic ⧸ K) =
            QuotientGroup.mk g := by
      have hτ_arg : τ ((τ.symm (c.out * g))⁻¹ * (D.diagEmb q.out * c.out)) =
          g⁻¹ * (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) := by
        rw [map_mul, map_inv, τ.apply_symm_apply, map_mul, hτ_diag, mul_inv_rev]; group
      rw [traceFormulaAux_mem_quatClassCosets,
        ← traceFormulaAux_tau_ZK D K χ τ hτ_K hτ_K_inv hτ_scalar,
        hτ_arg, traceFormulaAux_mem_ZK_iff]
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨z⁻¹, QuotientGroup.eq.mpr ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z⁻¹, ?_⟩⟩
      · rw [hinv_eq, inv_inv]; exact K.inv_mem hz
      · have hk := K.inv_mem (QuotientGroup.eq.mp hz)
        rwa [hinv_eq, inv_inv] at hk
    rw [finsum_eq_sum_of_support_subset _ (s := Tc) (fun q hq ↦ by
      by_contra hnot
      have h0 : quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) = 0 := by
        rw [quatCentralTestFn_eq_sum_support]
        refine Finset.sum_eq_zero fun g hg ↦ ?_
        have hn : ¬ ∃ z : (New.𝔸f F)ˣ, (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ *
            (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out)) : D.QuatAdelic ⧸ K) =
            QuotientGroup.mk g := fun hex ↦ hnot (Finset.mem_biUnion.mpr ⟨g, hg, (hq_iff g q).mpr hex⟩)
        simp [traceFormulaAux_testWeight, hn]
      exact hq (by simp [h0]))]
    simp_rw [quatCentralTestFn_eq_sum_support, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hterm_ite (q : D.Carrierˣ ⧸ quatCenterSubgroup D) :
        a.coeff g * traceFormulaAux_testWeight D K χ (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) (QuotientGroup.mk g) *
          LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) =
        if q ∈ S (τ.symm (c.out * g)) c.out then
          a.coeff g * (χ (traceFormulaAux_zOfZK D K ((τ.symm (c.out * g))⁻¹ * (D.diagEmb q.out * c.out))) : ℂ) *
            LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) q.out))
        else 0 := by
      split_ifs with hq
      · have hex := (hq_iff g q).mp hq
        have hτ_arg : τ ((τ.symm (c.out * g))⁻¹ * (D.diagEmb q.out * c.out)) =
            g⁻¹ * (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) := by
          rw [map_mul, map_inv, τ.apply_symm_apply, map_mul, hτ_diag, mul_inv_rev]; group
        have htw : traceFormulaAux_testWeight D K χ (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) (QuotientGroup.mk g) =
            (χ (traceFormulaAux_zOfZK D K ((τ.symm (c.out * g))⁻¹ * (D.diagEmb q.out * c.out))) : ℂ) := by
          dsimp only [traceFormulaAux_testWeight]
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hk : D.scalarAdelic hex.choose⁻¹ * (g⁻¹ * (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out)) ∈ K := by
            have hk0 := K.inv_mem (QuotientGroup.eq.mp hex.choose_spec)
            rwa [hinv_eq, inv_inv] at hk0
          have hzk : g⁻¹ * (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) ∈ D.scalarAdelic.range ⊔ K :=
            (traceFormulaAux_mem_ZK_iff D K _).mpr ⟨hex.choose⁻¹, hk⟩
          have hzeq := traceFormulaAux_chi_zOfZK_eq D K χ hχ_K hzk hk
          have hmem_orig : (τ.symm (c.out * g))⁻¹ * (D.diagEmb q.out * c.out) ∈ D.scalarAdelic.range ⊔ K :=
            (traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp hq
          have hτχ := traceFormulaAux_chi_z_of_tau D K χ hχ_K τ hτ_K hτ_K_inv hτ_scalar hmem_orig
          rw [hτ_arg] at hτχ
          rw [← hτχ, hzeq, map_inv, Units.val_inv_eq_inv_val]
        rw [htw]
      · have hn : ¬ ∃ z : (New.𝔸f F)ˣ, (QuotientGroup.mk ((D.scalarAdelic z)⁻¹ *
            (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out)) : D.QuatAdelic ⧸ K) =
            QuotientGroup.mk g := fun hex ↦ hq ((hq_iff g q).mpr hex)
        simp [traceFormulaAux_testWeight, hn]
    simp_rw [hterm_ite, ← Finset.sum_filter]
    have hflt : Tc.filter (fun q ↦ q ∈ S (τ.symm (c.out * g)) c.out) = S (τ.symm (c.out * g)) c.out := by
      ext q; simp only [Tc, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨g, hg, h⟩, h⟩⟩
    rw [hflt]
  rw [htr_W]
  let τ_De : D.Carrierˣ ≃* D.Carrierˣ := MulEquiv.ofBijective τ_D hτ_D_bij
  have hτ_D_center (γ : D.Carrierˣ) : γ ∈ quatCenterSubgroup D ↔ τ_D γ ∈ quatCenterSubgroup D := by
    refine ⟨fun ⟨a, ha⟩ ↦ traceFormulaAux_mem_quatCenter_of_mem_center D (Subgroup.mem_center_iff.mpr fun δ ↦ ?_),
      fun h ↦ traceFormulaAux_mem_quatCenter_of_mem_center D (Subgroup.mem_center_iff.mpr fun δ ↦ ?_)⟩
    · obtain ⟨δ₀, rfl⟩ := hτ_D_bij.2 δ
      rw [← map_mul, ← map_mul, ← ha]
      congr 1; exact Units.ext (Algebra.commutes a.val δ₀.val).symm
    · apply hτ_D_bij.1; rw [map_mul, map_mul]
      rcases h with ⟨a, ha⟩
      rw [← ha]; exact Units.ext (Algebra.commutes a.val (τ_D δ).val).symm
  let eqv : (D.Carrierˣ ⧸ quatCenterSubgroup D) ≃ (D.Carrierˣ ⧸ quatCenterSubgroup D) :=
    { toFun := Quotient.map' τ_D fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢
        have h := (hτ_D_center (x⁻¹ * y)).mp hxy
        rwa [map_mul, map_inv] at h
      invFun := Quotient.map' τ_De.symm fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢
        have h := (hτ_D_center (τ_De.symm (x⁻¹ * y))).mpr (by simpa [τ_De] using hxy)
        simpa [τ_De, map_mul, map_inv] using h
      left_inv := fun q ↦ Quotient.inductionOn' q fun γ ↦ QuotientGroup.eq.mpr (by
        change (τ_De.symm (τ_De γ))⁻¹ * γ ∈ quatCenterSubgroup D; simp)
      right_inv := fun q ↦ Quotient.inductionOn' q fun γ ↦ QuotientGroup.eq.mpr (by
        change (τ_De (τ_De.symm γ))⁻¹ * γ ∈ quatCenterSubgroup D; simp) }
  have hreidx (q : D.Carrierˣ ⧸ quatCenterSubgroup D) :
      quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) *
        LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) =
      quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb (eqv q).out * τ c.out) *
        LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) (eqv q).out)) := by
    have htr_comm : LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) q.out)) =
        LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) (τ_D q.out))) := by
      rw [hs_intertwine q.out]; exact LinearMap.trace_comp_comm' _ _
    have hdiff : (eqv q).out⁻¹ * τ_D q.out ∈ quatCenterSubgroup D :=
      QuotientGroup.eq.mp ((Quotient.out_eq (eqv q)).trans (congrArg eqv (Quotient.out_eq q).symm))
    obtain ⟨a_F, ha_F⟩ := hdiff
    have hτq : τ_D q.out = (eqv q).out * Units.map (algebraMap F D.Carrier).toMonoidHom a_F :=
      eq_mul_of_inv_mul_eq (by rw [ha_F])
    have htf : quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out) =
        (χ (New.principalIdele a_F) : ℂ)⁻¹ *
          quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb (eqv q).out * τ c.out) := by
      have harg_sc : c.out⁻¹ * D.diagEmb (τ_D q.out) * τ c.out =
          D.scalarAdelic (New.principalIdele a_F) * (c.out⁻¹ * D.diagEmb (eqv q).out * τ c.out) := by
        rw [hτq, map_mul, traceFormulaAux_diagEmb_scalar_eq]
        calc c.out⁻¹ * (D.diagEmb (eqv q).out * D.scalarAdelic (New.principalIdele a_F)) * τ c.out
            = c.out⁻¹ * (D.scalarAdelic (New.principalIdele a_F) * D.diagEmb (eqv q).out) * τ c.out := by
                rw [traceFormulaAux_scalarAdelic_comm D (New.principalIdele a_F) (D.diagEmb (eqv q).out)]
          _ = (D.scalarAdelic (New.principalIdele a_F) * c.out⁻¹) * D.diagEmb (eqv q).out * τ c.out := by
                rw [← mul_assoc, traceFormulaAux_scalarAdelic_comm D (New.principalIdele a_F)]
          _ = _ := by rw [mul_assoc (D.scalarAdelic (New.principalIdele a_F)), mul_assoc]
      rw [harg_sc, quatCentralTestFn_scalar_mul D K χ hχ_K]
    have htr_scal : LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) (τ_D q.out))) =
        (χ (New.principalIdele a_F) : ℂ) *
          LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) (eqv q).out)) := by
      have hcomp1 (L : Module.End ℂ (QuatWeightSpace F (QuatWeight.parallel k))) :
          L ∘ₗ (1 : Module.End ℂ _) = L := LinearMap.ext fun _ ↦ rfl
      rw [hτq, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
        weightRep_central_scalar, LinearMap.comp_smul, hcomp1, map_smul, smul_eq_mul, hχ_prin]
    have hmul_cancel (x y z : ℂ) (hx : x ≠ 0) : (x⁻¹ * y) * (x * z) = y * z := by
      rw [mul_assoc, mul_left_comm y x z, ← mul_assoc x⁻¹ x, inv_mul_cancel₀ hx, one_mul]
    rw [htr_comm, htf, htr_scal]
    exact hmul_cancel _ _ _ (χ (New.principalIdele a_F)).ne_zero
  exact (finsum_congr hreidx).trans (finsum_comp_equiv eqv (f := fun q ↦
    quatCentralTestFn D K χ a (c.out⁻¹ * D.diagEmb q.out * τ c.out) *
      LinearMap.trace ℂ _ (s.comp (D.weightRep (QuatWeight.parallel k) q.out))))

end TraceFormula

end Lib.HilbertGalois.BaseChange
