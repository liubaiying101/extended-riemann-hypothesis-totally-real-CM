module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormulaAux1
import Lib.HilbertGalois.BaseChange.QuatFiniteDim
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# Class-set trace decomposition on `DefiniteQuatFormsChar`

Defines the class-supported extension operator `traceFormulaAux_J`, point evaluation
`traceFormulaAux_eval`, and proves `traceFormulaAux_trace_eq_sum_eval_J`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TraceFormulaAux2

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def traceFormulaAux_quatJfun (D : QuatAlg F)
    (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (k : ℕ) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (r : D.QuatAdelic) (v : QuatWeightSpace F (QuatWeight.parallel k))
    (g : D.QuatAdelic) : QuatWeightSpace F (QuatWeight.parallel k) :=
  ∑ q ∈ traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le g r,
    (χ (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * r))) : ℂ) •
      D.weightRep (QuatWeight.parallel k) q.out v

lemma traceFormulaAux_quatJfun_mem (D : QuatAlg F)
    (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (k : ℕ) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_prin : ∀ a : Fˣ, (χ (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))
    (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (r : D.QuatAdelic) (v : QuatWeightSpace F (QuatWeight.parallel k)) :
    traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ r v ∈ DefiniteQuatFormsChar D k K χ := by
  let _ : ContinuousMul D.QuatAdelic := traceFormulaAux_continuousMul_quatAdelic D
  let ZK := D.scalarAdelic.range ⊔ K
  have hright (u : D.QuatAdelic) (hu : u ∈ K) (g : D.QuatAdelic) :
      traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ r v (g * u) =
        traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ r v g := by
    have hS_eq : traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le (g * u) r =
        traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le g r := by
      ext q; simp only [traceFormulaAux_mem_quatClassCosets, mul_inv_rev, mul_assoc]
      exact ZK.mul_mem_cancel_left (Subgroup.mem_sup_right (K.inv_mem hu))
    refine Finset.sum_congr hS_eq fun q hq ↦ ?_
    have hx := (traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp hq
    have hzeq : χ (traceFormulaAux_zOfZK D K ((g * u)⁻¹ * (D.diagEmb q.out * r))) =
        χ (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * r))) := by
      refine traceFormulaAux_chi_zOfZK_eq D K χ hχ_K
        ((traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp (hS_eq ▸ hq)) ?_
      rw [mul_inv_rev, mul_assoc u⁻¹, ← mul_assoc (D.scalarAdelic _),
        traceFormulaAux_scalarAdelic_comm D _ u⁻¹, mul_assoc]
      exact K.mul_mem (K.inv_mem hu) (traceFormulaAux_zOfZK_spec D K hx)
    rw [hzeq]
  refine ⟨⟨fun s ↦ ?_, fun γ g ↦ ?_, hright⟩, fun w g ↦ ?_⟩
  · have hs : traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ r v ⁻¹' s =
        ⋃ g ∈ traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ r v ⁻¹' s,
          (fun x : D.QuatAdelic ↦ g⁻¹ * x) ⁻¹' K := by
      ext x; refine ⟨fun hx ↦ Set.mem_biUnion hx (by simp [K.one_mem]), fun hx ↦ ?_⟩
      obtain ⟨g, hg, hgx⟩ := Set.mem_iUnion₂.mp hx
      have hxy : x = g * (g⁻¹ * x) := by group
      have hfx : traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ r v x =
          traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ r v g := by
        rw [hxy]; exact hright _ hgx g
      rwa [Set.mem_preimage, hfx]
    rw [hs]
    exact isOpen_biUnion fun g _ ↦ hK_open.preimage (continuous_const.mul continuous_id)
  · dsimp only [traceFormulaAux_quatJfun]
    have hq_diff (q : D.Carrierˣ ⧸ quatCenterSubgroup D) :
        (γ⁻¹ * q.out)⁻¹ * (γ⁻¹ • q).out ∈ quatCenterSubgroup D :=
      QuotientGroup.eq.mp ((congrArg (fun x : D.Carrierˣ ⧸ quatCenterSubgroup D ↦ γ⁻¹ • x)
        (Quotient.out_eq q)).trans (Quotient.out_eq (γ⁻¹ • q)).symm)
    have harg_eq (q : D.Carrierˣ ⧸ quatCenterSubgroup D) (a : Fˣ)
        (hq_eq : q.out = γ * (γ⁻¹ • q).out * (Units.map (algebraMap F D.Carrier).toMonoidHom a)⁻¹) :
        (D.diagEmb γ * g)⁻¹ * (D.diagEmb q.out * r) =
          g⁻¹ * (D.diagEmb (γ⁻¹ • q).out * r) * (D.scalarAdelic (New.principalIdele a))⁻¹ := by
      rw [hq_eq, map_mul, map_mul, map_inv, traceFormulaAux_diagEmb_scalar_eq]
      calc (D.diagEmb γ * g)⁻¹ *
              (D.diagEmb γ * D.diagEmb (γ⁻¹ • q).out * (D.scalarAdelic (New.principalIdele a))⁻¹ * r)
          = g⁻¹ * ((D.diagEmb γ)⁻¹ * D.diagEmb γ) * D.diagEmb (γ⁻¹ • q).out *
              (D.scalarAdelic (New.principalIdele a))⁻¹ * r := by group
        _ = g⁻¹ * (D.diagEmb (γ⁻¹ • q).out * ((D.scalarAdelic (New.principalIdele a))⁻¹ * r)) := by
              rw [inv_mul_cancel, mul_one]; group
        _ = g⁻¹ * (D.diagEmb (γ⁻¹ • q).out * r) * (D.scalarAdelic (New.principalIdele a))⁻¹ := by
              rw [← map_inv, traceFormulaAux_scalarAdelic_comm D (New.principalIdele a)⁻¹ r, map_inv]; group
    rw [Finset.sum_equiv (MulAction.toPerm γ⁻¹) (fun q ↦ ?_) (fun q hq ↦ ?_)]
    · rw [map_sum]
    · simp only [MulAction.toPerm_apply, traceFormulaAux_mem_quatClassCosets]
      obtain ⟨a, ha⟩ := hq_diff q
      have hq_eq : q.out = γ * (γ⁻¹ • q).out * (Units.map (algebraMap F D.Carrier).toMonoidHom a)⁻¹ :=
        eq_mul_inv_of_mul_eq (by rw [ha]; group)
      have hmem_a : (D.scalarAdelic (New.principalIdele a))⁻¹ ∈ D.scalarAdelic.range ⊔ K :=
        Subgroup.inv_mem _ (Subgroup.mem_sup_left ⟨New.principalIdele a, rfl⟩)
      rw [harg_eq q a hq_eq]
      exact Subgroup.mul_mem_cancel_right (D.scalarAdelic.range ⊔ K) hmem_a
    · rw [MulAction.toPerm_apply]
      obtain ⟨a, ha⟩ := hq_diff q
      have hq_eq : q.out = γ * (γ⁻¹ • q).out * (Units.map (algebraMap F D.Carrier).toMonoidHom a)⁻¹ :=
        eq_mul_inv_of_mul_eq (by rw [ha]; group)
      have harg := harg_eq q a hq_eq
      have hmem := (traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp hq
      have hmem_a : (D.scalarAdelic (New.principalIdele a))⁻¹ ∈ D.scalarAdelic.range ⊔ K :=
        Subgroup.inv_mem _ (Subgroup.mem_sup_left ⟨New.principalIdele a, rfl⟩)
      have hmem' : g⁻¹ * (D.diagEmb (γ⁻¹ • q).out * r) ∈ D.scalarAdelic.range ⊔ K := by
        rwa [harg, Subgroup.mul_mem_cancel_right (D.scalarAdelic.range ⊔ K) hmem_a] at hmem
      have hzeq : χ (traceFormulaAux_zOfZK D K ((D.diagEmb γ * g)⁻¹ * (D.diagEmb q.out * r))) =
          χ (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb (γ⁻¹ • q).out * r)) * New.principalIdele a) := by
        refine traceFormulaAux_chi_zOfZK_eq D K χ hχ_K hmem ?_
        let z₀ := traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb (γ⁻¹ • q).out * r))
        have heq_mul : D.scalarAdelic (z₀ * New.principalIdele a) *
              ((D.diagEmb γ * g)⁻¹ * (D.diagEmb q.out * r)) =
            D.scalarAdelic z₀ * (g⁻¹ * (D.diagEmb (γ⁻¹ • q).out * r)) := by
          rw [harg, map_mul, mul_assoc (D.scalarAdelic z₀),
            traceFormulaAux_scalarAdelic_comm D (New.principalIdele a),
            mul_assoc _ _ (D.scalarAdelic (New.principalIdele a)), inv_mul_cancel, mul_one]
        rw [heq_mul]
        exact traceFormulaAux_zOfZK_spec D K hmem'
      have hρ : D.weightRep (QuatWeight.parallel k) q.out v =
          (χ (New.principalIdele a) : ℂ)⁻¹ •
            D.weightRep (QuatWeight.parallel k) γ
              (D.weightRep (QuatWeight.parallel k) (γ⁻¹ • q).out v) := by
        conv_lhs => rw [hq_eq]
        rw [map_mul, map_mul]
        change (D.weightRep (QuatWeight.parallel k) γ)
            ((D.weightRep (QuatWeight.parallel k) (γ⁻¹ • q).out)
              ((D.weightRep (QuatWeight.parallel k)
                (Units.map (algebraMap F D.Carrier).toMonoidHom a)⁻¹) v)) = _
        have hinv : (Units.map (algebraMap F D.Carrier).toMonoidHom a)⁻¹ =
            Units.map (algebraMap F D.Carrier).toMonoidHom a⁻¹ := (map_inv _ a).symm
        rw [hinv, weightRep_central_scalar, LinearMap.smul_apply, one_apply_eq_self,
          map_smul, map_smul, ← hχ_prin a⁻¹, map_inv, map_inv, Units.val_inv_eq_inv_val]
      rw [hzeq, map_mul, Units.val_mul, hρ, smul_smul, mul_assoc,
        mul_inv_cancel₀ (χ (New.principalIdele a)).ne_zero, mul_one, ← map_smul]
  · have hS_eq : traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le (g * D.scalarAdelic w) r =
        traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le g r := by
      ext q; simp only [traceFormulaAux_mem_quatClassCosets]
      rw [mul_inv_rev, ← map_inv, mul_assoc]
      exact Subgroup.mul_mem_cancel_left (D.scalarAdelic.range ⊔ K)
        (Subgroup.mem_sup_left ⟨w⁻¹, rfl⟩)
    dsimp only [traceFormulaAux_quatJfun]; rw [Finset.smul_sum]
    refine Finset.sum_congr hS_eq fun q hq ↦ ?_
    have hq_lhs : q ∈ traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le (g * D.scalarAdelic w) r := by
      rwa [hS_eq]
    have hx := (traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp hq_lhs
    have hzeq : χ (traceFormulaAux_zOfZK D K ((g * D.scalarAdelic w)⁻¹ * (D.diagEmb q.out * r))) =
        χ w * χ (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * r))) := by
      rw [← map_mul]
      refine traceFormulaAux_chi_zOfZK_eq D K χ hχ_K hx ?_
      rw [map_mul, mul_inv_rev, ← map_inv, traceFormulaAux_scalarAdelic_comm D w (D.scalarAdelic _),
        mul_assoc (D.scalarAdelic _), mul_assoc (D.scalarAdelic w⁻¹),
        ← mul_assoc (D.scalarAdelic w), ← map_mul, mul_inv_cancel, map_one, one_mul]
      exact traceFormulaAux_zOfZK_spec D K ((traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp hq)
    rw [hzeq, Units.val_mul, mul_smul]

def traceFormulaAux_J (D : QuatAlg F) (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder)
    (K : Subgroup D.QuatAdelic) (hK_open : IsOpen (K : Set D.QuatAdelic))
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (k : ℕ) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_prin : ∀ a : Fˣ, (χ (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))
    (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (c : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      ((D.scalarAdelic.range ⊔ K : Subgroup D.QuatAdelic) : Set D.QuatAdelic)) :
    QuatWeightSpace F (QuatWeight.parallel k) →ₗ[ℂ] DefiniteQuatFormsChar D k K χ :=
  { toFun := fun v ↦ ⟨traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ c.out v,
      traceFormulaAux_quatJfun_mem D hD 𝒪 K hK_open hK_le k χ hχ_prin hχ_K c.out v⟩
    map_add' := fun v₁ v₂ ↦ Subtype.ext (funext fun g ↦ by
      dsimp only [traceFormulaAux_quatJfun]
      simp only [map_add, smul_add, Finset.sum_add_distrib]; rfl)
    map_smul' := fun r v ↦ Subtype.ext (funext fun g ↦ by
      dsimp only [traceFormulaAux_quatJfun]
      change ∑ q ∈ traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le g c.out,
          (χ (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * c.out))) : ℂ) •
            D.weightRep (QuatWeight.parallel k) q.out (r • v) =
        r • ∑ q ∈ traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le g c.out,
          (χ (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * c.out))) : ℂ) •
            D.weightRep (QuatWeight.parallel k) q.out v
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, smul_comm]) }

def traceFormulaAux_eval (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (k : ℕ)
    (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (c : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      ((D.scalarAdelic.range ⊔ K : Subgroup D.QuatAdelic) : Set D.QuatAdelic)) :
    DefiniteQuatFormsChar D k K χ →ₗ[ℂ] QuatWeightSpace F (QuatWeight.parallel k) :=
  { toFun := fun f ↦ f.1 c.out, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem traceFormulaAux_trace_eq_sum_eval_J
    (D : QuatAlg F) (hD : D.IsDefiniteQuat) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (k : ℕ) (χ : (New.𝔸f F)ˣ →* ℂˣ)
    (hχ_prin : ∀ a : Fˣ, (χ (New.principalIdele a) : ℂ) = (Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2))
    (hχ_K : ∀ z : (New.𝔸f F)ˣ, D.scalarAdelic z ∈ K → χ z = 1)
    (T : Module.End ℂ (DefiniteQuatFormsChar D k K χ)) :
    let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
    LinearMap.trace ℂ (DefiniteQuatFormsChar D k K χ) T =
      ∑ᶠ c : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
        ((quatCenterSubgroup D).relIndex
          ((ConjAct.toConjAct c.out • ZK).comap D.diagEmb) : ℂ)⁻¹ *
          LinearMap.trace ℂ (QuatWeightSpace F (QuatWeight.parallel k))
            (traceFormulaAux_eval D K k χ c ∘ₗ T ∘ₗ
              traceFormulaAux_J D hD 𝒪 K hK_open hK_le k χ hχ_prin hχ_K c) := by
  classical
  let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
  have ⟨hfinQ, hfinV⟩ := definite_quat_finiteDimensional D hD 𝒪 K hK_open hK_le k χ
  let _ : Fintype (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)) :=
    Fintype.ofFinite _
  let S := traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le
  let Stab (c : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)) :
      Subgroup D.Carrierˣ := (ConjAct.toConjAct c.out • ZK).comap D.diagEmb
  let w (c : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic)) : ℂ :=
    ((quatCenterSubgroup D).relIndex (Stab c) : ℂ)⁻¹
  have hcenter_le (c) : quatCenterSubgroup D ≤ Stab c := by
    rintro _ ⟨a, rfl⟩
    rw [Subgroup.mem_comap, traceFormulaAux_diagEmb_scalar_eq,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv,
      mul_assoc, traceFormulaAux_scalarAdelic_comm D (New.principalIdele a) c.out, ← mul_assoc,
      inv_mul_cancel, one_mul]
    exact Subgroup.mem_sup_left ⟨New.principalIdele a, rfl⟩
  have hS_empty {c} {g : D.QuatAdelic} (h : DoubleCoset.mk D.diagEmb.range ZK g ≠ c) :
      S g c.out = ∅ := Finset.eq_empty_of_forall_notMem fun q hq ↦ h <| by
    have hzk := (traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp hq
    have heq : DoubleCoset.mk D.diagEmb.range ZK c.out =
        DoubleCoset.mk D.diagEmb.range ZK g :=
      (DoubleCoset.eq (H := D.diagEmb.range) (K := ZK) (a := c.out) (b := g)).mpr
        ⟨D.diagEmb q.out, ⟨q.out, rfl⟩, (g⁻¹ * (D.diagEmb q.out * c.out))⁻¹,
          Subgroup.inv_mem _ hzk, by group⟩
    exact heq.symm.trans (DoubleCoset.out_eq' c)
  have hw_card {c} {g : D.QuatAdelic} (h : DoubleCoset.mk D.diagEmb.range ZK g = c) :
      w c * (S g c.out).card = 1 := by
    have hc : DoubleCoset.mk D.diagEmb.range ZK c.out = DoubleCoset.mk D.diagEmb.range ZK g :=
      (DoubleCoset.out_eq' c).trans h.symm
    obtain ⟨_, ⟨γ₀, rfl⟩, zk₀, hzk₀, hg⟩ :=
      (DoubleCoset.eq (H := D.diagEmb.range) (K := ZK)).mp hc
    have hq_iff (q : D.Carrierˣ ⧸ quatCenterSubgroup D) :
        q ∈ S g c.out ↔ (γ₀⁻¹ • q).out ∈ Stab c := by
      have hdiff : (γ₀⁻¹ * q.out)⁻¹ * (γ₀⁻¹ • q).out ∈ quatCenterSubgroup D :=
        QuotientGroup.eq.mp ((congrArg (fun x : D.Carrierˣ ⧸ quatCenterSubgroup D ↦ γ₀⁻¹ • x)
          (Quotient.out_eq q)).trans (Quotient.out_eq (γ₀⁻¹ • q)).symm)
      have hg' : g⁻¹ * (D.diagEmb q.out * c.out) =
          zk₀⁻¹ * (c.out⁻¹ * D.diagEmb (γ₀⁻¹ * q.out) * c.out) := by
        rw [hg, mul_inv_rev, mul_inv_rev, map_mul, map_inv]; group
      rw [traceFormulaAux_mem_quatClassCosets, hg',
        Subgroup.mul_mem_cancel_left (D.scalarAdelic.range ⊔ K) (Subgroup.inv_mem _ hzk₀)]
      have hmem_stab : c.out⁻¹ * D.diagEmb (γ₀⁻¹ * q.out) * c.out ∈ ZK ↔ γ₀⁻¹ * q.out ∈ Stab c := by
        simp only [Stab, Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
          ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
      rw [hmem_stab]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have heq : (γ₀⁻¹ • q).out = (γ₀⁻¹ * q.out) * ((γ₀⁻¹ * q.out)⁻¹ * (γ₀⁻¹ • q).out) := by group
        rw [heq]
        exact (Stab c).mul_mem h1 (hcenter_le c hdiff)
      · have heq : γ₀⁻¹ * q.out = (γ₀⁻¹ • q).out * ((γ₀⁻¹ * q.out)⁻¹ * (γ₀⁻¹ • q).out)⁻¹ := by group
        rw [heq]
        exact (Stab c).mul_mem h2 ((Stab c).inv_mem (hcenter_le c hdiff))
    let e : S g c.out ≃ Stab c ⧸ (quatCenterSubgroup D).subgroupOf (Stab c) :=
      { toFun := fun q ↦ QuotientGroup.mk ⟨(γ₀⁻¹ • q.1).out, (hq_iff q.1).mp q.2⟩
        invFun := fun s ↦ ⟨γ₀ • QuotientGroup.mk s.out.1, (hq_iff _).mpr <| by
          rw [inv_smul_smul]
          have hdiff : s.out.1⁻¹ * (QuotientGroup.mk s.out.1 : D.Carrierˣ ⧸ quatCenterSubgroup D).out ∈
              quatCenterSubgroup D :=
            QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk s.out.1 : _)).symm
          have heq : (QuotientGroup.mk s.out.1 : D.Carrierˣ ⧸ quatCenterSubgroup D).out =
              s.out.1 * (s.out.1⁻¹ * (QuotientGroup.mk s.out.1 : D.Carrierˣ ⧸ quatCenterSubgroup D).out) := by group
          rw [heq]
          exact (Stab c).mul_mem s.out.2 (hcenter_le c hdiff)⟩
        left_inv := fun q ↦ Subtype.ext (by
          dsimp
          have hsub : (Quotient.out (QuotientGroup.mk ⟨(γ₀⁻¹ • q.1).out, (hq_iff q.1).mp q.2⟩ :
              Stab c ⧸ (quatCenterSubgroup D).subgroupOf (Stab c)))⁻¹ *
                ⟨(γ₀⁻¹ • q.1).out, (hq_iff q.1).mp q.2⟩ ∈
              (quatCenterSubgroup D).subgroupOf (Stab c) :=
            QuotientGroup.eq.mp (Quotient.out_eq _)
          have hsub' : (Quotient.out (QuotientGroup.mk ⟨(γ₀⁻¹ • q.1).out, (hq_iff q.1).mp q.2⟩ :
              Stab c ⧸ (quatCenterSubgroup D).subgroupOf (Stab c))).1⁻¹ * (γ₀⁻¹ • q.1).out ∈
              quatCenterSubgroup D := hsub
          have hmk : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk
              ⟨(γ₀⁻¹ • q.1).out, (hq_iff q.1).mp q.2⟩ :
                Stab c ⧸ (quatCenterSubgroup D).subgroupOf (Stab c))).1 :
              D.Carrierˣ ⧸ quatCenterSubgroup D) = γ₀⁻¹ • q.1 :=
            (QuotientGroup.eq.mpr hsub').trans (Quotient.out_eq (γ₀⁻¹ • q.1))
          exact (congrArg (γ₀ • ·) hmk).trans (smul_inv_smul γ₀ q.1))
        right_inv := fun s ↦ by
          conv_rhs => rw [← Quotient.out_eq s]
          refine QuotientGroup.eq.mpr ?_
          change ((γ₀⁻¹ • (γ₀ • QuotientGroup.mk s.out.1)).out)⁻¹ * s.out.1 ∈ quatCenterSubgroup D
          rw [inv_smul_smul]
          exact QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk s.out.1 : _)) }
    have hcard : (S g c.out).card = (quatCenterSubgroup D).relIndex (Stab c) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]; rfl
    have hpos := relIndex_quatCenter_stab_pos D hD 𝒪 K hK_le c.out
    rw [hcard, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]
  let J := traceFormulaAux_J D hD 𝒪 K hK_open hK_le k χ hχ_prin hχ_K
  let eval := traceFormulaAux_eval D K k χ
  have hsum_J (f : DefiniteQuatFormsChar D k K χ) : ∑ c, w c • J c (eval c f) = f := by
    refine Subtype.ext (funext fun g ↦ ?_)
    let cg : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic) (ZK : Set D.QuatAdelic) :=
      DoubleCoset.mk D.diagEmb.range ZK g
    have hterm (q : D.Carrierˣ ⧸ quatCenterSubgroup D) (hq : q ∈ S g cg.out) :
        (χ (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * cg.out))) : ℂ) •
          D.weightRep (QuatWeight.parallel k) q.out (f.1 cg.out) = f.1 g := by
      have hk := traceFormulaAux_zOfZK_spec D K ((traceFormulaAux_mem_quatClassCosets D hD 𝒪 K hK_le).mp hq)
      have hgk : g * (D.scalarAdelic (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * cg.out))) *
          (g⁻¹ * (D.diagEmb q.out * cg.out))) =
          D.diagEmb q.out * cg.out *
            D.scalarAdelic (traceFormulaAux_zOfZK D K (g⁻¹ * (D.diagEmb q.out * cg.out))) := by
        rw [traceFormulaAux_scalarAdelic_comm D _ (g⁻¹ * _), ← mul_assoc _ _ (D.scalarAdelic _),
          ← mul_assoc g g⁻¹, mul_inv_cancel, one_mul]
      rw [← f.2.1.2.2 _ hk g, hgk, f.2.2, f.2.1.2.1]
    have hco : (∑ c, w c • J c (eval c f)).1 g =
        ∑ c, w c • traceFormulaAux_quatJfun D hD 𝒪 K hK_le k χ c.out (f.1 c.out) g := by
      simp [J, traceFormulaAux_J, eval, traceFormulaAux_eval]
    rw [hco, Finset.sum_eq_single (DoubleCoset.mk D.diagEmb.range ZK g)
      (fun c _ hc ↦ by
        dsimp only [traceFormulaAux_quatJfun]
        rw [show traceFormulaAux_quatClassCosets D hD 𝒪 K hK_le g c.out = ∅ from hS_empty hc.symm]
        simp)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    dsimp only [traceFormulaAux_quatJfun]
    rw [Finset.sum_congr rfl fun q hq ↦ hterm q hq, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hw_card rfl, one_smul]
  have hT_decomp : T = ∑ c, w c • (T ∘ₗ J c ∘ₗ eval c) := by
    refine LinearMap.ext fun f ↦ ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, ← T.map_smul]
    rw [← map_sum]
    exact congrArg T (hsum_J f).symm
  dsimp only
  rw [finsum_eq_sum_of_fintype]
  conv_lhs => rw [hT_decomp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [map_smul, smul_eq_mul, LinearMap.trace_comp_comm' (T ∘ₗ J c) (eval c)]; rfl

end TraceFormulaAux2

end Lib.HilbertGalois.BaseChange
