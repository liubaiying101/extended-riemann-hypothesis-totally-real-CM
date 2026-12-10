module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
public import Lib.HilbertGalois.Quaternion.QuatPadicDefs
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP02
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP03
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
section SymWronskian
variable {K : Type*} [Field K] [CharZero K]

lemma symMatrix_mul_adj_coeff (m : ℕ) (i₁ j₁ : Fin (m + 1)) (a b a' b' : Fin 2) :
    ∃ (cP2 : Fin (m + 3) → Fin (m + 3) → K)
      (c0 : Fin (m + 1) → Fin (m + 1) → K)
      (cM2 : Fin (m - 1) → Fin (m - 1) → K),
      ∀ g : GL (Fin 2) K,
        symMatrix m g.val i₁ j₁ * ((g.det : K)⁻¹ * g.val a b * g.val a' b') =
          (g.det : K)⁻¹ * (∑ r : Fin (m + 3), ∑ s : Fin (m + 3), cP2 r s * symMatrix (m + 2) g.val r s) +
          (∑ r : Fin (m + 1), ∑ s : Fin (m + 1), c0 r s * symMatrix m g.val r s) +
          if hm2 : 2 ≤ m then
            (g.det : K) * (∑ r : Fin (m - 1), ∑ s : Fin (m - 1),
              cM2 r s * symMatrix (m - 2) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩)
          else 0 := by
  classical
  obtain ⟨cP, cM, h1⟩ := symMatrix_mul_X_coeff (K := K) m i₁ j₁ a b
  let stepP (r s : Fin (m + 2)) := symMatrix_mul_X_coeff (K := K) (m + 1) r s a' b'
  let stepM (r s : Fin m) := symMatrix_mul_X_coeff (K := K) (m - 1) ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ a' b'
  let cP2 (u v : Fin (m + 3)) : K :=
    ∑ r : Fin (m + 2), ∑ s : Fin (m + 2), cP r s * (stepP r s).choose u v
  let c0 (u v : Fin (m + 1)) : K :=
    (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), cP r s * (stepP r s).choose_spec.choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) +
    if hm : 1 ≤ m then
      ∑ r : Fin m, ∑ s : Fin m, cM r s * (stepM r s).choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
    else 0
  let cM2 (u v : Fin (m - 1)) : K :=
    if hm : 2 ≤ m then
      ∑ r : Fin m, ∑ s : Fin m, cM r s * (stepM r s).choose_spec.choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
    else 0
  refine ⟨cP2, c0, cM2, fun g ↦ ?_⟩
  have h1g := congrArg (· * g.val a' b') (h1 g.val)
  have hd_ne : (g.det : K) ≠ 0 := g.det.ne_zero
  have h1g' : symMatrix m g.val i₁ j₁ * ((g.det : K)⁻¹ * g.val a b * g.val a' b') =
      (g.det : K)⁻¹ * (symMatrix m g.val i₁ j₁ * g.val a b * g.val a' b') := by ring
  rw [h1g', h1g, add_mul]
  have hswap4 (α β : Type) [Fintype α] [Fintype β] (F : α → α → β → β → K) :
      (∑ r : α, ∑ s : α, ∑ u : β, ∑ v : β, F r s u v) =
        ∑ u : β, ∑ v : β, ∑ r : α, ∑ s : α, F r s u v := by
    calc (∑ r : α, ∑ s : α, ∑ u : β, ∑ v : β, F r s u v)
        = ∑ r : α, ∑ u : β, ∑ s : α, ∑ v : β, F r s u v :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : β, ∑ r : α, ∑ s : α, ∑ v : β, F r s u v := Finset.sum_comm
      _ = ∑ u : β, ∑ r : α, ∑ v : β, ∑ s : α, F r s u v :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : β, ∑ v : β, ∑ r : α, ∑ s : α, F r s u v :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hstepP (r s : Fin (m + 2)) :
      symMatrix (m + 1) g.val r s * g.val a' b' =
        (∑ u : Fin (m + 3), ∑ v : Fin (m + 3), (stepP r s).choose u v * symMatrix (m + 2) g.val u v) +
        (g.det : K) * ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
          (stepP r s).choose_spec.choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ * symMatrix m g.val u v := by
    have h := (stepP r s).choose_spec.choose_spec g.val
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (Nat.le_add_left 1 m) h')] at h
    rw [h]
    congr 1
  have hP_exp :
      (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), cP r s * symMatrix (m + 1) g.val r s) * g.val a' b' =
        (∑ u : Fin (m + 3), ∑ v : Fin (m + 3), cP2 u v * symMatrix (m + 2) g.val u v) +
        (g.det : K) * (∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
          (∑ r : Fin (m + 2), ∑ s : Fin (m + 2),
            cP r s * (stepP r s).choose_spec.choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) *
            symMatrix m g.val u v) := by
    calc (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), cP r s * symMatrix (m + 1) g.val r s) * g.val a' b'
        = ∑ r : Fin (m + 2), ∑ s : Fin (m + 2), cP r s * (symMatrix (m + 1) g.val r s * g.val a' b') := by
          simp_rw [Finset.sum_mul, mul_assoc]
      _ = (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), ∑ u : Fin (m + 3), ∑ v : Fin (m + 3),
              cP r s * ((stepP r s).choose u v * symMatrix (m + 2) g.val u v)) +
          ∑ r : Fin (m + 2), ∑ s : Fin (m + 2), ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
              cP r s * ((g.det : K) * ((stepP r s).choose_spec.choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ * symMatrix m g.val u v)) := by
          simp_rw [hstepP, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by
          congr 1
          · refine (hswap4 (Fin (m + 2)) (Fin (m + 3)) _).trans ?_
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            simp only [cP2, Finset.sum_mul, mul_assoc]
          · refine (hswap4 (Fin (m + 2)) (Fin (m + 1)) _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              ring
  by_cases hm1 : 1 ≤ m
  · have hM_exp :
        (g.val.det * ∑ r : Fin m, ∑ s : Fin m,
            cM r s * symMatrix (m - 1) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩) * g.val a' b' =
          (g.det : K) * (∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
            (∑ r : Fin m, ∑ s : Fin m,
              cM r s * (stepM r s).choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) *
              symMatrix m g.val u v) +
          if hm2 : 2 ≤ m then
            (g.det : K) ^ 2 * (∑ u : Fin (m - 1), ∑ v : Fin (m - 1),
              cM2 u v * symMatrix (m - 2) g.val ⟨u.1, by omega⟩ ⟨v.1, by omega⟩)
          else 0 := by
      have hidx (f : Fin (m - 1 + 2) → Fin (m - 1 + 2) → K) :
          (∑ u : Fin (m - 1 + 2), ∑ v : Fin (m - 1 + 2), f u v) =
            ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), f ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ :=
        Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun u ↦
          Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun v ↦ rfl
      by_cases hm2 : 2 ≤ m
      · simp only [hm2, ↓reduceDIte]
        have hm1' : 1 ≤ m - 1 := by omega
        have hstepM (r s : Fin m) :
            symMatrix (m - 1) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ * g.val a' b' =
              (∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
                (stepM r s).choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ * symMatrix m g.val u v) +
              (g.det : K) * ∑ u : Fin (m - 1), ∑ v : Fin (m - 1),
                (stepM r s).choose_spec.choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ *
                  symMatrix (m - 2) g.val ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ := by
          have h := (stepM r s).choose_spec.choose_spec g.val
          rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hm1' h')] at h
          rw [h]; congr 1
          rw [hidx]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [symMatrix_cast (show m - 1 + 1 = m by omega)]
        calc (g.val.det * ∑ r : Fin m, ∑ s : Fin m,
                cM r s * symMatrix (m - 1) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩) * g.val a' b'
            = (g.det : K) * ∑ r : Fin m, ∑ s : Fin m,
                cM r s * (symMatrix (m - 1) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ * g.val a' b') := by
              rw [mul_assoc]; congr 1; simp_rw [Finset.sum_mul, mul_assoc]
          _ = (g.det : K) * ((∑ r : Fin m, ∑ s : Fin m, ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
                  cM r s * ((stepM r s).choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ * symMatrix m g.val u v)) +
                ∑ r : Fin m, ∑ s : Fin m, ∑ u : Fin (m - 1), ∑ v : Fin (m - 1),
                  cM r s * ((g.det : K) * ((stepM r s).choose_spec.choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ *
                    symMatrix (m - 2) g.val ⟨u.1, by omega⟩ ⟨v.1, by omega⟩))) := by
              congr 1; simp_rw [hstepM, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          _ = _ := by
              rw [mul_add]; congr 1
              · congr 1
                refine (hswap4 (Fin m) (Fin (m + 1)) _).trans ?_
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
                simp only [Finset.sum_mul, mul_assoc]
              · simp only [cM2, hm2, ↓reduceDIte]
                rw [pow_two, mul_assoc]; congr 1
                refine (hswap4 (Fin m) (Fin (m - 1)) _).trans ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun v _ ↦ ?_
                  simp only [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
                  ring
      · simp only [hm2, ↓reduceDIte, add_zero]
        have hm1' : ¬ (1 ≤ m - 1) := by omega
        have hstepM (r s : Fin m) :
            symMatrix (m - 1) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ * g.val a' b' =
              ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
                (stepM r s).choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ * symMatrix m g.val u v := by
          have h := (stepM r s).choose_spec.choose_spec g.val
          rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hm1'), add_zero] at h
          rw [h, hidx]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            rw [symMatrix_cast (show m - 1 + 1 = m by omega)]
        calc (g.val.det * ∑ r : Fin m, ∑ s : Fin m,
                cM r s * symMatrix (m - 1) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩) * g.val a' b'
            = (g.det : K) * ∑ r : Fin m, ∑ s : Fin m,
                cM r s * (symMatrix (m - 1) g.val ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ * g.val a' b') := by
              rw [mul_assoc]; congr 1; simp_rw [Finset.sum_mul, mul_assoc]
          _ = (g.det : K) * ∑ r : Fin m, ∑ s : Fin m, ∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
                cM r s * ((stepM r s).choose ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ * symMatrix m g.val u v) := by
              congr 1; simp_rw [hstepM, Finset.mul_sum]
          _ = _ := by
              congr 1
              refine (hswap4 (Fin m) (Fin (m + 1)) _).trans ?_
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              simp only [Finset.sum_mul, mul_assoc]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), hP_exp, hM_exp]
    have hdg : (g.det : K)⁻¹ * (g.det : K) = 1 := inv_mul_cancel₀ hd_ne
    by_cases hm2 : 2 ≤ m
    · simp only [hm2, ↓reduceDIte]
      dsimp [c0]; simp only [hm1, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
      rw [mul_add, mul_add, mul_add]
      have hg2 : (g.det : K)⁻¹ * ((g.det : K) ^ 2 *
          (∑ u : Fin (m - 1), ∑ v : Fin (m - 1), cM2 u v * symMatrix (m - 2) g.val ⟨u.1, by omega⟩ ⟨v.1, by omega⟩)) =
          (g.det : K) * ∑ u : Fin (m - 1), ∑ v : Fin (m - 1), cM2 u v * symMatrix (m - 2) g.val ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ := by
        rw [pow_two, ← mul_assoc, ← mul_assoc, hdg, one_mul]
      rw [hg2]
      simp only [← mul_assoc (g.det : K)⁻¹, hdg, one_mul]
      ring
    · simp only [hm2, ↓reduceDIte, add_zero]
      dsimp [c0]; simp only [hm1, ↓reduceDIte, add_mul, Finset.sum_add_distrib]
      rw [mul_add, mul_add]
      simp only [← mul_assoc (g.det : K)⁻¹, hdg, one_mul]
      ring
  · have hm2 : ¬ (2 ≤ m) := by omega
    simp only [hm1, ↓reduceIte, hm2, add_zero, zero_mul, hP_exp]
    dsimp [c0]; simp only [hm1, ↓reduceDIte, add_zero]
    rw [mul_add, ← mul_assoc (g.det : K)⁻¹, inv_mul_cancel₀ hd_ne, one_mul]

end SymWronskian

end WeightMatrixHelpers

section UniformClosure

open scoped Pointwise

omit [IsTotallyReal F] in
lemma quat_diagEmb_center_comm' (D : QuatAlg F) {γ : D.Carrierˣ}
    (hγ : γ ∈ D.centerUnits) (g : D.QuatAdelic) :
    g * D.diagEmb γ = D.diagEmb γ * g := by
  obtain ⟨a, rfl⟩ := hγ
  apply Units.ext
  have hcoe : (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
      algebraMap (New.𝔸f F) D.AdelicRing (algebraMap F (New.𝔸f F) a.val) := by
    ext <;> simp [QuatAlg.diagEmb, QuatAlg.centerUnitsHom, quatMap]
  change g.val * (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) =
    (D.diagEmb (D.centerUnitsHom a) : D.AdelicRing) * g.val
  rw [hcoe, Algebra.commutes]

omit [IsTotallyReal F] in
lemma quat_mem_cosetStab_iff' (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (c : D.QuatAdelic) (γ : D.Carrierˣ) :
    γ ∈ D.cosetStab K c ↔ c⁻¹ * D.diagEmb γ * c ∈ K := by
  constructor
  · rintro ⟨u, hu, heq⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at heq
    have hu' : c⁻¹ * D.diagEmb γ * c = u := by rw [← heq]; group
    rwa [hu']
  · intro hmem
    exact ⟨c⁻¹ * D.diagEmb γ * c, hmem, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩

def transporterSet (D : QuatAlg F) (K' : Subgroup D.QuatAdelic) (c g : D.QuatAdelic) :
    Set (D.Carrierˣ ⧸ D.centerUnitsIn K') :=
  { q | c⁻¹ * D.diagEmb q.out * g ∈ K' }

omit [IsTotallyReal F] in
lemma mem_transporterSet_iff_of_mk (D : QuatAlg F) (K' : Subgroup D.QuatAdelic)
    (c g : D.QuatAdelic) (γ : D.Carrierˣ) :
    QuotientGroup.mk γ ∈ transporterSet D K' c g ↔ c⁻¹ * D.diagEmb γ * g ∈ K' := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (D.centerUnitsIn K') γ
  have hzK : D.diagEmb z.1 ∈ K' := z.2.2
  have hcomm : g * D.diagEmb z.1 = D.diagEmb z.1 * g := quat_diagEmb_center_comm' D z.2.1 g
  have heq : c⁻¹ * D.diagEmb (QuotientGroup.mk (s := D.centerUnitsIn K') γ).out * g =
      (c⁻¹ * D.diagEmb γ * g) * D.diagEmb z.1 := by
    rw [hz, map_mul]; simp only [mul_assoc]; rw [← hcomm]
  change c⁻¹ * D.diagEmb (QuotientGroup.mk (s := D.centerUnitsIn K') γ).out * g ∈ K' ↔ _
  rw [heq]
  exact K'.mul_mem_cancel_right hzK

lemma finite_transporterSet (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K' : Subgroup D.QuatAdelic) (hopen : IsOpen (K' : Set D.QuatAdelic))
    (hcpt : IsCompact (K' : Set D.QuatAdelic)) (c g : D.QuatAdelic) :
    (transporterSet D K' c g).Finite := by
  by_cases hne : (transporterSet D K' c g).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have : Finite (D.cosetStab K' c ⧸ (D.centerUnitsIn K').subgroupOf (D.cosetStab K' c)) :=
      finite_cosetStab_quot D hdef K' hopen hcpt c
    let Z' := D.centerUnitsIn K'
    let f : transporterSet D K' c g →
        D.cosetStab K' c ⧸ Z'.subgroupOf (D.cosetStab K' c) := fun q ↦
      have hmem : q.1.out * q₀.out⁻¹ ∈ D.cosetStab K' c := by
        rw [quat_mem_cosetStab_iff', map_mul, map_inv]
        have h1 : c⁻¹ * D.diagEmb q.1.out * g ∈ K' := q.2
        have h2 : c⁻¹ * D.diagEmb q₀.out * g ∈ K' := hq₀
        have heq : c⁻¹ * (D.diagEmb q.1.out * (D.diagEmb q₀.out)⁻¹) * c =
            (c⁻¹ * D.diagEmb q.1.out * g) * (c⁻¹ * D.diagEmb q₀.out * g)⁻¹ := by group
        rw [heq]; exact K'.mul_mem h1 (K'.inv_mem h2)
      QuotientGroup.mk ⟨q.1.out * q₀.out⁻¹, hmem⟩
    have hinj : Function.Injective f := fun q₁ q₂ h ↦ by
      have h' := QuotientGroup.eq.mp h
      rw [Subgroup.mem_subgroupOf] at h'
      change (q₁.1.out * q₀.out⁻¹)⁻¹ * (q₂.1.out * q₀.out⁻¹) ∈ Z' at h'
      have hcomm : q₁.1.out⁻¹ * q₂.1.out = q₀.out⁻¹ * ((q₁.1.out * q₀.out⁻¹)⁻¹ * (q₂.1.out * q₀.out⁻¹)) * q₀.out := by group
      have h12 : q₁.1.out⁻¹ * q₂.1.out ∈ Z' := by
        rw [hcomm]; exact (D.instNormal_centerUnitsIn K').conj_mem _ h' q₀.out⁻¹
      exact Subtype.ext (by
        rw [← QuotientGroup.out_eq' q₁.1, ← QuotientGroup.out_eq' q₂.1]
        exact QuotientGroup.eq.mpr h12)
    exact @Set.toFinite _ (transporterSet D K' c g) (Finite.of_injective f hinj)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

noncomputable def transporterFinset (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K' : Subgroup D.QuatAdelic) (hopen : IsOpen (K' : Set D.QuatAdelic))
    (hcpt : IsCompact (K' : Set D.QuatAdelic)) (c g : D.QuatAdelic) :
    Finset (D.Carrierˣ ⧸ D.centerUnitsIn K') :=
  (finite_transporterSet D hdef K' hopen hcpt c g).toFinset

lemma mem_transporterFinset_iff (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K' : Subgroup D.QuatAdelic) (hopen : IsOpen (K' : Set D.QuatAdelic))
    (hcpt : IsCompact (K' : Set D.QuatAdelic)) (c g : D.QuatAdelic)
    (q : D.Carrierˣ ⧸ D.centerUnitsIn K') :
    q ∈ transporterFinset D hdef K' hopen hcpt c g ↔ c⁻¹ * D.diagEmb q.out * g ∈ K' :=
  Set.Finite.mem_toFinset _

open scoped Classical in
lemma card_transporterFinset (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    (K' : Subgroup D.QuatAdelic) (hopen : IsOpen (K' : Set D.QuatAdelic))
    (hcpt : IsCompact (K' : Set D.QuatAdelic)) (c g : D.QuatAdelic) :
    (transporterFinset D hdef K' hopen hcpt c g).card =
      if Quotient.mk (quatDoubleCosetSetoid D K') g = Quotient.mk (quatDoubleCosetSetoid D K') c
      then D.stabProjCard K' c else 0 := by
  classical
  split_ifs with hcl
  · obtain ⟨γ₀, u₀, hg⟩ := Quotient.exact hcl
    let Z' := D.centerUnitsIn K'
    have hstab_fin : Finite (D.cosetStab K' c ⧸ Z'.subgroupOf (D.cosetStab K' c)) :=
      finite_cosetStab_quot D hdef K' hopen hcpt c
    let _ : Fintype (D.cosetStab K' c ⧸ Z'.subgroupOf (D.cosetStab K' c)) := Fintype.ofFinite _
    rw [QuatAlg.stabProjCard, ← Fintype.card_eq_nat_card]
    refine Finset.card_bij (fun q _ ↦ QuotientGroup.mk ⟨q.out * γ₀⁻¹, by
        rw [quat_mem_cosetStab_iff', map_mul, map_inv]
        have hq : c⁻¹ * D.diagEmb q.out * g ∈ K' := (mem_transporterFinset_iff D hdef K' hopen hcpt c g q).mp (by assumption)
        have heq : c⁻¹ * (D.diagEmb q.out * (D.diagEmb γ₀)⁻¹) * c =
            (c⁻¹ * D.diagEmb q.out * g) * u₀.1 := by rw [hg]; group
        rw [heq]; exact K'.mul_mem hq u₀.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ _ q₂ _ h ↦ by
        have h' := QuotientGroup.eq.mp h
        rw [Subgroup.mem_subgroupOf] at h'
        change (q₁.out * γ₀⁻¹)⁻¹ * (q₂.out * γ₀⁻¹) ∈ Z' at h'
        have h12 : q₁.out⁻¹ * q₂.out ∈ Z' := by
          have heq : q₁.out⁻¹ * q₂.out = γ₀⁻¹ * ((q₁.out * γ₀⁻¹)⁻¹ * (q₂.out * γ₀⁻¹)) * γ₀ := by group
          rw [heq]; exact (D.instNormal_centerUnitsIn K').conj_mem _ h' γ₀⁻¹
        rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
        exact QuotientGroup.eq.mpr h12)
      (fun y _ ↦ by
        refine ⟨QuotientGroup.mk (y.out.1 * γ₀), ?_, ?_⟩
        · refine (mem_transporterFinset_iff D hdef K' hopen hcpt c g _).mpr ?_
          refine (mem_transporterSet_iff_of_mk D K' c g (y.out.1 * γ₀)).mpr ?_
          rw [map_mul]
          have hyK : c⁻¹ * D.diagEmb y.out.1 * c ∈ K' := (quat_mem_cosetStab_iff' D K' c y.out.1).mp y.out.2
          have heq : c⁻¹ * (D.diagEmb y.out.1 * D.diagEmb γ₀) * g =
              (c⁻¹ * D.diagEmb y.out.1 * c) * (u₀.1)⁻¹ := by
            calc c⁻¹ * (D.diagEmb y.out.1 * D.diagEmb γ₀) * g
                = (c⁻¹ * D.diagEmb y.out.1 * c) * (c⁻¹ * D.diagEmb γ₀ * g) := by group
              _ = (c⁻¹ * D.diagEmb y.out.1 * c) * (u₀.1)⁻¹ := by congr 1; rw [hg]; group
          rw [heq]; exact K'.mul_mem hyK (K'.inv_mem u₀.2)
        · obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z' (y.out.1 * γ₀)
          have hmk_eq : ((QuotientGroup.mk (y.out.1 * γ₀) : D.Carrierˣ ⧸ Z').out * γ₀⁻¹) =
              y.out.1 * (γ₀ * z.1 * γ₀⁻¹) := by rw [hz]; group
          conv_rhs => rw [← QuotientGroup.out_eq' y]
          apply QuotientGroup.eq.mpr; rw [Subgroup.mem_subgroupOf]
          change (Quotient.out (QuotientGroup.mk (y.out.1 * γ₀) : D.Carrierˣ ⧸ Z') * γ₀⁻¹)⁻¹ * y.out.1 ∈ Z'
          rw [hmk_eq, show (y.out.1 * (γ₀ * z.1 * γ₀⁻¹))⁻¹ * y.out.1 = (γ₀ * z.1⁻¹ * γ₀⁻¹) by group]
          exact (D.instNormal_centerUnitsIn K').conj_mem _ (Z'.inv_mem z.2) γ₀)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rw [mem_transporterFinset_iff] at hq
    exact hcl (Quotient.sound ⟨q.out, ⟨(c⁻¹ * D.diagEmb q.out * g)⁻¹, K'.inv_mem hq⟩, by group⟩)

def quatWeightIdxEquiv (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (w : QuatWeight F) :
    QuatWeightIdx F w ≃
      (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) × (∀ τ : { τ : InfinitePlace F // τ ∉ T }, Fin (w.k τ.1 - 2 + 1)) :=
  Equiv.piEquivPiSubtypeProd (· ∈ T) fun τ ↦ Fin (w.k τ - 2 + 1)

def quatPadicWeightMatrixOn {ι : Type*} [Fintype ι] (ℓ : ℕ) [New.ThePrime ℓ]
    (place : ι → InfinitePlace F) (w : QuatWeight F)
    (M : ι → GL (Fin 2) (PadicAlgCl ℓ)) :
    Matrix (∀ i : ι, Fin (w.k (place i) - 2 + 1)) (∀ i : ι, Fin (w.k (place i) - 2 + 1)) (PadicAlgCl ℓ) :=
  fun idx idx' ↦
    (∏ i : ι, ((M i).det.val) ^ w.detPow (place i)) *
      ∏ i : ι, symMatrix (w.k (place i) - 2) (M i).val (idx i) (idx' i)

omit [IsTotallyReal F] [NumberField F] in
lemma quatPadicWeightMatrixOn_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ℕ) [New.ThePrime ℓ]
    (place : ι → InfinitePlace F) (w : QuatWeight F)
    (A B : ι → GL (Fin 2) (PadicAlgCl ℓ)) :
    quatPadicWeightMatrixOn ℓ place w (fun i ↦ A i * B i) =
      quatPadicWeightMatrixOn ℓ place w A * quatPadicWeightMatrixOn ℓ place w B := by
  ext idx idx'
  simp only [quatPadicWeightMatrixOn, Matrix.mul_apply, map_mul, Units.val_mul, mul_zpow,
    Finset.prod_mul_distrib, symMatrix_mul]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring

end UniformClosure

end Lib.HilbertGalois.QWC
