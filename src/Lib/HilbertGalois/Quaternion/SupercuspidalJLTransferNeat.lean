module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAway
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAlign
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocal
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Topology of `divCongruence`, central compatibility, and `-1 ∉ divCongruence`

Provides:
- `isOpen_isCompact_divOrderUnits`, `isOpen_isCompact_divCongruence`, `isOpen_isCompact_indefLevel`,
- `finite_divOrderUnits_quot_divCongruence`,
- `localOrder_trd_nrd_mem_LocInt`, `not_neg_one_mem_divCongruence`,
- `centerUnitsIn_indefLevel_iff`, `def_weightRep_center_eq_one`, `indefCentralCompat_indefLevel`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma isTopologicalRing_localQuat (D : QuatAlg F) (v : New.FinPlace F) :
    let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
    IsTopologicalRing (D.atFinPlace v) := by
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  have htp : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v) D.a) 0
      (algebraMap F (New.LocField v) D.b) : D.atFinPlace v → Fin 4 → New.LocField v) := continuous_induced_dom
  have h0 : Continuous fun x : D.atFinPlace v ↦ x.re := (continuous_apply 0).comp htp
  have h1 : Continuous fun x : D.atFinPlace v ↦ x.imI := (continuous_apply 1).comp htp
  have h2 : Continuous fun x : D.atFinPlace v ↦ x.imJ := (continuous_apply 2).comp htp
  have h3 : Continuous fun x : D.atFinPlace v ↦ x.imK := (continuous_apply 3).comp htp
  exact
    { continuous_add := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).re;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).imI;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).imJ;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 + p.2).imK] <;> simp <;> fun_prop)
      continuous_neg := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous fun p : D.atFinPlace v ↦ (-p).re;
          change Continuous fun p : D.atFinPlace v ↦ (-p).imI;
          change Continuous fun p : D.atFinPlace v ↦ (-p).imJ;
          change Continuous fun p : D.atFinPlace v ↦ (-p).imK] <;> simp <;> fun_prop)
      continuous_mul := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
        fin_cases i <;> [change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).re;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).imI;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).imJ;
          change Continuous fun p : D.atFinPlace v × _ ↦ (p.1 * p.2).imK] <;>
          simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, add_zero] <;> fun_prop) }

private lemma quatMap_smul' {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a b : R} (r : R) (x : ℍ[R, a, b]) : quatMap φ (r • x) = φ r • quatMap φ x := by
  ext <;> simp [quatMap]

private lemma exists_denom_basis_neat (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ (⟨(d : F), 0, 0, 0⟩ : D.Carrier) ∈ 𝒪.carrier ∧
      (⟨0, (d : F), 0, 0⟩ : D.Carrier) ∈ 𝒪.carrier ∧ (⟨0, 0, (d : F), 0⟩ : D.Carrier) ∈ 𝒪.carrier ∧
      (⟨0, 0, 0, (d : F)⟩ : D.Carrier) ∈ 𝒪.carrier := by
  have hm (r : 𝓞 F) {x : D.Carrier} (hx : x ∈ 𝒪.carrier) : (r : F) • x ∈ 𝒪.carrier := by
    rw [Algebra.smul_def]; exact 𝒪.carrier.mul_mem (𝒪.int_mem r) hx
  have hmem (q : D.Carrier) : ∃ d : 𝓞 F, d ≠ 0 ∧ (d : F) • q ∈ 𝒪.carrier := by
    have hq : q ∈ Submodule.span F (𝒪.carrier : Set D.Carrier) := 𝒪.span_eq_top ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d₁, hd₁, hx₁⟩ := hx; obtain ⟨d₂, hd₂, hy₂⟩ := hy
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, ?_⟩
      rw [show ((d₁ * d₂ : 𝓞 F) : F) • (x + y) = (d₂ : F) • ((d₁ : F) • x) + (d₁ : F) • ((d₂ : F) • y)
        from by ext <;> simp [Algebra.smul_def] <;> ring]
      exact 𝒪.carrier.add_mem (hm d₂ hx₁) (hm d₁ hy₂)
    | smul c x _ hx =>
      obtain ⟨d₁, hd₁, hx₁⟩ := hx; obtain ⟨a, b, hb, hc⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
      refine ⟨b * d₁, mul_ne_zero (nonZeroDivisors.ne_zero hb) hd₁, ?_⟩
      have hc' : (b : F) * c = a := by rw [← hc, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
      rw [show ((b * d₁ : 𝓞 F) : F) • (c • x) = (a : F) • ((d₁ : F) • x) from by
        rw [smul_smul, show ((b * d₁ : 𝓞 F) : F) * c = (a : F) * (d₁ : F) by push_cast; linear_combination (d₁ : F) * hc', ← smul_smul]]
      exact hm a hx₁
  obtain ⟨d₀, hd₀, h₀⟩ := hmem ⟨1, 0, 0, 0⟩; obtain ⟨d₁, hd₁, h₁⟩ := hmem ⟨0, 1, 0, 0⟩
  obtain ⟨d₂, hd₂, h₂⟩ := hmem ⟨0, 0, 1, 0⟩; obtain ⟨d₃, hd₃, h₃⟩ := hmem ⟨0, 0, 0, 1⟩
  refine ⟨d₀ * d₁ * d₂ * d₃, mul_ne_zero (mul_ne_zero (mul_ne_zero hd₀ hd₁) hd₂) hd₃, ?_, ?_, ?_, ?_⟩
  · convert hm (d₁ * d₂ * d₃) h₀ using 1; rw [smul_smul]; ext <;> simp; ring
  · convert hm (d₀ * d₂ * d₃) h₁ using 1; rw [smul_smul]; ext <;> simp; ring
  · convert hm (d₀ * d₁ * d₃) h₂ using 1; rw [smul_smul]; ext <;> simp; ring
  · convert hm (d₀ * d₁ * d₂) h₃ using 1; rw [smul_smul]; ext <;> simp

lemma isOpen_and_isClosed_localOrder (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F) :
    let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
    IsOpen (D.localOrder 𝒪 v : Set (D.atFinPlace v)) ∧
      IsClosed (D.localOrder 𝒪 v : Set (D.atFinPlace v)) := by
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v) := isTopologicalRing_localQuat D v
  obtain ⟨d, hd, h₀, h₁, h₂, h₃⟩ := exists_denom_basis_neat D 𝒪
  let b : Fin 4 → D.Carrier := ![⟨d, 0, 0, 0⟩, ⟨0, d, 0, 0⟩, ⟨0, 0, d, 0⟩, ⟨0, 0, 0, d⟩]
  have hb_mem (i : Fin 4) : b i ∈ 𝒪.carrier := by fin_cases i <;> assumption
  let dinv : New.LocField v := algebraMap F (New.LocField v) (d : F)⁻¹
  let tp := QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v) D.a) 0
    (algebraMap F (New.LocField v) D.b)
  have htp : Continuous tp := continuous_induced_dom
  let U : Set (D.atFinPlace v) := ⋂ i : Fin 4, (fun x ↦ dinv * tp x i) ⁻¹' (New.LocInt v : Set (New.LocField v))
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    (Valued.isOpen_integer (New.LocField v)).preimage
      (continuous_const.mul ((continuous_apply i).comp htp))
  have hU_sub : U ⊆ (D.localOrder 𝒪 v : Set (D.atFinPlace v)) := fun x hx ↦ by
    have hmul : algebraMap F (New.LocField v) (d : F) * dinv = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (by exact_mod_cast hd), map_one]
    have hx_eq : x = ∑ i : Fin 4, (dinv * tp x i) • quatMap (algebraMap F (New.LocField v)) (b i) := by
      ext <;> simp [b, tp, Fin.sum_univ_four, quatMap, Algebra.smul_def, ← mul_assoc,
        mul_comm _ (algebraMap F (New.LocField v) (d : F)), hmul]
    rw [hx_eq]
    refine Subring.sum_mem _ fun i _ ↦ ?_
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨⟨_, Set.mem_iInter.mp hx i⟩, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨b i, hb_mem i, rfl⟩))
  have hopen : IsOpen (D.localOrder 𝒪 v : Set (D.atFinPlace v)) :=
    (D.localOrder 𝒪 v).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      (Filter.mem_of_superset (hU_open.mem_nhds (Set.mem_iInter.mpr fun i ↦ by
        have : tp 0 i = 0 := by fin_cases i <;> rfl
        rw [Set.mem_preimage, this, mul_zero]; exact zero_mem _)) hU_sub)
  exact ⟨hopen, (D.localOrder 𝒪 v).toAddSubgroup.isClosed_of_isOpen hopen⟩

lemma localOrder_trd_nrd_mem_LocInt (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    {y : D.atFinPlace v} (hy : y ∈ D.localOrder 𝒪 v) :
    quatTrd y ∈ New.LocInt v ∧ quatNrd y ∈ New.LocInt v := by
  classical
  obtain ⟨s, hs_mem, hs_fg⟩ := 𝒪.exists_fg
  let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
  have hcoe (r : 𝓞 F) : φ (r : F) = ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) :=
    (IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField v) r).symm
  let S : Subring (D.atFinPlace v) :=
    { carrier := {w | ∃ c : s → New.LocInt v, w = ∑ i : s, (c i : New.LocField v) • quatMap φ i.1}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := by
        obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
        refine ⟨fun i ↦ algebraMap (𝓞 F) (New.LocInt v) (c i), ?_⟩
        have hc' := congrArg (quatMap φ) hc; rw [map_one, map_sum] at hc'
        exact hc'.trans (Finset.sum_congr rfl fun i _ ↦ by rw [quatMap_smul', hcoe])
      add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [add_smul]⟩
      neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        choose d hd using fun i₁ i₂ : s ↦ hs_fg (i₁.1 * i₂.1) (𝒪.carrier.mul_mem (hs_mem i₁.1 i₁.2) (hs_mem i₂.1 i₂.2))
        refine ⟨fun i ↦ ∑ i₁ : s, ∑ i₂ : s, c₁ i₁ * c₂ i₂ * algebraMap (𝓞 F) (New.LocInt v) (d i₁ i₂ i), ?_⟩
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul, ← map_mul]
        have hstep (i₁ i₂ : s) : ((c₁ i₁ : New.LocField v) * (c₂ i₂ : New.LocField v)) • quatMap φ (i₁.1 * i₂.1) =
            ∑ i : s, ((c₁ i₁ * c₂ i₂ * algebraMap (𝓞 F) (New.LocInt v) (d i₁ i₂ i) : New.LocInt v) : New.LocField v) • quatMap φ i.1 := by
          rw [hd i₁ i₂, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [quatMap_smul', hcoe, smul_smul]; push_cast; rw [mul_assoc]
        simp_rw [hstep]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext i₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; simp_rw [Finset.sum_smul]; exact Finset.sum_comm }
  have hsub : D.localOrder 𝒪 v ≤ S := Subring.closure_le.mpr fun w hw ↦ by
    rcases hw with ⟨r, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
      refine ⟨fun i ↦ r * algebraMap (𝓞 F) (New.LocInt v) (c i), ?_⟩
      have hc' := congrArg (quatMap φ) hc; rw [map_one, map_sum] at hc'
      calc algebraMap (New.LocInt v) (D.atFinPlace v) r
          = (r : New.LocField v) • (1 : D.atFinPlace v) := Algebra.algebraMap_eq_smul_one _
        _ = (r : New.LocField v) • ∑ i : s, ((algebraMap (𝓞 F) (New.LocInt v) (c i) : New.LocInt v) : New.LocField v) • quatMap φ i.1 := by
            rw [hc']; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [quatMap_smul', hcoe]
        _ = ∑ i : s, ((r * algebraMap (𝓞 F) (New.LocInt v) (c i) : New.LocInt v) : New.LocField v) • quatMap φ i.1 := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; rfl
    · obtain ⟨c, hc⟩ := hs_fg a ha
      refine ⟨fun i ↦ algebraMap (𝓞 F) (New.LocInt v) (c i), ?_⟩
      have hc' := congrArg (quatMap φ) hc; rw [map_sum] at hc'
      exact hc'.trans (Finset.sum_congr rfl fun i _ ↦ by rw [quatMap_smul', hcoe])
  obtain ⟨c, rfl⟩ := hsub hy
  have hord_tr {q : D.Carrier} (hq : q ∈ 𝒪.carrier) : φ (D.trd q) ∈ New.LocInt v := by
    obtain ⟨r, hr⟩ := (D.order_trd_nrd_mem_int 𝒪 hq).1
    rw [← hr, hcoe]; exact (algebraMap (𝓞 F) (New.LocInt v) r).property
  have hord_nrd {q : D.Carrier} (hq : q ∈ 𝒪.carrier) : φ (D.nrd q) ∈ New.LocInt v := by
    obtain ⟨r, hr⟩ := (D.order_trd_nrd_mem_int 𝒪 hq).2
    rw [← hr, hcoe]; exact (algebraMap (𝓞 F) (New.LocInt v) r).property
  have hstar_mem {q : D.Carrier} (hq : q ∈ 𝒪.carrier) : star q ∈ 𝒪.carrier := by
    obtain ⟨r, hr⟩ := (D.order_trd_nrd_mem_int 𝒪 hq).1
    have hsq : star q = (D.trd q) • (1 : D.Carrier) - q := by
      ext <;> simp [QuatAlg.trd, quatTrd]
      ring
    rw [hsq, ← hr]
    exact 𝒪.carrier.sub_mem (by rw [Algebra.smul_def, mul_one]; exact 𝒪.int_mem r) hq
  have htr_map (q : D.Carrier) : quatTrd (quatMap φ q) = φ (D.trd q) := by
    simp [QuatAlg.trd, quatTrd, quatMap, map_mul, map_ofNat]
  have hnrd_map (q : D.Carrier) : quatNrd (quatMap φ q) = φ (D.nrd q) := by
    simp [QuatAlg.nrd, quatNrd, quatMap]
  have hrec : ∀ t : Finset s,
      quatTrd (∑ i ∈ t, (c i : New.LocField v) • quatMap φ i.1) ∈ New.LocInt v ∧
      quatNrd (∑ i ∈ t, (c i : New.LocField v) • quatMap φ i.1) ∈ New.LocInt v ∧
      ∀ q ∈ 𝒪.carrier, quatTrd ((∑ i ∈ t, (c i : New.LocField v) • quatMap φ i.1) * star (quatMap φ q)) ∈ New.LocInt v := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨by simp [quatTrd], by simp [quatNrd], fun q _ ↦ by simp [quatTrd]⟩
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      set u := ∑ i ∈ t, (c i : New.LocField v) • quatMap φ i.1
      set z := quatMap φ a.1
      have haO : a.1 ∈ 𝒪.carrier := hs_mem a.1 a.2
      have htz : quatTrd ((c a : New.LocField v) • z + u) = quatTrd u + (c a : New.LocField v) * quatTrd z := by
        simp [quatTrd]; ring
      have hnz : quatNrd ((c a : New.LocField v) • z + u) =
          quatNrd u + (c a : New.LocField v) ^ 2 * quatNrd z + (c a : New.LocField v) * quatTrd (u * star z) := by
        simp [quatNrd, quatTrd, star]; ring
      have hqz (q : D.Carrier) : quatTrd (((c a : New.LocField v) • z + u) * star (quatMap φ q)) =
          quatTrd (u * star (quatMap φ q)) + (c a : New.LocField v) * quatTrd (z * star (quatMap φ q)) := by
        simp [quatTrd, star]; ring
      refine ⟨?_, ?_, fun q hq ↦ ?_⟩
      · rw [htz, htr_map]
        exact add_mem ih.1 (mul_mem (c a).property (hord_tr haO))
      · rw [hnz, hnrd_map]
        exact add_mem (add_mem ih.2.1 (mul_mem (pow_mem (c a).property 2) (hord_nrd haO)))
          (mul_mem (c a).property (ih.2.2 a.1 haO))
      · rw [hqz]
        refine add_mem (ih.2.2 q hq) ?_
        rw [show star (quatMap φ q) = quatMap φ (star q) by ext <;> simp [quatMap],
          ← map_mul, htr_map]
        exact mul_mem (c a).property (hord_tr (𝒪.carrier.mul_mem haO (hstar_mem hq)))
  exact ⟨(hrec Finset.univ).1, (hrec Finset.univ).2.1⟩

lemma isOpen_and_isCompact_divOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F) :
    let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
    IsOpen (divOrderUnits D 𝒪 v : Set (D.atFinPlace v)ˣ) ∧
      IsCompact (divOrderUnits D 𝒪 v : Set (D.atFinPlace v)ˣ) := by
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  have h1 : (divOrderUnits D 𝒪 v : Set (D.atFinPlace v)ˣ) =
      (D.singleQuatUnit v) ⁻¹' (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
    ext x; constructor
    · intro hx w
      by_cases hw : w = v
      · subst hw; simpa [evalAt_singleQuatUnit_eq', map_inv] using ⟨hx.1, hx.2⟩
      · simp only [map_inv, evalAt_singleQuatUnit_ne'' D hw, inv_one, Units.val_one]
        exact ⟨Subring.one_mem _, Subring.one_mem _⟩
    · intro hx; have := hx v; rw [evalAt_singleQuatUnit_eq', map_inv, evalAt_singleQuatUnit_eq'] at this
      exact ⟨this.1, this.2⟩
  have h2 : (divOrderUnits D 𝒪 v : Set (D.atFinPlace v)ˣ) =
      (D.evalAt v) '' (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
    ext x; constructor
    · intro hx
      refine ⟨D.singleQuatUnit v x, ?_, evalAt_singleQuatUnit_eq' D v x⟩
      rwa [← Set.mem_preimage, ← h1]
    · rintro ⟨g, hg, rfl⟩; exact hg v
  exact ⟨h1 ▸ (D.isOpen_adelicOrderUnits 𝒪).preimage (continuous_singleQuatUnit D v),
    h2 ▸ (D.isCompact_adelicOrderUnits 𝒪).image (continuous_evalAt_quat D v)⟩

lemma isOpen_and_isCompact_divCongruence (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    (m : ℕ) :
    let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
    IsOpen (divCongruence D 𝒪 v m : Set (D.atFinPlace v)ˣ) ∧
      IsCompact (divCongruence D 𝒪 v m : Set (D.atFinPlace v)ˣ) ∧
      Finite (divOrderUnits D 𝒪 v ⧸ (divCongruence D 𝒪 v m).subgroupOf (divOrderUnits D 𝒪 v)) := by
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  let _ : IsTopologicalRing (D.atFinPlace v) := isTopologicalRing_localQuat D v
  obtain ⟨hdo_open, hdo_cpt⟩ := isOpen_and_isCompact_divOrderUnits D 𝒪 v
  obtain ⟨hlo_open, hlo_closed⟩ := isOpen_and_isClosed_localOrder D 𝒪 v
  let ϖm : New.LocField v := (New.uniformizer v : New.LocField v) ^ (m + 1)
  have hϖm_ne : ϖm ≠ 0 := pow_ne_zero _ (New.uniformizer v).ne_zero
  let πinv : D.atFinPlace v := algebraMap (New.LocField v) (D.atFinPlace v) ϖm⁻¹
  let f : (D.atFinPlace v)ˣ → D.atFinPlace v := fun x ↦ πinv * (x.val - 1)
  have hf_cont : Continuous f := continuous_const.mul (Units.continuous_val.sub continuous_const)
  have hset : (divCongruence D 𝒪 v m : Set (D.atFinPlace v)ˣ) =
      (divOrderUnits D 𝒪 v : Set (D.atFinPlace v)ˣ) ∩ f ⁻¹' (D.localOrder 𝒪 v : Set (D.atFinPlace v)) := by
    ext x; refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨y, hy, hxy⟩
      have hfy : f x = y := by
        dsimp [f, πinv]; rw [hxy]
        change ((ϖm⁻¹ : New.LocField v) : D.atFinPlace v) * ((ϖm : D.atFinPlace v) * y) = y
        rw [← mul_assoc, ← QuaternionAlgebra.coe_mul, inv_mul_cancel₀ hϖm_ne,
          QuaternionAlgebra.coe_one, one_mul]
      change f x ∈ D.localOrder 𝒪 v; rwa [hfy]
    · intro hfx
      refine ⟨f x, hfx, ?_⟩
      dsimp [f, πinv]
      change x.val - 1 = (ϖm : D.atFinPlace v) * (((ϖm⁻¹ : New.LocField v) : D.atFinPlace v) * (x.val - 1))
      rw [← mul_assoc, ← QuaternionAlgebra.coe_mul, mul_inv_cancel₀ hϖm_ne,
        QuaternionAlgebra.coe_one, one_mul]
  have hopen : IsOpen (divCongruence D 𝒪 v m : Set (D.atFinPlace v)ˣ) := by
    rw [hset]; exact hdo_open.inter (hlo_open.preimage hf_cont)
  have hcpt : IsCompact (divCongruence D 𝒪 v m : Set (D.atFinPlace v)ˣ) := by
    rw [hset]; exact hdo_cpt.inter_right (hlo_closed.preimage hf_cont)
  have hfin : Finite (divOrderUnits D 𝒪 v ⧸ (divCongruence D 𝒪 v m).subgroupOf (divOrderUnits D 𝒪 v)) := by
    let H := (divCongruence D 𝒪 v m).subgroupOf (divOrderUnits D 𝒪 v)
    let K := divOrderUnits D 𝒪 v
    let cov (g : K) : Set (D.atFinPlace v)ˣ := (g.1 * ·) '' (divCongruence D 𝒪 v m : Set (D.atFinPlace v)ˣ)
    obtain ⟨t, ht⟩ := hdo_cpt.elim_finite_subcover cov
      (fun g ↦ (Homeomorph.mulLeft g.1).isOpenMap _ hopen)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 1, (divCongruence D 𝒪 v m).one_mem, by simp⟩)
    refine Set.finite_univ_iff.mp ((t.finite_toSet.image (fun g : K ↦ QuotientGroup.mk (s := H) g)).subset
      fun q _ ↦ ?_)
    obtain ⟨g, hgt, c, hc, hgc⟩ := Set.mem_iUnion₂.mp (ht q.out.2)
    refine ⟨g, hgt, (QuotientGroup.eq.mpr ?_).trans (QuotientGroup.out_eq' q)⟩
    change (g⁻¹ * q.out).1 ∈ divCongruence D 𝒪 v m
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hgc]
    simpa [mul_assoc] using (divCongruence D 𝒪 v m).inv_mem hc
  exact ⟨hopen, hcpt, hfin⟩

lemma isOpen_and_isCompact_indefLevel {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic))
    (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (𝒪₀ : D_v₀.QuatOrder) (m : ℕ) :
    IsOpen (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic) ∧
      IsCompact (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic) := by
  obtain ⟨hKia_open, hKia_cpt⟩ := isOpen_and_isCompact_awayComap (D := D_inf) (v₀ := v₀) hK₀_open hK₀_cpt
  obtain ⟨hc_eq, invf, hl, hr, hinv_c⟩ := isHomeomorph_iff_exists_inverse.mp (isHomeomorph_quatProductEquiv D_v₀ v₀)
  obtain ⟨hc_iso, inv_iso, hl_iso, hr_iso, hinv_iso⟩ := isHomeomorph_iff_exists_inverse.mp iso.isHomeomorph
  have hKai_open : IsOpen (indefAwaySubgroup iso : Set (quatAwaySubgroup D_v₀ v₀)) := by
    rw [indefAwaySubgroup, Subgroup.coe_map, show (iso.toMulEquiv.toMonoidHom : _ → _) ''
        (K₀.comap (quatAwaySubgroup D_inf v₀).subtype : Set _) =
        inv_iso ⁻¹' (K₀.comap (quatAwaySubgroup D_inf v₀).subtype : Set _) from by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by
        rw [Set.mem_preimage]; change inv_iso (iso.toMulEquiv x) ∈ _; rw [hl_iso]; exact hx,
        fun hy ↦ ⟨inv_iso y, hy, hr_iso y⟩⟩]
    exact hKia_open.preimage hinv_iso
  have hKai_cpt : IsCompact (indefAwaySubgroup iso : Set (quatAwaySubgroup D_v₀ v₀)) := by
    rw [indefAwaySubgroup, Subgroup.coe_map]; exact hKia_cpt.image hc_iso
  obtain ⟨hdc_open, hdc_cpt, _⟩ := isOpen_and_isCompact_divCongruence D_v₀ 𝒪₀ v₀ m
  have hset : (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic) =
      (quatProductEquiv D_v₀ v₀) ⁻¹'
        ((indefAwaySubgroup iso : Set _) ×ˢ (divCongruence D_v₀ 𝒪₀ v₀ m : Set _)) := rfl
  refine ⟨hset ▸ (hKai_open.prod hdc_open).preimage hc_eq, ?_⟩
  rw [hset, show (quatProductEquiv D_v₀ v₀) ⁻¹'
      ((indefAwaySubgroup iso : Set _) ×ˢ (divCongruence D_v₀ 𝒪₀ v₀ m : Set _)) =
      invf '' ((indefAwaySubgroup iso : Set _) ×ˢ (divCongruence D_v₀ 𝒪₀ v₀ m : Set _)) by
    ext g; exact ⟨fun hg ↦ ⟨_, hg, hl g⟩, fun ⟨p, hp, hpg⟩ ↦ hpg ▸ by
      rw [Set.mem_preimage, hr p]; exact hp⟩]
  exact (hKai_cpt.prod hdc_cpt).image hinv_c

lemma v_two_ge_exp_neatDepth (v₀ : New.FinPlace F) {m : ℕ} (hm : quatNeatDepth v₀ ≤ m) :
    WithZero.exp (-((m + 1 : ℕ) : ℤ)) < Valued.v (2 : New.LocField v₀) := by
  let K := New.LocField v₀
  obtain ⟨p, k_q, -, hp_mem, hp_prime, hq_eq⟩ := v₀.asIdeal.exists_prime_and_absNorm_eq_pow
  have hq_mem : (v₀.q : 𝓞 F) ∈ v₀.asIdeal := Ideal.absNorm_mem v₀.asIdeal
  have hq_ne : (v₀.q : K) ≠ 0 := Nat.cast_ne_zero.mpr v₀.q_ne_zero
  have hq_lt : Valued.v (v₀.q : K) < 1 := by
    rw [show (v₀.q : K) = algebraMap F K (v₀.q : 𝓞 F) by simp, New.v_algebraMap_eq_intValuation]
    exact (v₀.intValuation_lt_one_iff_mem _).mpr hq_mem
  let e_q : ℕ := (-(WithZero.log (Valued.v (v₀.q : K)))).toNat
  have hlog_neg : WithZero.log (Valued.v (v₀.q : K)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log (Valued.v.ne_zero_iff.mpr hq_ne), WithZero.exp_zero]
    exact hq_lt
  have heq_val : Valued.v (v₀.q : K) = WithZero.exp (-(e_q : ℤ)) := by
    have : -(e_q : ℤ) = WithZero.log (Valued.v (v₀.q : K)) := by dsimp [e_q]; omega
    rw [this, WithZero.exp_log (Valued.v.ne_zero_iff.mpr hq_ne)]
  have hp_ge : WithZero.exp (-(e_q : ℤ)) ≤ Valued.v (p : K) := by
    rw [← heq_val]
    have hk_q_ne : k_q ≠ 0 := fun h0 ↦ v₀.one_lt_q.ne' (by change v₀.asIdeal.absNorm = 1; rw [hq_eq, h0, pow_zero])
    obtain ⟨q', hq'⟩ : p ∣ v₀.q := by change p ∣ v₀.asIdeal.absNorm; rw [hq_eq]; exact dvd_pow_self p hk_q_ne
    have hq'_le : Valued.v (q' : K) ≤ 1 := New.mem_LocInt.mp ((q' : ℕ) : New.LocInt v₀).property
    calc Valued.v (v₀.q : K) = Valued.v (p : K) * Valued.v (q' : K) := by rw [hq', Nat.cast_mul, map_mul]
      _ ≤ Valued.v (p : K) * 1 := mul_le_mul_of_nonneg_left hq'_le zero_le
      _ = Valued.v (p : K) := mul_one _
  have h2_ge : WithZero.exp (-(e_q : ℤ)) ≤ Valued.v (2 : K) := by
    by_cases hp2 : p = 2
    · rwa [hp2] at hp_ge
    · have h2_not : (2 : 𝓞 F) ∉ v₀.asIdeal := fun h2m ↦ by
        obtain ⟨a, b, hab⟩ := (hp_prime.coprime_iff_not_dvd.mpr fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd)).cast (R := 𝓞 F)
        exact v₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hab ▸ add_mem (Ideal.mul_mem_left _ a hp_mem) (Ideal.mul_mem_left _ b h2m)))
      have hv2 : Valued.v (2 : K) = 1 := by
        have h := New.v_algebraMap_eq_one h2_not
        rwa [show ((2 : 𝓞 F) : F) = (2 : F) from map_ofNat _ 2, map_ofNat] at h
      rw [hv2, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  exact (WithZero.exp_lt_exp.mpr (show -((m + 1 : ℕ) : ℤ) < -(e_q : ℤ) by
    have : 2 * e_q + 2 ≤ m := hm; omega)).trans_le h2_ge

lemma not_neg_one_mem_divCongruence (D : QuatAlg F) (𝒪₀ : D.QuatOrder) (v₀ : New.FinPlace F)
    {m : ℕ} (hm : quatNeatDepth v₀ ≤ m) : (-1 : (D.atFinPlace v₀)ˣ) ∉ divCongruence D 𝒪₀ v₀ m := by
  rintro ⟨_, y, hy, hxy⟩
  have h4 : (4 : New.LocField v₀) = ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)) ^ 2 * quatNrd y := by
    have hn := congrArg quatNrd hxy
    have hL : quatNrd ((-1 : (D.atFinPlace v₀)ˣ).val - 1) = 4 := by simp [quatNrd]; norm_num
    have hR : quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀)
        ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)) * y) =
        ((New.uniformizer v₀ : New.LocField v₀) ^ (m + 1)) ^ 2 * quatNrd y := by
      rw [← Algebra.smul_def]; simp [quatNrd]; ring
    exact hL.symm.trans (hn.trans hR)
  have hv_sq : Valued.v (2 : New.LocField v₀) ^ 2 ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) ^ 2 := by
    rw [← map_pow, show (2 : New.LocField v₀) ^ 2 = 4 by norm_num, h4, map_mul, map_pow, map_pow,
      New.v_uniformizer, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
    exact mul_le_of_le_one_right' (New.mem_LocInt.mp (localOrder_trd_nrd_mem_LocInt D 𝒪₀ v₀ hy).2)
  have hv_le : Valued.v (2 : New.LocField v₀) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) :=
    le_of_not_gt fun hgt ↦ hv_sq.not_gt (pow_lt_pow_left₀ hgt zero_le two_ne_zero)
  exact (v_two_ge_exp_neatDepth v₀ hm).not_ge hv_le

end Lib.HilbertGalois.SJL
