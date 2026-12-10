module

public import Lib.Adelic.Adeles.IdeleModulus
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! Helper lemmas for `CarayolQuatDoubleCoset`: local order denominator bounds, adelic box
compactness, trace-dual denominator, and finite-idele lower-bound denominator. -/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

section QuatFundSetAux
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def coordQuat {R : Type*} {c₁ c₂ c₃ : R} (i : Fin 4) (q : QuaternionAlgebra R c₁ c₂ c₃) : R :=
  match i with | 0 => q.re | 1 => q.imI | 2 => q.imJ | 3 => q.imK

def quatBasis (D : QuatAlg F) : Fin 4 → D.Carrier :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

omit [NumberField.IsTotallyReal F] in
lemma exists_pos_nat_mul_mem_int {ι : Type*} [Finite ι] (f : ι → F) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, IsIntegral ℤ ((n : F) * f i) := by
  obtain ⟨n, hn, hmem⟩ := New.exists_forall_mul_mem_Ô (fun i : ι ↦ algebraMap F (New.𝔸f F) (f i))
  exact ⟨n, Nat.pos_of_ne_zero hn, fun i ↦ New.algebraMap_mem_Ô.mp (by simpa [map_mul, map_natCast] using hmem i)⟩

omit [NumberField.IsTotallyReal F] in
lemma exists_localOrder_bounds {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    (∃ M₁ : ℕ, 0 < M₁ ∧ ∀ x : D.AdelicRing, (∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v) →
      ∀ i : Fin 4, (M₁ : New.𝔸f F) * coordQuat i x ∈ New.Ô F) ∧
    (∃ M₂ : ℕ, 0 < M₂ ∧ ∀ (v : New.FinPlace F) (z : D.atFinPlace v),
      z ∈ D.localOrder 𝒪 v → (M₂ : New.LocField v) * quatNrd z ∈ New.LocInt v) := by
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
  have hspan (v : New.FinPlace F) {z : D.atFinPlace v} (hz : z ∈ D.localOrder 𝒪 v) :
      ∃ a : s → New.LocInt v, z = ∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y.1 := by
    let ιv := algebraMap F (New.LocField v)
    have hqs (x : D.Carrier) (hx : x ∈ 𝒪.carrier) :
        ∃ a : s → New.LocInt v, quatMap ιv x = ∑ y : s, (a y : New.LocField v) • quatMap ιv y.1 := by
      obtain ⟨c, rfl⟩ := hs_span x hx
      refine ⟨fun y ↦ ⟨ιv (c y : F), New.mem_Ô.mp (New.coe_mem_Ô (c y)) v⟩, ?_⟩
      simp only [map_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
        rcases (y : D.Carrier) with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap, Algebra.smul_def]
    let R : Subring (D.atFinPlace v) :=
      { carrier := {w | ∃ a : s → New.LocInt v, w = ∑ y : s, (a y : New.LocField v) • quatMap ιv y.1}
        zero_mem' := ⟨0, by simp⟩, one_mem' := by simpa using hqs 1 𝒪.carrier.one_mem
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ (add_smul _ _ _).symm⟩
        neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ (neg_smul _ _).symm⟩
        mul_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          choose c hc using fun p : s × s ↦ hqs (p.1.1 * p.2.1) (𝒪.carrier.mul_mem (hs_mem _ p.1.2) (hs_mem _ p.2.2))
          refine ⟨fun y ↦ ∑ p : s × s, a p.1 * b p.2 * c p y, ?_⟩
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul]
          rw [show (∑ y₁ : s, ∑ y₂ : s, (a y₁ : New.LocField v) • ((b y₂ : New.LocField v) • quatMap ιv (y₁.1 * y₂.1))) =
              ∑ p : s × s, (a p.1 : New.LocField v) • ((b p.2 : New.LocField v) • ∑ y : s, (c p y : New.LocField v) • quatMap ιv y.1) by
            rw [← Fintype.sum_prod_type']; exact Finset.sum_congr rfl fun p _ ↦ by rw [hc p]]
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ by simp_rw [← Finset.sum_smul]; congr 1; push_cast; simp [mul_assoc] }
    exact (Subring.closure_le.mpr (by
      rintro w (⟨r, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨c, hc⟩ := hqs 1 𝒪.carrier.one_mem; refine ⟨fun y ↦ r * c y, ?_⟩
        rw [Function.comp_apply, show algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap (New.LocInt v) (New.LocField v) r) =
            (r : New.LocField v) • (1 : D.atFinPlace v) by rw [Algebra.smul_def, mul_one]; rfl,
          ← map_one (quatMap ιv), hc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_smul]; rfl
      · exact hqs x hx) : D.localOrder 𝒪 v ≤ R) hz
  obtain ⟨M₁, hM₁, hM₁_int⟩ := exists_pos_nat_mul_mem_int (fun p : s × Fin 4 ↦ coordQuat p.2 p.1.1)
  obtain ⟨M₂, hM₂, hM₂_int⟩ := exists_pos_nat_mul_mem_int (fun p : s × s ↦ (p.1.1 * star p.2.1).re)
  refine ⟨⟨M₁, hM₁, fun x hx i ↦ New.mem_Ô.mpr fun v ↦ ?_⟩, ⟨M₂, hM₂, fun v z hz ↦ ?_⟩⟩
  · obtain ⟨a, ha⟩ := hspan v (hx v)
    have hproj (j : Fin 4) : coordQuat j (∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y.1) =
        ∑ y : s, (a y : New.LocField v) * algebraMap F (New.LocField v) (coordQuat j y.1) := by
      let p : D.atFinPlace v →+ New.LocField v :=
        { toFun := coordQuat j, map_zero' := by fin_cases j <;> rfl, map_add' _ _ := by fin_cases j <;> rfl }
      change p _ = _; rw [map_sum]; exact Finset.sum_congr rfl fun y _ ↦ by fin_cases j <;> rfl
    have hRHS : (coordQuat i x) v = ∑ y : s, (a y : New.LocField v) * algebraMap F (New.LocField v) (coordQuat i y.1) := by
      rw [← hproj i]; fin_cases i <;> first | exact congrArg QuaternionAlgebra.re ha |
        exact congrArg QuaternionAlgebra.imI ha | exact congrArg QuaternionAlgebra.imJ ha | exact congrArg QuaternionAlgebra.imK ha
    have h_eq : ((M₁ : New.𝔸f F) * coordQuat i x) v =
        ∑ y : s, (a y : New.LocField v) * algebraMap F (New.LocField v) ((M₁ : F) * coordQuat i y.1) := by
      rw [show ((M₁ : New.𝔸f F) * coordQuat i x) v = (M₁ : New.LocField v) * (coordQuat i x) v by simp, hRHS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [map_mul, map_natCast]; ring
    exact New.mem_LocInt.mp <| h_eq ▸ (New.LocInt v).sum_mem fun y _ ↦
      Subring.mul_mem (New.LocInt v).toSubring (a y).2 (New.mem_Ô.mp (New.algebraMap_mem_Ô.mpr (hM₁_int (y, i))) v)
  · obtain ⟨a, rfl⟩ := hspan v hz
    have hstar (y : s) : star (quatMap (algebraMap F (New.LocField v)) y.1) =
        quatMap (algebraMap F (New.LocField v)) (star y.1) := by
      rcases y.1 with ⟨_, _, _, _⟩
      exact QuaternionAlgebra.ext (by simp [quatMap]) (by simp [quatMap]) (by simp [quatMap]) (by simp [quatMap])
    have hnrd : quatNrd (∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y.1) =
        ∑ y₁ : s, ∑ y₂ : s, (a y₁ : New.LocField v) * (a y₂ : New.LocField v) *
          algebraMap F (New.LocField v) (y₁.1 * star y₂.1).re := by
      change ((∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y.1) *
        star (∑ y : s, (a y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y.1)).re = _
      rw [star_sum, Finset.sum_mul]
      have h_st (c : New.LocField v) (q : D.atFinPlace v) : star (c • q) = c • star q := by
        rcases q with ⟨_, _, _, _⟩; ext <;> simp
      simp_rw [Finset.mul_sum, h_st, smul_mul_assoc, mul_smul_comm, smul_smul]
      have hre_sum : ∀ (f : s → D.atFinPlace v), (∑ y : s, f y).re = ∑ y : s, (f y).re :=
        fun f ↦ map_sum (⟨⟨QuaternionAlgebra.re, rfl⟩, fun _ _ ↦ rfl⟩ : D.atFinPlace v →+ New.LocField v) f _
      rw [hre_sum]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_; rw [hre_sum]; refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      change ((a y₁ : New.LocField v) * (a y₂ : New.LocField v)) * _ = _; rw [hstar, ← map_mul]; rfl
    rw [hnrd, Finset.mul_sum]; refine (New.LocInt v).sum_mem fun y₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine (New.LocInt v).sum_mem fun y₂ _ ↦ ?_
    rw [show (M₂ : New.LocField v) * ((a y₁ : New.LocField v) * (a y₂ : New.LocField v) *
        algebraMap F (New.LocField v) (y₁.1 * star y₂.1).re) = (a y₁ : New.LocField v) * (a y₂ : New.LocField v) *
          algebraMap F (New.LocField v) ((M₂ : F) * (y₁.1 * star y₂.1).re) by rw [map_mul, map_natCast]; ring]
    exact Subring.mul_mem (New.LocInt v).toSubring (Subring.mul_mem (New.LocInt v).toSubring (a y₁).2 (a y₂).2)
      (New.mem_Ô.mp (New.algebraMap_mem_Ô.mpr (hM₂_int (y₁, y₂))) v)

lemma continuous_quat_mul {T : Type*} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    {c₁ c₂ c₃ : T} :
    Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.1 * p.2) := by
  have c1 (i : Fin 4) : Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × QuaternionAlgebra T c₁ c₂ c₃ ↦
      coordQuat i p.1 := by
    rw [show (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ coordQuat i p.1) =
        fun p ↦ QuaternionAlgebra.equivTuple c₁ c₂ c₃ p.1 i by ext p; fin_cases i <;> rfl]
    exact (continuous_apply i).comp (continuous_induced_dom.comp continuous_fst)
  have c2 (i : Fin 4) : Continuous fun p : QuaternionAlgebra T c₁ c₂ c₃ × QuaternionAlgebra T c₁ c₂ c₃ ↦
      coordQuat i p.2 := by
    rw [show (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ coordQuat i p.2) =
        fun p ↦ QuaternionAlgebra.equivTuple c₁ c₂ c₃ p.2 i by ext p; fin_cases i <;> rfl]
    exact (continuous_apply i).comp (continuous_induced_dom.comp continuous_snd)
  have h0 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.re) := c1 0
  have h1 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.imI) := c1 1
  have h2 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.imJ) := c1 2
  have h3 : Continuous (fun p : QuaternionAlgebra T c₁ c₂ c₃ × _ ↦ p.1.imK) := c1 3
  have k0 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.re) := c2 0
  have k1 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.imI) := c2 1
  have k2 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.imJ) := c2 2
  have k3 : Continuous (fun p : _ × QuaternionAlgebra T c₁ c₂ c₃ ↦ p.2.imK) := c2 3
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp only [Function.comp_def, QuaternionAlgebra.equivTuple, Equiv.coe_fn_mk,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul] <;> fun_prop

omit [NumberField.IsTotallyReal F] in
lemma isCompact_quatAdelic_box (D : QuatAlg F) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    IsCompact {c : D.QuatAdelic |
      (∀ i : Fin 4, (N₁ : New.𝔸f F) * coordQuat i c.val ∈ New.Ô F) ∧
      (∀ i : Fin 4, (N₂ : New.𝔸f F) * coordQuat i c⁻¹.val ∈ New.Ô F)} := by
  let box (N : ℕ) (hN : 0 < N) : Set D.AdelicRing := {x | ∀ i : Fin 4, (N : New.𝔸f F) * coordQuat i x ∈ New.Ô F}
  have hbox (N : ℕ) (hN : 0 < N) : IsCompact (box N hN) := by
    let invN : New.𝔸f F := algebraMap F (New.𝔸f F) (N : F)⁻¹
    have hmul1 : (N : New.𝔸f F) * invN = 1 := by
      rw [← map_natCast (algebraMap F (New.𝔸f F)), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), map_one]
    have hC₀ : IsCompact ((fun x : New.𝔸f F ↦ invN * x) '' (New.Ô F : Set (New.𝔸f F))) :=
      New.isCompact_Ô.image (continuous_const.mul continuous_id)
    let eqv := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
    have h_inv : Continuous eqv.symm := continuous_induced_rng.mpr
      (by rw [show ⇑eqv ∘ ⇑eqv.symm = id from funext eqv.apply_symm_apply]; exact continuous_id)
    let e : D.AdelicRing ≃ₜ (Fin 4 → New.𝔸f F) := ⟨eqv, continuous_induced_dom, h_inv⟩
    rw [show box N hN = e ⁻¹' (Set.univ.pi fun _ : Fin 4 ↦ (fun x : New.𝔸f F ↦ invN * x) '' (New.Ô F : Set (New.𝔸f F))) from by
      ext x; simp only [box, Set.mem_preimage, Set.mem_univ_pi]
      refine forall_congr' fun i ↦ ?_; rw [show e x i = coordQuat i x by fin_cases i <;> rfl]
      exact ⟨fun hx ↦ ⟨_, hx, by dsimp; rw [← mul_assoc, mul_comm invN, hmul1, one_mul]⟩,
        fun ⟨y, hy, hyx⟩ ↦ by dsimp at hyx; rw [← hyx, ← mul_assoc, hmul1, one_mul]; exact hy⟩]
    exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ hC₀)
  let _ : T2Space D.AdelicRing :=
    (Topology.IsEmbedding.mk ⟨rfl⟩ (QuaternionAlgebra.equivTuple _ _ _).injective).t2Space
  let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
  have hS_closed : IsClosed ({p : D.AdelicRing × D.AdelicRingᵐᵒᵖ | p.1 * p.2.unop = 1} ∩ {p | p.2.unop * p.1 = 1}) :=
    (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
      (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)
  have hB_opp : IsCompact (MulOpposite.unop ⁻¹' box N₂ hN₂ : Set D.AdelicRingᵐᵒᵖ) :=
    (show (MulOpposite.unop ⁻¹' box N₂ hN₂ : Set D.AdelicRingᵐᵒᵖ) = MulOpposite.op '' box N₂ hN₂ by
      ext x; exact ⟨fun hx ↦ ⟨x.unop, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩) ▸ (hbox N₂ hN₂).image MulOpposite.continuous_op
  have h_img : Units.embedProduct D.AdelicRing '' {c : D.QuatAdelic |
      (∀ i : Fin 4, (N₁ : New.𝔸f F) * coordQuat i c.val ∈ New.Ô F) ∧
      (∀ i : Fin 4, (N₂ : New.𝔸f F) * coordQuat i c⁻¹.val ∈ New.Ô F)} =
      ({p : D.AdelicRing × D.AdelicRingᵐᵒᵖ | p.1 * p.2.unop = 1} ∩ {p | p.2.unop * p.1 = 1}) ∩
        ((box N₁ hN₁) ×ˢ (MulOpposite.unop ⁻¹' box N₂ hN₂)) := by
    ext p; exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨⟨u.val_inv, u.inv_val⟩, hu⟩,
      by rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨p.1, p.2.unop, h1, h2⟩, hp, Prod.ext rfl rfl⟩⟩
  exact (Topology.IsEmbedding.mk Units.isInducing_embedProduct
    (Units.embedProduct_injective (α := D.AdelicRing))).isCompact_iff.mpr
      (h_img ▸ ((hbox N₁ hN₁).prod hB_opp).inter_left hS_closed)

omit [NumberField.IsTotallyReal F] in
lemma exists_pos_nat_mul_of_trace_int :
    ∃ dF : ℕ, 0 < dF ∧ ∀ r : F,
      (∀ c : 𝓞 F, ∃ k : ℤ, Algebra.trace ℚ F ((c : F) * r) = (k : ℚ)) → IsIntegral ℤ ((dF : F) * r) := by
  let e := Module.finBasis ℚ F
  obtain ⟨n, hn, hn_int⟩ := exists_pos_nat_mul_mem_int e
  let eStar := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) e
  obtain ⟨d₀, hd₀, hd₀_int⟩ := exists_pos_nat_mul_mem_int eStar
  refine ⟨n * d₀, Nat.mul_pos hn hd₀, fun r hr ↦ ?_⟩
  choose m hm using fun i ↦ hr ⟨(n : F) * e i, hn_int i⟩
  have hnr : (n : F) * r = ∑ i, (m i : ℚ) • eStar i := by
    have hrepr := (eStar.sum_repr ((n : F) * r)).symm
    have heq (i) : eStar.repr ((n : F) * r) i = (m i : ℚ) := by
      have hsymm : (Algebra.traceForm ℚ F).IsSymm := ⟨fun x y ↦ by simp [Algebra.traceForm_apply, mul_comm]⟩
      have happly := congrArg (fun x ↦ (Algebra.traceForm ℚ F) (e i) x) hrepr
      dsimp only [eStar] at happly
      simp only [map_sum, map_smul, smul_eq_mul,
        LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate ℚ F) hsymm] at happly
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (fun h ↦ absurd (Finset.mem_univ i) h)] at happly
      simp only [↓reduceIte, mul_one] at happly
      have htr : (Algebra.traceForm ℚ F) (e i) ((n : F) * r) = (m i : ℚ) := by
        simpa [Algebra.traceForm_apply, mul_comm (n : F) (e i), mul_assoc] using hm i
      exact happly.symm.trans htr
    simpa [heq] using hrepr
  rw [show ((n * d₀ : ℕ) : F) * r = ∑ i, (m i : F) * ((d₀ : F) * eStar i) by
    calc ((n * d₀ : ℕ) : F) * r = (d₀ : F) * ((n : F) * r) := by push_cast; ring
      _ = (d₀ : F) * ∑ i, (m i : ℚ) • eStar i := by rw [hnr]
      _ = ∑ i, (m i : F) * ((d₀ : F) * eStar i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Rat.smul_def]; ring]
  exact IsIntegral.sum _ fun i _ ↦ (isIntegral_intCast (m i)).mul (hd₀_int i)

lemma trace_eq_sum_realEmb (u : F) :
    (Algebra.trace ℚ F u : ℝ) = ∑ τ : InfinitePlace F, realEmb τ u := by
  have hC : ((Algebra.trace ℚ F u : ℚ) : ℂ) = ((∑ τ : InfinitePlace F, realEmb τ u : ℝ) : ℂ) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ F u), _root_.trace_eq_sum_embeddings (L := F) ℂ (x := u),
      ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ u) (fun σ : F →ₐ[ℚ] ℂ ↦ σ u) (fun _ ↦ rfl),
      ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ ↦ φ u), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hcard : (Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by
      rw [InfinitePlace.card_filter_mk_eq, IsTotallyReal.mult_eq]
    have hmem : w.embedding ∈ Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w := by simp
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun y hy ↦ Finset.card_le_one.mp hcard.le y hy _ hmem⟩,
      Finset.sum_singleton, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]
    rfl
  exact_mod_cast hC

lemma prod_abs_realEmb_eq_abs_norm (z : F) :
    ∏ τ : InfinitePlace F, |realEmb τ z| = |(Algebra.norm ℚ z : ℝ)| := by
  have hτ (τ : InfinitePlace F) : |realEmb τ z| = τ z ^ InfinitePlace.mult τ := by
    rw [NumberField.IsTotallyReal.mult_eq, pow_one, ← Real.norm_eq_abs]
    exact InfinitePlace.norm_embedding_of_isReal (NumberField.IsTotallyReal.isReal τ) z
  simp_rw [hτ, InfinitePlace.prod_eq_abs_norm z, Rat.cast_abs]

omit [NumberField.IsTotallyReal F] in
lemma norm_locField_le_one_of_mem_Ô {u : (New.𝔸f F)ˣ} (hu : u.val ∈ New.Ô F) (w : New.FinPlace F) :
    ‖u.val w‖ ≤ 1 := by
  rw [New.norm_locField_eq_q_zpow (New.idele_inv_apply_and_ne_zero w u).2]
  have hlog : (Valued.v (u.val w)).log ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_zero,
      WithZero.exp_log ((Valuation.ne_zero_iff _).mpr (New.idele_inv_apply_and_ne_zero w u).2)]
    exact New.mem_Ô.mp hu w
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast w.one_le_q) hlog

omit [NumberField.IsTotallyReal F] in
lemma finIdeleAbs_le_one_of_mem_Ô {u : (New.𝔸f F)ˣ} (hu : u.val ∈ New.Ô F) :
    New.finIdeleAbs u ≤ 1 := by
  rw [New.finIdeleAbs_apply]
  have hfin : (Function.mulSupport fun w ↦ ‖u.val w‖).Finite :=
    (New.finite_setOf_valued_val_ne_one u).subset fun w hw h ↦ by
      apply hw; dsimp only
      rw [New.norm_locField_eq_q_zpow (New.idele_inv_apply_and_ne_zero w u).2, h, WithZero.log_one, zpow_zero]
  rw [finprod_eq_prod _ hfin]
  exact Finset.prod_le_one₀ (fun w _ ↦ norm_nonneg _) fun w _ ↦ norm_locField_le_one_of_mem_Ô hu w

lemma finIdeleAbs_natCast_eq (N : ℕ) (hN : 0 < N) :
    New.finIdeleAbs (New.isUnit_natCast_finAdele (E := F) hN.ne').unit =
      (N : ℝ) ^ (-(Fintype.card (InfinitePlace F) : ℤ)) := by
  let uN : Fˣ := Units.mk0 (N : F) (Nat.cast_ne_zero.mpr hN.ne')
  have hu_eq : (New.isUnit_natCast_finAdele (E := F) hN.ne').unit = New.principalIdele uN := Units.ext (by simp [uN])
  rw [hu_eq, New.finIdeleAbs_principalIdele, show Algebra.norm ℚ (uN : F) = (N : ℚ) ^ Module.finrank ℚ F by
    simpa [uN] using Algebra.norm_algebraMap (R := ℚ) (S := F) (N : ℚ)]
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := F))
  rw [← hcard]; push_cast; rw [abs_of_nonneg (by positivity), zpow_neg, zpow_natCast]

omit [NumberField.IsTotallyReal F] in
lemma valued_nat_mul_inv_le_one_of_finIdeleAbs_gt {c₀ : ℝ} (hc₀ : 0 < c₀)
    {u_c : (New.𝔸f F)ˣ} (hu_c_Ô : u_c.val ∈ New.Ô F) (hc_abs : c₀ < New.finIdeleAbs u_c)
    (w : New.FinPlace F) :
    let B_q : ℕ := Nat.floor c₀⁻¹
    let K_exp : ℕ := Nat.clog 2 (B_q + 1)
    let N_q : ℕ := ∏ k ∈ Finset.Icc 1 B_q, k
    Valued.v ((N_q ^ K_exp : New.LocField w) * (u_c⁻¹).val w) ≤ 1 := by
  classical
  intro B_q K_exp N_q
  have hN_q : 0 < N_q := Finset.prod_pos fun k hk ↦ (Finset.mem_Icc.mp hk).1
  have hw_norm : c₀ ≤ ‖u_c.val w‖ := by
    rw [New.finIdeleAbs_apply] at hc_abs
    let S : Finset (New.FinPlace F) := insert w (New.finite_setOf_valued_val_ne_one u_c).toFinset
    have hsupp : Function.mulSupport (fun v ↦ ‖u_c.val v‖) ⊆ S := fun v hv ↦ Finset.mem_insert_of_mem
      ((New.finite_setOf_valued_val_ne_one u_c).mem_toFinset.mpr fun h1 ↦ by
        apply hv; dsimp only
        rw [New.norm_locField_eq_q_zpow (New.idele_inv_apply_and_ne_zero v u_c).2, h1, WithZero.log_one, zpow_zero])
    calc c₀ ≤ ∏ᶠ v, ‖u_c.val v‖ := hc_abs.le
      _ = ∏ v ∈ S, ‖u_c.val v‖ := finprod_eq_prod_of_mulSupport_subset _ hsupp
      _ = ‖u_c.val w‖ * ∏ v ∈ S.erase w, ‖u_c.val v‖ := (Finset.mul_prod_erase S _ (Finset.mem_insert_self w _)).symm
      _ ≤ ‖u_c.val w‖ * 1 := mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦ norm_locField_le_one_of_mem_Ô hu_c_Ô v) (norm_nonneg _)
      _ = ‖u_c.val w‖ := mul_one _
  by_cases hv1 : Valued.v (u_c.val w) = 1
  · have hNq_le : Valued.v (N_q ^ K_exp : New.LocField w) ≤ 1 := by
      simpa using New.mem_Ô.mp (New.coe_mem_Ô ((N_q ^ K_exp : ℕ) : 𝓞 F)) w
    rw [map_mul, (New.idele_inv_apply_and_ne_zero w u_c).1, map_inv₀, hv1, inv_one, mul_one]; exact hNq_le
  · have hv_lt : Valued.v (u_c.val w) < 1 := lt_of_le_of_ne (New.mem_Ô.mp hu_c_Ô w) hv1
    have hlog_neg : (Valued.v (u_c.val w)).log < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_zero,
        WithZero.exp_log ((Valuation.ne_zero_iff _).mpr (New.idele_inv_apply_and_ne_zero w u_c).2)]
      exact hv_lt
    let k : ℕ := (-(Valued.v (u_c.val w)).log).toNat
    have hk_eq : (Valued.v (u_c.val w)).log = -(k : ℤ) := by omega
    have hk_pos : 1 ≤ k := by omega
    have hnorm_eq : ‖u_c.val w‖ = ((w.q : ℝ) ^ k)⁻¹ := by
      rw [New.norm_locField_eq_q_zpow (New.idele_inv_apply_and_ne_zero w u_c).2, hk_eq, zpow_neg, zpow_natCast]
    have hq_le : w.q ≤ B_q := Nat.le_floor <| by
      have h1 : (w.q : ℝ) ≤ (w.q : ℝ) ^ k := le_self_pow₀ (by exact_mod_cast w.one_le_q) (by omega)
      rw [hnorm_eq, le_inv_comm₀ hc₀ (pow_pos (Nat.cast_pos.mpr w.q_pos) k)] at hw_norm
      exact h1.trans hw_norm
    have hk_le : k ≤ K_exp := by
      have h2k : (2 : ℝ) ^ k ≤ (w.q : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast w.one_lt_q) k
      have hc_lt : (w.q : ℝ) ^ k < 2 ^ K_exp := by
        rw [hnorm_eq, le_inv_comm₀ hc₀ (pow_pos (Nat.cast_pos.mpr w.q_pos) k)] at hw_norm
        exact hw_norm.trans_lt ((Nat.lt_floor_add_one c₀⁻¹).trans_le (by exact_mod_cast Nat.le_pow_clog (by decide) _))
      exact Nat.pow_lt_pow_iff_right (by decide : 1 < 2) |>.mp (by exact_mod_cast h2k.trans_lt hc_lt) |>.le
    have hNq_mem : (N_q : 𝓞 F) ∈ w.asIdeal := by
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun t : ℕ ↦ t) (Finset.mem_Icc.mpr ⟨w.one_le_q, hq_le⟩)
      rw [show (N_q : 𝓞 F) = (w.q : 𝓞 F) * (m : 𝓞 F) from by exact_mod_cast hm]
      exact w.asIdeal.mul_mem_right _ (Ideal.absNorm_mem w.asIdeal)
    have hv_Nq : Valued.v (N_q : New.LocField w) ≤ WithZero.exp (-1 : ℤ) := by
      have hlt1 : Valued.v (algebraMap F (New.LocField w) (N_q : 𝓞 F)) < 1 := by
        rw [New.v_algebraMap_eq_intValuation, IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
        exact hNq_mem
      have hN_ne : Valued.v (N_q : New.LocField w) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hN_q.ne')
      have hlt2 : WithZero.exp (Valued.v (N_q : New.LocField w)).log < 1 := by
        simpa [WithZero.exp_log hN_ne] using hlt1
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt2
      rw [← WithZero.exp_log hN_ne, WithZero.exp_le_exp]; omega
    have hu_ne : Valued.v (u_c.val w) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (New.idele_inv_apply_and_ne_zero w u_c).2
    rw [map_mul, map_pow, (New.idele_inv_apply_and_ne_zero w u_c).1, map_inv₀]
    conv_lhs => rw [← WithZero.exp_log hu_ne, hk_eq, ← WithZero.exp_neg, neg_neg]
    calc Valued.v (N_q : New.LocField w) ^ K_exp * WithZero.exp (k : ℤ)
        ≤ (WithZero.exp (-1 : ℤ)) ^ K_exp * WithZero.exp (k : ℤ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left' hv_Nq _) bot_le
      _ = WithZero.exp (-(K_exp : ℤ) + (k : ℤ)) := by
          rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; simp
      _ ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega

end QuatFundSetAux
end Lib.HilbertGalois.Carayol
