module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.Adelic.Adeles.AdditiveCharacter
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units

/-!
# Adelic topology and compact-open unit groups of quaternion orders

Establishes the topological ring structure on `D.AdelicRing` and proves that for any global order
`𝒪 : D.QuatOrder`, its finite-adelic unit group `D.adelicOrderUnits 𝒪` is both open and compact in
`D.QuatAdelic`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

def quatHomeo (D : QuatAlg F) : D.AdelicRing ≃ₜ (Fin 4 → New.𝔸f F) where
  toEquiv := QuaternionAlgebra.equivTuple _ _ _
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _)

lemma continuous_iff_quat {X : Type*} [TopologicalSpace X] {D : QuatAlg F} {f : X → D.AdelicRing} :
    Continuous f ↔ Continuous (fun x ↦ (f x).re) ∧ Continuous (fun x ↦ (f x).imI) ∧
      Continuous (fun x ↦ (f x).imJ) ∧ Continuous (fun x ↦ (f x).imK) := by
  rw [(quatHomeo D).isEmbedding.continuous_iff, continuous_pi_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

lemma isTopologicalRing_adelicRing (D : QuatAlg F) : IsTopologicalRing D.AdelicRing := by
  obtain ⟨h0, h1, h2, h3⟩ := continuous_iff_quat.mp (continuous_id : Continuous (id : D.AdelicRing → _))
  exact {
    continuous_add := continuous_iff_quat.mpr (by simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]; refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop)
    continuous_neg := continuous_iff_quat.mpr (by simp only [QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
      QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg]; refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop)
    continuous_mul := continuous_iff_quat.mpr (by simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, add_zero]; refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop) }

lemma continuousSMul_adelicRing (D : QuatAlg F) : ContinuousSMul (New.𝔸f F) D.AdelicRing := by
  obtain ⟨h0, h1, h2, h3⟩ := continuous_iff_quat.mp (continuous_id : Continuous (id : D.AdelicRing → _))
  refine ⟨continuous_iff_quat.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul] <;> fun_prop

def adelicOrder (D : QuatAlg F) (𝒪 : D.QuatOrder) : Subring D.AdelicRing where
  carrier := {x | ∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v}
  mul_mem' ha hb v := by rw [map_mul]; exact Subring.mul_mem _ (ha v) (hb v)
  one_mem' v := by rw [map_one]; exact Subring.one_mem _
  add_mem' ha hb v := by rw [map_add]; exact Subring.add_mem _ (ha v) (hb v)
  zero_mem' v := by rw [map_zero]; exact Subring.zero_mem _
  neg_mem' ha v := by rw [map_neg]; exact Subring.neg_mem _ (ha v)

private lemma quatMap_smul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a b : R} (r : R) (x : ℍ[R, a, b]) : quatMap φ (r • x) = φ r • quatMap φ x := by
  ext <;> simp [quatMap]

private lemma quatMap_evalAt_smul_mem (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    {r : New.𝔸f F} (hr : r ∈ New.Ô F) {q : D.Carrier} (hq : q ∈ 𝒪.carrier) :
    quatMap (New.evalAt v) (r • quatMap (algebraMap F (New.𝔸f F)) q) ∈ D.localOrder 𝒪 v := by
  rw [quatMap_smul, Algebra.smul_def]
  exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨⟨New.evalAt v r, New.mem_Ô.1 hr v⟩, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨q, hq, rfl⟩))

private lemma exists_denom_basis_mem (D : QuatAlg F) (𝒪 : D.QuatOrder) :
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

private lemma localOrder_mem_iff_span (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    (s : Finset D.Carrier) (hs_mem : ∀ x ∈ s, x ∈ 𝒪.carrier)
    (hs_fg : ∀ x ∈ 𝒪.carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier))
    {z : D.atFinPlace v} (hz : z ∈ D.localOrder 𝒪 v) :
    ∃ c : s → New.LocInt v, z = ∑ y : s, (c y : New.LocField v) • quatMap (algebraMap F (New.LocField v)) y := by
  let φ : F →+* New.LocField v := algebraMap F (New.LocField v)
  have hcoe (r : 𝓞 F) : φ (r : F) = ((algebraMap (𝓞 F) (New.LocInt v) r : New.LocInt v) : New.LocField v) :=
    (IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField v) r).symm
  let S : Subring (D.atFinPlace v) :=
    { carrier := {w | ∃ c : s → New.LocInt v, w = ∑ y : s, (c y : New.LocField v) • quatMap φ y}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := by
        obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
        refine ⟨fun y ↦ algebraMap (𝓞 F) (New.LocInt v) (c y), ?_⟩
        have hc' := congrArg (quatMap φ) hc; rw [map_one, map_sum] at hc'
        exact hc'.trans (Finset.sum_congr rfl fun y _ ↦ by rw [quatMap_smul, hcoe])
      add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by simp [add_smul]⟩
      neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by simp⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        choose d hd using fun y₁ y₂ : s ↦ hs_fg (y₁.1 * y₂.1) (𝒪.carrier.mul_mem (hs_mem y₁.1 y₁.2) (hs_mem y₂.1 y₂.2))
        refine ⟨fun y ↦ ∑ y₁ : s, ∑ y₂ : s, c₁ y₁ * c₂ y₂ * algebraMap (𝓞 F) (New.LocInt v) (d y₁ y₂ y), ?_⟩
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul, ← map_mul]
        have hstep (y₁ y₂ : s) : ((c₁ y₁ : New.LocField v) * (c₂ y₂ : New.LocField v)) • quatMap φ (y₁.1 * y₂.1) =
            ∑ y : s, ((c₁ y₁ * c₂ y₂ * algebraMap (𝓞 F) (New.LocInt v) (d y₁ y₂ y) : New.LocInt v) : New.LocField v) • quatMap φ y := by
          rw [hd y₁ y₂, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [quatMap_smul, hcoe, smul_smul]; push_cast; rw [mul_assoc]
        simp_rw [hstep]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext y₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_; push_cast; simp_rw [Finset.sum_smul]; exact Finset.sum_comm }
  have hsub : D.localOrder 𝒪 v ≤ S := Subring.closure_le.mpr fun w hw ↦ by
    rcases hw with ⟨r, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
      refine ⟨fun y ↦ r * algebraMap (𝓞 F) (New.LocInt v) (c y), ?_⟩
      have hc' := congrArg (quatMap φ) hc; rw [map_one, map_sum] at hc'
      rw [show (algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v)) r =
          (r : New.LocField v) • (1 : D.atFinPlace v) by ext <;> simp, hc', Finset.smul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [quatMap_smul, hcoe, smul_smul]; push_cast; rfl
    · obtain ⟨c, hc⟩ := hs_fg a ha; refine ⟨fun y ↦ algebraMap (𝓞 F) (New.LocInt v) (c y), ?_⟩
      have hc' := congrArg (quatMap φ) hc; rw [map_sum] at hc'
      exact hc'.trans (Finset.sum_congr rfl fun y _ ↦ by rw [quatMap_smul, hcoe])
  exact hsub hz

private lemma adelicOrder_eq_span (D : QuatAlg F) (𝒪 : D.QuatOrder) (s : Finset D.Carrier)
    (hs_mem : ∀ x ∈ s, x ∈ 𝒪.carrier) (hs_fg : ∀ x ∈ 𝒪.carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier)) :
    (adelicOrder D 𝒪 : Set D.AdelicRing) =
      {x | ∃ c : s → New.Ô F, x = ∑ y : s, (c y : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) y.1} := by
  classical
  ext x; constructor
  · intro hx; obtain ⟨d, hd, h₀, h₁, h₂, h₃⟩ := exists_denom_basis_mem D 𝒪
    let b : Fin 4 → D.Carrier := ![⟨d, 0, 0, 0⟩, ⟨0, d, 0, 0⟩, ⟨0, 0, d, 0⟩, ⟨0, 0, 0, d⟩]
    have hb_mem : ∀ i, b i ∈ 𝒪.carrier := fun i ↦ by fin_cases i <;> assumption
    let dinv : New.𝔸f F := algebraMap F (New.𝔸f F) (d : F)⁻¹
    let α : Fin 4 → New.𝔸f F := fun i ↦ dinv * quatHomeo D x i
    have hx_eq : x = ∑ i : Fin 4, α i • quatMap (algebraMap F (New.𝔸f F)) (b i) := by
      have hmul : algebraMap F (New.𝔸f F) (d : F) * dinv = 1 := by rw [← map_mul, mul_inv_cancel₀ (by exact_mod_cast hd), map_one]
      ext <;> simp [b, α, quatHomeo, Fin.sum_univ_four, quatMap, Algebra.smul_def, ← mul_assoc, mul_comm _ (algebraMap F (New.𝔸f F) (d : F)), hmul]
    have hfin : Set.Finite {v : New.FinPlace F | ∃ i : Fin 4, (α i) v ∉ New.LocInt v} := by
      rw [show {v : New.FinPlace F | ∃ i : Fin 4, (α i) v ∉ New.LocInt v} = ⋃ i : Fin 4, {v | (α i) v ∉ New.LocInt v} by ext; simp]
      exact Set.finite_iUnion fun i ↦ Filter.eventually_cofinite.mp (α i).property
    let T : Finset (New.FinPlace F) := hfin.toFinset; let eT : New.𝔸f F := 1 - ∑ v ∈ T, New.singleAdele v 1
    have hsum_eval (w : New.FinPlace F) : (∑ v ∈ T, New.singleAdele v (1 : New.LocField v)) w = if w ∈ T then 1 else 0 := by
      rw [show (∑ v ∈ T, New.singleAdele v (1 : New.LocField v)) w = ∑ v ∈ T, (New.singleAdele v (1 : New.LocField v)) w by
        rw [← New.evalAt_apply, map_sum]; rfl]
      split_ifs with hw
      · rw [Finset.sum_eq_single_of_mem w hw fun v _ hv ↦ New.singleAdele_of_ne hv.symm 1, New.singleAdele_same]
      · exact Finset.sum_eq_zero fun v hv ↦ New.singleAdele_of_ne (ne_of_mem_of_not_mem hv hw).symm 1
    have heT_α : ∀ i, eT * α i ∈ New.Ô F := fun i ↦ New.mem_Ô.mpr fun v ↦ by
      rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
      change (1 - (∑ w ∈ T, New.singleAdele w (1 : New.LocField w)) v) * (α i) v ∈ New.LocInt v
      rw [hsum_eval v]; by_cases hv : v ∈ T
      · simp [hv]
      · simp only [hv, ↓reduceIte, sub_zero, one_mul]; by_contra hnot; exact hv (hfin.mem_toFinset.mpr ⟨i, hnot⟩)
    choose bi_c hbi using fun i : Fin 4 ↦ hs_fg (b i) (hb_mem i)
    let c₀ : s → New.Ô F := fun y ↦ ∑ i : Fin 4, ⟨eT * α i, heT_α i⟩ * algebraMap (𝓞 F) (New.Ô F) (bi_c i y)
    have heT_x : eT • x = ∑ y : s, (c₀ y : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) y.1 := by
      rw [hx_eq, Finset.smul_sum]; simp_rw [smul_smul]
      conv_lhs => arg 2; ext i; rw [hbi i, map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [c₀]; push_cast; simp_rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [quatMap_smul, smul_smul, New.coe_algebraMap_Ô]
    choose cv hcv using fun v : T ↦ localOrder_mem_iff_span D 𝒪 v.1 s hs_mem hs_fg (hx v.1)
    let c₁ : T → s → New.Ô F := fun v y ↦ ⟨New.singleAdele v.1 (cv v y : New.LocField v.1),
      New.mem_Ô.mpr fun w ↦ by
        rw [← HeightOneSpectrum.mem_adicCompletionIntegers]
        by_cases hw : w = v.1
        · subst hw; rw [New.singleAdele_same]; exact (cv v y).2
        · rw [New.singleAdele_of_ne hw]; exact zero_mem _⟩
    have hsingle_x (v : T) : (New.singleAdele v.1 (1 : New.LocField v.1)) • x =
        ∑ y : s, (c₁ v y : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) y.1 := by
      have hw (w : New.FinPlace F) : quatMap (New.evalAt w) ((New.singleAdele v.1 (1 : New.LocField v.1)) • x) =
          quatMap (New.evalAt w) (∑ y : s, (c₁ v y : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) y.1) := by
        by_cases h : w = v.1
        · subst h; rw [quatMap_smul, show New.evalAt v.1 (New.singleAdele v.1 (1 : New.LocField v.1)) = 1 from New.singleAdele_same v.1 1,
            one_smul, hcv v, map_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [quatMap_smul, show New.evalAt v.1 (c₁ v y : New.𝔸f F) = cv v y from New.singleAdele_same v.1 _]; rfl
        · rw [quatMap_smul, show New.evalAt w (New.singleAdele v.1 (1 : New.LocField v.1)) = 0 from New.singleAdele_of_ne h 1, zero_smul, map_sum]
          symm; exact Finset.sum_eq_zero fun y _ ↦ by rw [quatMap_smul, show New.evalAt w (c₁ v y : New.𝔸f F) = 0 from New.singleAdele_of_ne h _, zero_smul]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (ext1 w; (first
        | exact congrArg QuaternionAlgebra.re (hw w)
        | exact congrArg QuaternionAlgebra.imI (hw w)
        | exact congrArg QuaternionAlgebra.imJ (hw w)
        | exact congrArg QuaternionAlgebra.imK (hw w)))
    refine ⟨c₀ + ∑ v : T, c₁ v, ?_⟩
    have hx_decomp : x = eT • x + ∑ v : T, (New.singleAdele v.1 (1 : New.LocField v.1)) • x := by
      rw [← Finset.sum_smul, ← add_smul, Finset.sum_coe_sort T (fun v ↦ New.singleAdele v (1 : New.LocField v))]; dsimp only [eT]; rw [sub_add_cancel, one_smul]
    rw [hx_decomp, heT_x]; simp_rw [hsingle_x, Pi.add_apply, Finset.sum_apply]; push_cast
    simp_rw [add_smul, Finset.sum_add_distrib, Finset.sum_smul]; rw [Finset.sum_comm]
  · rintro ⟨c, rfl⟩ v
    change quatMap (New.evalAt v) (∑ y : s, (c y : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) y.1) ∈ D.localOrder 𝒪 v
    rw [map_sum]; exact Subring.sum_mem _ fun y _ ↦ quatMap_evalAt_smul_mem D 𝒪 v (c y).property (hs_mem y.1 y.2)

/-- The finite-adelic unit group `adelicOrderUnits 𝒪` of any order `𝒪` is open in `D.QuatAdelic`. -/
theorem QuatAlg.isOpen_adelicOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    IsOpen (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
  have heq : (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) = ((adelicOrder D 𝒪).toSubmonoid.units : Set D.QuatAdelic) := by
    ext g; change (∀ v : New.FinPlace F, _ ∈ D.localOrder 𝒪 v ∧ _ ∈ D.localOrder 𝒪 v) ↔ _; exact forall_and
  rw [heq]; refine Submonoid.isOpen_units ?_
  let := isTopologicalRing_adelicRing D
  obtain ⟨d, hd, h₀, h₁, h₂, h₃⟩ := exists_denom_basis_mem D 𝒪
  let b : Fin 4 → D.Carrier := ![⟨d, 0, 0, 0⟩, ⟨0, d, 0, 0⟩, ⟨0, 0, d, 0⟩, ⟨0, 0, 0, d⟩]
  have hb_mem : ∀ i, b i ∈ 𝒪.carrier := fun i ↦ by fin_cases i <;> assumption
  let dinv : New.𝔸f F := algebraMap F (New.𝔸f F) (d : F)⁻¹
  let U : Set D.AdelicRing := ⋂ i : Fin 4, (fun x ↦ dinv * quatHomeo D x i) ⁻¹' (New.Ô F : Set (New.𝔸f F))
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    New.isOpen_Ô.preimage (continuous_const.mul ((continuous_apply i).comp (quatHomeo D).continuous))
  refine (adelicOrder D 𝒪).toAddSubgroup.isOpen_of_mem_nhds (g := 0) (Filter.mem_of_superset (hU_open.mem_nhds
    (Set.mem_iInter.mpr fun i ↦ by
      have : quatHomeo D 0 i = 0 := by fin_cases i <;> rfl
      rw [Set.mem_preimage, this, mul_zero]; exact zero_mem _)) fun x hx v ↦ ?_)
  have hx_eq : x = ∑ i : Fin 4, (dinv * quatHomeo D x i) • quatMap (algebraMap F (New.𝔸f F)) (b i) := by
    have hmul : algebraMap F (New.𝔸f F) (d : F) * dinv = 1 := by rw [← map_mul, mul_inv_cancel₀ (by exact_mod_cast hd), map_one]
    ext <;> simp [b, quatHomeo, Fin.sum_univ_four, quatMap, Algebra.smul_def, ← mul_assoc, mul_comm _ (algebraMap F (New.𝔸f F) (d : F)), hmul]
  change quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v; rw [hx_eq, map_sum]
  exact Subring.sum_mem _ fun i _ ↦ quatMap_evalAt_smul_mem D 𝒪 v (Set.mem_iInter.mp hx i) (hb_mem i)

/-- The finite-adelic unit group `adelicOrderUnits 𝒪` of any order `𝒪` is compact in `D.QuatAdelic`. -/
theorem QuatAlg.isCompact_adelicOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder) :
    IsCompact (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) := by
  let := (quatHomeo D).isEmbedding.t2Space; let := isTopologicalRing_adelicRing D
  let := continuousSMul_adelicRing D
  have heq : (D.adelicOrderUnits 𝒪 : Set D.QuatAdelic) = ((adelicOrder D 𝒪).toSubmonoid.units : Set D.QuatAdelic) := by
    ext g; change (∀ v : New.FinPlace F, _ ∈ D.localOrder 𝒪 v ∧ _ ∈ D.localOrder 𝒪 v) ↔ _; exact forall_and
  rw [heq]; refine Submonoid.units_isCompact ?_
  change IsCompact (adelicOrder D 𝒪 : Set D.AdelicRing)
  obtain ⟨s, hs_mem, hs_fg⟩ := 𝒪.exists_fg; rw [adelicOrder_eq_span D 𝒪 s hs_mem hs_fg]
  have : CompactSpace (New.Ô F) := isCompact_iff_compactSpace.mp New.isCompact_Ô
  have hcont : Continuous (fun c : s → New.Ô F ↦ ∑ y : s, (c y : New.𝔸f F) • quatMap (algebraMap F (New.𝔸f F)) y.1) := by fun_prop
  convert isCompact_range hcont using 1; ext; simp [eq_comm]

end Lib.HilbertGalois
