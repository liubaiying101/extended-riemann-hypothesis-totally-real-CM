module

public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.QuatAdelicTopology
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Hecke operator invariance, finiteness, and commutation on `DefiniteQuatFormsChar`

Operator-level properties of `quatHeckeOp` on definite quaternionic forms:
* `isCompact_of_isOpen_le_adelicOrderUnits`, `finite_decompQuotient_of_isOpen_le`: open compact
  level subgroups `K ≤ D.adelicOrderUnits 𝒪` are compact and have finite `DecompQuotient K K g`;
* `quatHeckeOp_mem_definiteQuatFormsChar`: `quatHeckeOp g K` preserves `DefiniteQuatFormsChar`;
* `quatHeckeOp_mul_left_mem`: left multiplication by `k₀ ∈ K` leaves `quatHeckeOp g K` unchanged;
* `quatHeckeOp_comm_of_ne`: Hecke operators at distinct finite places commute when `K` splits off
  their local factors;
* `diagAtPlace_diag_eq_scalarAdelic`: `diag(a, a)` at `v` equals `D.scalarAdelic (locIdele v a)`.
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section Helpers

variable {F : Type} [Field F] [NumberField F]

private lemma evalAt_singleQuatUnit_self (D : QuatAlg F) (v : New.FinPlace F)
    (u : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v u) = u :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)

private lemma evalAt_singleQuatUnit_ne (D : QuatAlg F) {v w : New.FinPlace F} (hw : w ≠ v)
    (u : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v u) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [hw])
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [hw])

private lemma eq_of_forall_evalAt (D : QuatAlg F) {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

private lemma commute_singleQuatUnit_of_evalAt_eq_one (D : QuatAlg F) {v : New.FinPlace F}
    {k : D.QuatAdelic} (hk : D.evalAt v k = 1) (u : (D.atFinPlace v)ˣ) :
    Commute k (D.singleQuatUnit v u) :=
  eq_of_forall_evalAt D fun w ↦ by
    by_cases hw : w = v
    · subst hw; simp [hk, evalAt_singleQuatUnit_self]
    · simp [evalAt_singleQuatUnit_ne D hw]

private lemma quatHeckeOp_right_inv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    (hfin : Finite (DoubleCoset.DecompQuotient K K g))
    {f : D.QuatAdelic → V} (hf : ∀ u ∈ K, ∀ x : D.QuatAdelic, f (x * u) = f x)
    {u : D.QuatAdelic} (hu : u ∈ K) (x : D.QuatAdelic) :
    quatHeckeOp g K f (x * u) = quatHeckeOp g K f x := by
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
    quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : K)) _ _ fun v ↦ ?_
  let S := (ConjAct.toConjAct g • K).subgroupOf K
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul S (⟨u, hu⟩ * v.out)
  have hmk : (QuotientGroup.mk (s := S) (⟨u, hu⟩ * v.out) : DecompQuotient K K g) =
      (⟨u, hu⟩ : K) • v := by
    change (⟨u, hu⟩ : K) • (QuotientGroup.mk (s := S) v.out : DecompQuotient K K g) = _
    rw [QuotientGroup.out_eq']
  rw [hmk] at hn
  have hout : (((⟨u, hu⟩ : K) • v).out : D.QuatAdelic) = u * (v.out : D.QuatAdelic) * n := by
    simpa [Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hn
  have hmul : x * ((((⟨u, hu⟩ : K) • v).out : D.QuatAdelic) * g) =
      (x * u * ((v.out : D.QuatAdelic) * g)) * (g⁻¹ * (n : D.QuatAdelic) * g) := by
    rw [hout]; group
  rw [MulAction.toPerm_apply, hmul]
  exact (hf _ (DoubleCoset.conj_mem_of_stabilizer g n) _).symm

end Helpers

section HeckeOps

variable {F : Type} [Field F] [NumberField F]

/-- Every open subgroup `K ≤ D.adelicOrderUnits 𝒪` is compact in the units topology on
`D.QuatAdelic`. -/
theorem isCompact_of_isOpen_le_adelicOrderUnits (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (K : Subgroup D.QuatAdelic) (hK_open : IsOpen (K : Set D.QuatAdelic))
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) :
    IsCompact (K : Set D.QuatAdelic) := by
  classical
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  let : ContinuousSMul (New.𝔸f F) D.AdelicRing := continuousSMul_quatAdelicRing D
  obtain ⟨s, hs_mem, hs_gen⟩ := 𝒪.exists_fg
  let coord : s × Fin 4 → New.𝔸f F := fun ⟨y, i⟩ ↦ match i with
    | 0 => algebraMap F (New.𝔸f F) y.1.re
    | 1 => algebraMap F (New.𝔸f F) y.1.imI
    | 2 => algebraMap F (New.𝔸f F) y.1.imJ
    | 3 => algebraMap F (New.𝔸f F) y.1.imK
  obtain ⟨M, hM, hM_mem⟩ := New.exists_forall_mul_mem_Ô coord
  have hM_local (v : New.FinPlace F) (z : D.atFinPlace v) (hz : z ∈ D.localOrder 𝒪 v) :
      Valued.v ((M : New.LocField v) * z.re) ≤ 1 ∧
      Valued.v ((M : New.LocField v) * z.imI) ≤ 1 ∧
      Valued.v ((M : New.LocField v) * z.imJ) ≤ 1 ∧
      Valued.v ((M : New.LocField v) * z.imK) ≤ 1 := by
    let φ := algebraMap F (New.LocField v)
    let Av : AddSubgroup (D.atFinPlace v) :=
      { carrier := {x | ∃ c : s → New.LocInt v, x = ∑ y : s, (c y : New.LocField v) • quatMap φ y.1}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
        neg_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [Finset.sum_neg_distrib]⟩ }
    have hsmul : ∀ (r : New.LocInt v) {x : D.atFinPlace v}, x ∈ Av → (r : New.LocField v) • x ∈ Av := by
      rintro r _ ⟨c, rfl⟩; exact ⟨fun y ↦ r * c y, by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Subring.coe_mul, smul_smul]⟩
    have hq_mem : ∀ q ∈ 𝒪.carrier, quatMap φ q ∈ Av := by
      intro q hq; obtain ⟨c, hc⟩ := hs_gen q hq
      refine ⟨fun y ↦ ⟨φ (c y : F), New.mem_LocInt.mpr (by
        rw [New.v_algebraMap_eq_intValuation]; exact intValuation_le_one v (c y))⟩, ?_⟩
      conv_lhs => rw [hc]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ext <;> simp [φ, quatMap, Algebra.smul_def]
    let Sv : Subring (D.atFinPlace v) :=
      { Av with
        one_mem' := by simpa using hq_mem 1 𝒪.carrier.one_mem
        mul_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; rw [Finset.sum_mul]; refine Av.sum_mem fun y₁ _ ↦ ?_; rw [Finset.mul_sum]; refine Av.sum_mem fun y₂ _ ↦ ?_
          rw [show ((c₁ y₁ : New.LocField v) • quatMap φ y₁.1) * ((c₂ y₂ : New.LocField v) • quatMap φ y₂.1) =
            ((c₁ y₁ * c₂ y₂ : New.LocInt v) : New.LocField v) • quatMap φ (y₁.1 * y₂.1) by rw [smul_mul_assoc, mul_smul_comm, smul_smul, Subring.coe_mul, map_mul]]
          exact hsmul _ (hq_mem _ (𝒪.carrier.mul_mem (hs_mem y₁.1 y₁.2) (hs_mem y₂.1 y₂.2))) }
    have hle : D.localOrder 𝒪 v ≤ Sv := Subring.closure_le.mpr (Set.union_subset
      (by
        rintro _ ⟨r, rfl⟩
        have hr1 : algebraMap (New.LocField v) (D.atFinPlace v) (r : New.LocField v) =
            (r : New.LocField v) • 1 := Algebra.algebraMap_eq_smul_one _
        change algebraMap (New.LocField v) (D.atFinPlace v) (r : New.LocField v) ∈ Av
        rw [hr1]; exact hsmul r (by simpa using hq_mem 1 𝒪.carrier.one_mem))
      (by rintro _ ⟨q, hq, rfl⟩; exact hq_mem q hq))
    obtain ⟨c, hc⟩ := hle hz
    have hcoord_mem : ∀ (g : s → New.LocField v), (∀ y : s, (M : New.LocField v) * g y ∈ New.LocInt v) →
        Valued.v ((M : New.LocField v) * ∑ y : s, (c y : New.LocField v) * g y) ≤ 1 := fun g hg ↦ by
      rw [Finset.mul_sum]; refine New.mem_LocInt.mp ((New.LocInt v).sum_mem fun y _ ↦ ?_)
      rw [show (M : New.LocField v) * ((c y : New.LocField v) * g y) = (c y : New.LocField v) * ((M : New.LocField v) * g y) by ring]
      exact mul_mem (c y).prop (hg y)
    have hsum_re (f : s → D.atFinPlace v) : (∑ y : s, f y).re = ∑ y : s, (f y).re :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    have hsum_imI (f : s → D.atFinPlace v) : (∑ y : s, f y).imI = ∑ y : s, (f y).imI :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    have hsum_imJ (f : s → D.atFinPlace v) : (∑ y : s, f y).imJ = ∑ y : s, (f y).imJ :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    have hsum_imK (f : s → D.atFinPlace v) : (∑ y : s, f y).imK = ∑ y : s, (f y).imK :=
      Finset.univ.induction_on (by simp) fun a t ha ih ↦ by simp [ha, ih]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc, hsum_re]; exact hcoord_mem (fun y ↦ φ y.1.re) fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 0)) v)
    · rw [hc, hsum_imI]; exact hcoord_mem (fun y ↦ φ y.1.imI) fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 1)) v)
    · rw [hc, hsum_imJ]; exact hcoord_mem (fun y ↦ φ y.1.imJ) fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 2)) v)
    · rw [hc, hsum_imK]; exact hcoord_mem (fun y ↦ φ y.1.imK) fun y ↦ New.mem_LocInt.mpr (New.mem_Ô.mp (hM_mem (y, 3)) v)
  let e := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  let Λ₀ : Set D.AdelicRing := e.symm '' (Set.univ.pi fun _ ↦ (New.Ô F : Set (New.𝔸f F)))
  have he_symm_cont : Continuous e.symm := continuous_induced_rng.mpr (by change Continuous fun x : Fin 4 → New.𝔸f F ↦ e (e.symm x); simp only [Equiv.apply_symm_apply]; exact continuous_id)
  let c : (New.𝔸f F)ˣ := (New.isUnit_natCast_finAdele hM).unit
  let T : Set D.AdelicRing := (fun x : D.AdelicRing ↦ ((c⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) • x) '' Λ₀
  have hT : IsCompact T := ((isCompact_univ_pi fun _ ↦ New.isCompact_Ô).image he_symm_cont).image (continuous_const_smul _)
  have hC := isCompact_quatAdelic_setOf D hT hT one_ne_zero
  have hmem_T : ∀ x : D.AdelicRing, (∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v) → x ∈ T := fun x hx ↦ by
    refine ⟨(c : New.𝔸f F) • x, ⟨e ((c : New.𝔸f F) • x), ?_, e.symm_apply_apply _⟩, ?_⟩
    · intro i _; fin_cases i <;> simp only [e, QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, SetLike.mem_coe, New.mem_Ô] <;> intro v
      · exact (hM_local v _ (hx v)).1
      · exact (hM_local v _ (hx v)).2.1
      · exact (hM_local v _ (hx v)).2.2.1
      · exact (hM_local v _ (hx v)).2.2.2
    · change ((c⁻¹ : (New.𝔸f F)ˣ) : New.𝔸f F) • ((c : (New.𝔸f F)ˣ) : New.𝔸f F) • x = x
      rw [← smul_assoc, smul_eq_mul, Units.inv_mul, one_smul]
  refine hC.of_isClosed_subset (K.isClosed_of_isOpen hK_open) fun u hu ↦
    ⟨by simpa using hmem_T u fun v ↦ (hK_le hu v).1, hmem_T (u⁻¹ : D.QuatAdelic) fun v ↦ (hK_le hu v).2⟩

/-- For an open subgroup `K ≤ D.adelicOrderUnits 𝒪` and any `g : D.QuatAdelic`, the decomposition
quotient `DecompQuotient K K g` is finite (so `quatHeckeOp g K` is a finite sum). -/
theorem finite_decompQuotient_of_isOpen_le (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (K : Subgroup D.QuatAdelic) (hK_open : IsOpen (K : Set D.QuatAdelic))
    (hK_le : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    Finite (DoubleCoset.DecompQuotient K K g) := by
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  have hcpt : IsCompact (K : Set D.QuatAdelic) :=
    isCompact_of_isOpen_le_adelicOrderUnits D 𝒪 K hK_open hK_le
  have : DiscreteTopology (D.QuatAdelic ⧸ K) := QuotientGroup.discreteTopology hK_open
  have hdc_cpt : IsCompact (doubleCoset g (K : Set D.QuatAdelic) K) :=
    (hcpt.mul isCompact_singleton).mul hcpt
  let img : Set (D.QuatAdelic ⧸ K) :=
    (QuotientGroup.mk : D.QuatAdelic → D.QuatAdelic ⧸ K) ''
      doubleCoset g (K : Set D.QuatAdelic) K
  have himg_fin : img.Finite := (hdc_cpt.image QuotientGroup.continuous_mk).finite_of_discrete
  have : Finite img := himg_fin.to_subtype
  refine Finite.of_injective
    (fun v : DecompQuotient K K g ↦
      (⟨((v.out : D.QuatAdelic) * g : D.QuatAdelic ⧸ K),
        ⟨(v.out : D.QuatAdelic) * g,
          mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K.one_mem, by simp⟩, rfl⟩⟩ : img)) ?_
  intro v₁ v₂ h
  exact mk_out_mul_injective K K g (congrArg Subtype.val h)

/-- Whenever `DecompQuotient K K g` is finite, `quatHeckeOp g K` preserves
`DefiniteQuatFormsChar D k K ω` (local constancy, `Dˣ`-equivariance, `K`-invariance, and central
character `ω`). -/
theorem quatHeckeOp_mem_definiteQuatFormsChar [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (k : ℕ) (K : Subgroup D.QuatAdelic) (ω : (New.𝔸f F)ˣ →* ℂˣ)
    (g : D.QuatAdelic) (hfin : Finite (DoubleCoset.DecompQuotient K K g))
    {f : DefiniteQuatFn D (QuatWeight.parallel k)}
    (hf : f ∈ DefiniteQuatFormsChar D k K ω) :
    quatHeckeOp g K f ∈ DefiniteQuatFormsChar D k K ω := by
  let : ContinuousMul D.AdelicRing := continuousMul_quatAdelicRing D
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  have hsum : quatHeckeOp g K f =
      ∑ v : DecompQuotient K K g, quatRightTranslate ((v.out : D.QuatAdelic) * g) f := by
    rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  have hlc : IsLocallyConstant (quatHeckeOp g K f) := by
    rw [hsum]
    have hadd : ∀ s : Finset (DecompQuotient K K g),
        IsLocallyConstant (∑ v ∈ s, quatRightTranslate ((v.out : D.QuatAdelic) * g) f) := fun s ↦
      Finset.cons_induction (by simp [Finset.sum_empty]; exact IsLocallyConstant.const _)
        (fun a _ _ ih ↦ by
          rw [Finset.sum_cons]
          exact (hf.1.1.comp_continuous (continuous_id.mul continuous_const)).add ih) s
    exact hadd Finset.univ
  have heq : ∀ (γ : D.Carrierˣ) (x : D.QuatAdelic),
      quatHeckeOp g K f (D.diagEmb γ * x) =
        D.weightRep (QuatWeight.parallel k) γ (quatHeckeOp g K f x) := fun γ x ↦ by
    rw [hsum]
    simp only [Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_assoc, hf.1.2.1 γ]
  have hcent : ∀ (z : (New.𝔸f F)ˣ) (x : D.QuatAdelic),
      quatHeckeOp g K f (x * D.scalarAdelic z) = (ω z : ℂ) • quatHeckeOp g K f x := fun z x ↦ by
    rw [hsum]
    simp only [Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcomm : Commute (D.scalarAdelic z) ((v.out : D.QuatAdelic) * g) := by
      ext1; exact Algebra.commutes _ _
    rw [mul_assoc, hcomm.eq, ← mul_assoc, hf.2 z]
  exact ⟨⟨hlc, heq, fun u hu x ↦ quatHeckeOp_right_inv D K g hfin hf.1.2.2 hu x⟩, hcent⟩

/-- On right-`K`-invariant functions, left-multiplying `g` by `k₀ ∈ K` does not change
`quatHeckeOp g K`. -/
theorem quatHeckeOp_mul_left_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : QuatAlg F) (K : Subgroup D.QuatAdelic) {k₀ g : D.QuatAdelic}
    (hk₀ : k₀ ∈ K) (hfin : Finite (DoubleCoset.DecompQuotient K K g))
    {f : D.QuatAdelic → V} (hf : ∀ u ∈ K, ∀ x : D.QuatAdelic, f (x * u) = f x) :
    quatHeckeOp (k₀ * g) K f = quatHeckeOp g K f := by
  let S₂ := (ConjAct.toConjAct g • K).subgroupOf K
  let φ : DecompQuotient K K (k₀ * g) → DecompQuotient K K g :=
    fun v ↦ QuotientGroup.mk (v.out * ⟨k₀, hk₀⟩)
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦ by
    have hq : ((v₁.out * ⟨k₀, hk₀⟩ : K)⁻¹ * (v₂.out * ⟨k₀, hk₀⟩ : K) : K) ∈ S₂ :=
      QuotientGroup.eq.mp h
    have hmem : ((v₁.out : D.QuatAdelic) * (k₀ * g))⁻¹ * ((v₂.out : D.QuatAdelic) * (k₀ * g)) ∈ K := by
      simpa [S₂, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        ConjAct.smul_def, mul_assoc] using hq
    exact mk_out_mul_injective K K (k₀ * g) (QuotientGroup.eq.mpr hmem)
  have hφ_surj : Function.Surjective φ := fun w ↦ by
    let v : DecompQuotient K K (k₀ * g) := QuotientGroup.mk (w.out * ⟨k₀⁻¹, K.inv_mem hk₀⟩)
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct (k₀ * g) • K).subgroupOf K)
      (w.out * ⟨k₀⁻¹, K.inv_mem hk₀⟩)
    have hv_out : (v.out : D.QuatAdelic) = (w.out : D.QuatAdelic) * k₀⁻¹ * n := by
      simpa [v, Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hn
    have hconj := K.inv_mem (DoubleCoset.conj_mem_of_stabilizer (k₀ * g) n)
    refine ⟨v, ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' w]
    refine QuotientGroup.eq.mpr ?_
    simpa [S₂, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def, hv_out, mul_assoc] using hconj
  have : Finite (DecompQuotient K K (k₀ * g)) := Finite.of_injective φ hφ_inj
  let : Fintype (DecompQuotient K K (k₀ * g)) := Fintype.ofFinite _
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  rw [quatHeckeOp, quatHeckeOp, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Fintype.sum_bijective φ ⟨hφ_inj, hφ_surj⟩ _ _ fun v ↦ ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K)
    (v.out * ⟨k₀, hk₀⟩)
  have hout : ((φ v).out : D.QuatAdelic) = (v.out : D.QuatAdelic) * k₀ * n := by
    simpa [φ, Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hn
  ext1 x
  change f (x * ((v.out : D.QuatAdelic) * (k₀ * g))) = f (x * (((φ v).out : D.QuatAdelic) * g))
  rw [show x * (((φ v).out : D.QuatAdelic) * g) =
    (x * ((v.out : D.QuatAdelic) * (k₀ * g))) * (g⁻¹ * (n : D.QuatAdelic) * g) by rw [hout]; group,
    hf _ (DoubleCoset.conj_mem_of_stabilizer g n)]

/-- Hecke operators supported at distinct finite places `v₁ ≠ v₂` commute on right-`K`-invariant
functions whenever `K` contains the local projection of each element at `v₁` and `v₂`. -/
theorem quatHeckeOp_comm_of_ne {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : QuatAlg F) (K : Subgroup D.QuatAdelic) {v₁ v₂ : New.FinPlace F} (hv : v₁ ≠ v₂)
    (u₁ : (D.atFinPlace v₁)ˣ) (u₂ : (D.atFinPlace v₂)ˣ)
    (hfin₁ : Finite (DoubleCoset.DecompQuotient K K (D.singleQuatUnit v₁ u₁)))
    (hfin₂ : Finite (DoubleCoset.DecompQuotient K K (D.singleQuatUnit v₂ u₂)))
    (hsplit₁ : ∀ k ∈ K, D.singleQuatUnit v₁ (D.evalAt v₁ k) ∈ K)
    (hsplit₂ : ∀ k ∈ K, D.singleQuatUnit v₂ (D.evalAt v₂ k) ∈ K)
    {f : D.QuatAdelic → V} (hf : ∀ u ∈ K, ∀ x : D.QuatAdelic, f (x * u) = f x) :
    quatHeckeOp (D.singleQuatUnit v₁ u₁) K (quatHeckeOp (D.singleQuatUnit v₂ u₂) K f) =
      quatHeckeOp (D.singleQuatUnit v₂ u₂) K (quatHeckeOp (D.singleQuatUnit v₁ u₁) K f) := by
  let : Fintype (DecompQuotient K K (D.singleQuatUnit v₁ u₁)) := Fintype.ofFinite _
  let : Fintype (DecompQuotient K K (D.singleQuatUnit v₂ u₂)) := Fintype.ofFinite _
  have heq_sum : ∀ {v : New.FinPlace F} (u : (D.atFinPlace v)ˣ)
      [Fintype (DecompQuotient K K (D.singleQuatUnit v u))]
      (hsplit : ∀ k ∈ K, D.singleQuatUnit v (D.evalAt v k) ∈ K)
      {h : D.QuatAdelic → V} (hh : ∀ w ∈ K, ∀ x : D.QuatAdelic, h (x * w) = h x),
      quatHeckeOp (D.singleQuatUnit v u) K h =
        ∑ c : DecompQuotient K K (D.singleQuatUnit v u),
          quatRightTranslate (D.singleQuatUnit v (D.evalAt v c.out * u)) h := by
    intro v u _ hsplit h hh
    rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let k_loc := D.singleQuatUnit v (D.evalAt v c.out)
    let k_off := (c.out : D.QuatAdelic) * k_loc⁻¹
    have hk_off_mem : k_off ∈ K := K.mul_mem c.out.2 (K.inv_mem (hsplit c.out c.out.2))
    have hev_off : D.evalAt v k_off = 1 := by simp [k_off, k_loc, evalAt_singleQuatUnit_self]
    have hprod : (c.out : D.QuatAdelic) * D.singleQuatUnit v u =
        D.singleQuatUnit v (D.evalAt v c.out * u) * k_off := by
      rw [← (commute_singleQuatUnit_of_evalAt_eq_one D hev_off _).eq]
      simp [k_off, k_loc, map_mul, mul_assoc]
    ext1 x
    change h (x * ((c.out : D.QuatAdelic) * D.singleQuatUnit v u)) =
      h (x * D.singleQuatUnit v (D.evalAt v c.out * u))
    rw [hprod, ← mul_assoc, hh _ hk_off_mem]
  have hf₁ : ∀ u ∈ K, ∀ x : D.QuatAdelic,
      quatHeckeOp (D.singleQuatUnit v₁ u₁) K f (x * u) = quatHeckeOp (D.singleQuatUnit v₁ u₁) K f x :=
    fun u hu x ↦ quatHeckeOp_right_inv D K _ hfin₁ hf hu x
  have hf₂ : ∀ u ∈ K, ∀ x : D.QuatAdelic,
      quatHeckeOp (D.singleQuatUnit v₂ u₂) K f (x * u) = quatHeckeOp (D.singleQuatUnit v₂ u₂) K f x :=
    fun u hu x ↦ quatHeckeOp_right_inv D K _ hfin₂ hf hu x
  rw [heq_sum u₁ hsplit₁ hf₂, heq_sum u₂ hsplit₂ hf, heq_sum u₂ hsplit₂ hf₁, heq_sum u₁ hsplit₁ hf]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
  have hcomm : D.singleQuatUnit v₁ (D.evalAt v₁ c₁.out * u₁) *
      D.singleQuatUnit v₂ (D.evalAt v₂ c₂.out * u₂) =
      D.singleQuatUnit v₂ (D.evalAt v₂ c₂.out * u₂) *
      D.singleQuatUnit v₁ (D.evalAt v₁ c₁.out * u₁) := by
    refine eq_of_forall_evalAt D fun w ↦ ?_
    by_cases hw₁ : w = v₁
    · subst hw₁; simp [evalAt_singleQuatUnit_self, evalAt_singleQuatUnit_ne D hv]
    · by_cases hw₂ : w = v₂
      · subst hw₂; simp [evalAt_singleQuatUnit_self, evalAt_singleQuatUnit_ne D (Ne.symm hv)]
      · simp [evalAt_singleQuatUnit_ne D hw₁, evalAt_singleQuatUnit_ne D hw₂]
  ext1 x
  simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, hcomm]

/-- The scalar diagonal matrix `diag(a, a)` embedded at a split place `v` equals the central
embedding `D.scalarAdelic (New.locIdele v a)`. -/
theorem diagAtPlace_diag_eq_scalarAdelic (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (a : (New.LocField v)ˣ) :
    D.diagAtPlace v φ_v a a = D.scalarAdelic (New.locIdele v a) := by
  refine eq_of_forall_evalAt D fun w ↦ ?_
  by_cases hw : w = v
  · subst hw
    rw [QuatAlg.diagAtPlace, evalAt_singleQuatUnit_self]
    refine Units.ext (φ_v.injective ?_)
    have hcomp : ((D.evalAt w (D.scalarAdelic (New.locIdele w a)) :
        (D.atFinPlace w)ˣ) : D.atFinPlace w) =
        algebraMap (New.LocField w) (D.atFinPlace w) (a : New.LocField w) :=
      QuaternionAlgebra.ext (by change ((New.locIdele w a).val w : New.LocField w) = _; simp)
        (by change (0 : New.LocField w) = _; simp) (by change (0 : New.LocField w) = _; simp)
        (by change (0 : New.LocField w) = _; simp)
    rw [show φ_v ((Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![a, a]) :
        (D.atFinPlace w)ˣ) : D.atFinPlace w) = (TauCeti.diagGL ![a, a]).val by simp,
      hcomp, φ_v.commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
  · rw [QuatAlg.diagAtPlace, evalAt_singleQuatUnit_ne D hw]
    symm
    exact Units.ext (QuaternionAlgebra.ext
      (by change ((New.locIdele v a).val w : New.LocField w) = _; simp [hw])
      (by change (0 : New.LocField w) = _; simp) (by change (0 : New.LocField w) = _; simp)
      (by change (0 : New.LocField w) = _; simp))

end HeckeOps

end Lib.HilbertGalois.BaseChange
