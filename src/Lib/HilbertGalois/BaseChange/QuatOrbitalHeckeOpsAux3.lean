module

public import Lib.HilbertGalois.BaseChange.LocalTameHeckeSum
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.LocalTameCosets
import Lib.HilbertGalois.BaseChange.QuatOrbitalHeckeOpsAux1
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Auxiliary maximal-compact and Hecke multiplication expansion lemmas
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section HeckeOpsAux3

variable {F : Type} [Field F] [NumberField F]

lemma heckeOpsAux_quatHeckeOp_one_eq_self {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) :
    quatHeckeOp (1 : D.QuatAdelic) K f = f := by
  have : Subsingleton (DecompQuotient K K (1 : D.QuatAdelic)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ QuotientGroup.eq.mpr (by simp)⟩
  let : Fintype (DecompQuotient K K (1 : D.QuatAdelic)) := Fintype.ofFinite _
  ext1 g
  rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
    Fintype.sum_subsingleton _ (QuotientGroup.mk (1 : K))]
  simpa [quatRightTranslate] using hf _
    (QuotientGroup.mk (s := (ConjAct.toConjAct (1 : D.QuatAdelic) • K).subgroupOf K) 1).out.2 g

lemma heckeOpsAux_isOpen_isCompact_locMaxCompact (u : New.FinPlace F) :
    IsOpen (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) ∧
    IsCompact (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) := by
  let U : Set (GL (Fin 2) (New.LocField u)) :=
    {g | ∀ i j : Fin 2, Valued.v (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) < 1}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin 2, ⋂ j : Fin 2,
        (fun g : GL (Fin 2) (New.LocField u) ↦
          g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) ⁻¹'
        {x : New.LocField u | Valued.v x < 1} by ext g; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (New.isOpen_v_lt u 1).preimage (by fun_prop)
  have hU_sub : U ⊆ (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) := by
    intro g hg
    have hent : ∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1 := fun i j ↦ by
      rw [show g.val i j = (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j) +
          (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j by ring]
      exact (Valuation.map_add _ _ _).trans (max_le (hg i j).le (by fin_cases i <;> fin_cases j <;> simp))
    have h00 : Valued.v (g.val 0 0) = 1 := by
      rw [show g.val 0 0 = 1 + (g.val 0 0 - 1) by ring,
        Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hg 0 0), map_one]
    have h11 : Valued.v (g.val 1 1) = 1 := by
      rw [show g.val 1 1 = 1 + (g.val 1 1 - 1) by ring,
        Valuation.map_add_eq_of_lt_left Valued.v (by simpa using hg 1 1), map_one]
    have hdet : Valued.v g.val.det = 1 := by
      rw [Matrix.det_fin_two, Valuation.map_sub_eq_of_lt_left Valued.v]
      · rw [Valuation.map_mul, h00, h11, mul_one]
      · rw [Valuation.map_mul, Valuation.map_mul, h00, h11, one_mul]
        exact mul_lt_one_of_lt_of_le (by simpa using hg 0 1) (hent 1 0)
    exact mem_locMaxCompact_of_entries g hent hdet
  have hopen : IsOpen (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) :=
    isOpen_iff_mem_nhds.mpr fun g hg ↦ Filter.mem_of_superset
      ((continuous_const.mul continuous_id : Continuous fun y : GL (Fin 2) (New.LocField u) ↦ g⁻¹ * y).continuousAt.preimage_mem_nhds
        (Filter.mem_of_superset (hU_open.mem_nhds fun i j ↦ by simp) hU_sub))
      fun y hy ↦ by
        have hgy : g * (g⁻¹ * y) ∈ locMaxCompact u := (locMaxCompact u).mul_mem hg hy
        simpa using hgy
  let O4 : Set (Matrix (Fin 2) (Fin 2) (New.LocField u)) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ (New.LocInt u : Set (New.LocField u))
  have hO4 : IsCompact O4 := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ New.isCompact_LocInt u
  have hpre : (locMaxCompact u : Set (GL (Fin 2) (New.LocField u))) =
      Units.embedProduct (α := Matrix (Fin 2) (Fin 2) (New.LocField u)) ⁻¹'
        (O4 ×ˢ (MulOpposite.op '' O4)) := by
    ext g
    refine ⟨fun hg ↦ ⟨fun i _ j _ ↦ New.mem_LocInt.mpr ((entries_of_mem_locMaxCompact hg).1 i j),
        (g⁻¹).val, fun i _ j _ ↦ New.mem_LocInt.mpr ((entries_of_mem_locMaxCompact (inv_mem hg)).1 i j),
        rfl⟩,
      fun ⟨hg_mem, _, hginv_mem, hginv_eq⟩ ↦ ?_⟩
    have hg : ∀ i j : Fin 2, Valued.v (g.val i j) ≤ 1 := fun i j ↦
      New.mem_LocInt.mp (hg_mem i trivial j trivial)
    have hginv : ∀ i j : Fin 2, Valued.v ((g⁻¹).val i j) ≤ 1 := fun i j ↦ by
      have h2 := MulOpposite.op_inj.mp hginv_eq
      exact New.mem_LocInt.mp (h2 ▸ hginv_mem i trivial j trivial)
    have h1 : Valued.v g.val.det ≤ 1 := by
      rw [Matrix.det_fin_two]; exact (Valuation.map_sub _ _ _).trans
        (max_le (by rw [Valuation.map_mul]; exact mul_le_one' (hg 0 0) (hg 1 1))
          (by rw [Valuation.map_mul]; exact mul_le_one' (hg 0 1) (hg 1 0)))
    have h2 : Valued.v (g⁻¹).val.det ≤ 1 := by
      rw [Matrix.det_fin_two]; exact (Valuation.map_sub _ _ _).trans
        (max_le (by rw [Valuation.map_mul]; exact mul_le_one' (hginv 0 0) (hginv 1 1))
          (by rw [Valuation.map_mul]; exact mul_le_one' (hginv 0 1) (hginv 1 0)))
    have hdet : Valued.v g.val.det = 1 := le_antisymm h1 (le_of_not_gt fun hlt ↦ by
      have h11 : Valued.v (g.val.det * (g⁻¹).val.det) = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one,
          map_one]
      rw [Valuation.map_mul] at h11
      exact absurd (h11 ▸ mul_lt_one_of_lt_of_le hlt h2) (lt_irrefl 1))
    exact mem_locMaxCompact_of_entries g hg hdet
  exact ⟨hopen, hpre ▸ Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hO4.prod (hO4.image MulOpposite.continuous_op))⟩

lemma heckeOpsAux_heckeOp_mul_expansion {u : New.FinPlace F}
    (K₀ : Subgroup (GL (Fin 2) (New.LocField u)))
    (hfin : ∀ g : GL (Fin 2) (New.LocField u), Finite (DecompQuotient K₀ K₀ g))
    (g₁ g₂ : GL (Fin 2) (New.LocField u)) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (h : Fin m → GL (Fin 2) (New.LocField u)),
      ∀ {F' : Type} [Field F'] [NumberField F'] {D' : QuatAlg F'} {K' : Subgroup D'.QuatAdelic}
        {u' : New.FinPlace F'} {φ' : D'.atFinPlace u' ≃ₐ[New.LocField u'] Matrix (Fin 2) (Fin 2) (New.LocField u')}
        {K₀' : Subgroup (GL (Fin 2) (New.LocField u'))} (_ : IsLocalLevelAt D' K' u' φ' K₀')
        (e : GL (Fin 2) (New.LocField u) ≃* GL (Fin 2) (New.LocField u'))
        (_ : K₀.map e.toMonoidHom = K₀')
        {V : Type} [AddCommGroup V] [Module ℂ V] {f : D'.QuatAdelic → V},
        (∀ k ∈ K', ∀ x : D'.QuatAdelic, f (x * k) = f x) →
        quatHeckeOp (quatLocEmb D' u' φ' (e g₁)) K'
          (quatHeckeOp (quatLocEmb D' u' φ' (e g₂)) K' f) =
          ∑ r : Fin m, c r • quatHeckeOp (quatLocEmb D' u' φ' (e (h r))) K' f := by
  classical
  let I₁ := DecompQuotient K₀ K₀ g₁
  let I₂ := DecompQuotient K₀ K₀ g₂
  have := hfin g₁
  have := hfin g₂
  let : Fintype I₁ := Fintype.ofFinite _
  let : Fintype I₂ := Fintype.ofFinite _
  let a : I₁ → GL (Fin 2) (New.LocField u) := fun i ↦ (i.out : _) * g₁
  let b : I₂ → GL (Fin 2) (New.LocField u) := fun j ↦ (j.out : _) * g₂
  let p : I₁ × I₂ → GL (Fin 2) (New.LocField u) := fun x ↦ a x.1 * b x.2
  let S : Finset (DoubleCoset.Quotient (K₀ : Set (GL (Fin 2) (New.LocField u)))
      (K₀ : Set (GL (Fin 2) (New.LocField u)))) :=
    Finset.univ.image (fun x : I₁ × I₂ ↦ DoubleCoset.mk K₀ K₀ (p x))
  let eS := Fintype.equivFin S
  let m := Fintype.card S
  let h : Fin m → GL (Fin 2) (New.LocField u) := fun r ↦ (eS.symm r).1.out
  let c : Fin m → ℂ := fun r ↦
    ((Finset.univ.filter (fun x : I₁ × I₂ ↦
      (p x : GL (Fin 2) (New.LocField u) ⧸ K₀) = (h r : _ ⧸ K₀))).card : ℂ)
  refine ⟨m, c, h, fun {F'} _ _ D' K' u' φ' K₀' hlev e he {V} _ _ f hf ↦ ?_⟩
  have hreps : ∀ (g : GL (Fin 2) (New.LocField u)),
      (∀ v : DecompQuotient K₀ K₀ g, ∃ k₁ ∈ K₀', ∃ k₂ ∈ K₀',
        e ((v.out : _) * g) = k₁ * e g * k₂) ∧
      (∀ k' ∈ K₀', ∃ v : DecompQuotient K₀ K₀ g,
        (e ((v.out : _) * g))⁻¹ * (k' * e g) ∈ K₀') ∧
      (∀ v₁ v₂ : DecompQuotient K₀ K₀ g,
        (e ((v₁.out : _) * g))⁻¹ * e ((v₂.out : _) * g) ∈ K₀' → v₁ = v₂) := fun g ↦
    ⟨fun v ↦ ⟨e v.out, he ▸ Subgroup.mem_map_of_mem _ v.out.2, 1, K₀'.one_mem, by simp⟩,
     fun k' hk' ↦ by
       obtain ⟨k, hk, rfl⟩ := he ▸ hk'
       have hq := conj_mem_of_stabilizer g ⟨_, QuotientGroup.eq.mp (QuotientGroup.out_eq'
         (QuotientGroup.mk (s := (ConjAct.toConjAct g • K₀).subgroupOf K₀) ⟨k, hk⟩))⟩
       have hmem : (e (((QuotientGroup.mk (s := (ConjAct.toConjAct g • K₀).subgroupOf K₀)
           ⟨k, hk⟩).out : _) * g))⁻¹ * (e.toMonoidHom k * e g) ∈ K₀' :=
         he ▸ by simpa [← map_mul, ← map_inv] using
           Subgroup.mem_map_of_mem e.toMonoidHom (by simpa [mul_assoc] using hq)
       exact ⟨QuotientGroup.mk ⟨k, hk⟩, hmem⟩,
     fun v₁ v₂ hv ↦ by
       have hv0 : ((v₁.out : _) * g)⁻¹ * ((v₂.out : _) * g) ∈ K₀ := by
         have : e (((v₁.out : _) * g)⁻¹ * ((v₂.out : _) * g)) ∈ K₀' := by simpa using hv
         rw [← he] at this; obtain ⟨z, hz, hze⟩ := this; rwa [← e.injective hze]
       exact mk_out_mul_injective K₀ K₀ g (QuotientGroup.eq.mpr hv0)⟩
  obtain ⟨hm1, hc1, hi1⟩ := hreps g₁
  obtain ⟨hm2, hc2, hi2⟩ := hreps g₂
  have hf2 : ∀ k ∈ K', ∀ z : D'.QuatAdelic,
      quatHeckeOp (quatLocEmb D' u' φ' (e g₂)) K' f (z * k) =
        quatHeckeOp (quatLocEmb D' u' φ' (e g₂)) K' f z :=
    heckeOpsAux_quatHeckeOp_right_inv_of_local_reps hlev hc2 hf
  rw [quatHeckeOp_eq_sum_of_local_reps hlev hm1 hc1 hi1 hf2,
    quatHeckeOp_eq_sum_of_local_reps hlev hm2 hc2 hi2 hf]
  rw [show (∑ i : I₁, quatRightTranslate (quatLocEmb D' u' φ' (e (a i)))
      (∑ j : I₂, quatRightTranslate (quatLocEmb D' u' φ' (e (b j))) f)) =
      ∑ x : I₁ × I₂, quatRightTranslate (quatLocEmb D' u' φ' (e (p x))) f from by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        ext1 z; simp [p, quatRightTranslate, map_mul, mul_assoc]]
  have hcoset_eq : ∀ {x y : GL (Fin 2) (New.LocField u)},
      (x : GL (Fin 2) (New.LocField u) ⧸ K₀) = y →
      quatRightTranslate (quatLocEmb D' u' φ' (e x)) f =
        quatRightTranslate (quatLocEmb D' u' φ' (e y)) f := by
    intro x y hxy; ext1 z
    have hmem : e (x⁻¹ * y) ∈ K₀' := he ▸ Subgroup.mem_map_of_mem _ (QuotientGroup.eq.mp hxy)
    have hmul : quatLocEmb D' u' φ' (e y) =
        quatLocEmb D' u' φ' (e x) * quatLocEmb D' u' φ' (e (x⁻¹ * y)) := by
      rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    simp only [quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, hmul, ← mul_assoc]
    exact (hf _ (hlev.1 _ hmem) _).symm
  let act (k : K₀) (g : GL (Fin 2) (New.LocField u)) (v : DecompQuotient K₀ K₀ g) :
      DecompQuotient K₀ K₀ g := k • v
  let res (k : K₀) (g : GL (Fin 2) (New.LocField u)) (v : DecompQuotient K₀ K₀ g) : K₀ :=
    ⟨g⁻¹ * ((act k g v).out : _)⁻¹ * (k * v.out) * g, by
      have hq : act k g v = QuotientGroup.mk (k * v.out) := by
        change k • v = _
        conv_lhs => rw [← QuotientGroup.out_eq' v]
        rfl
      have h := conj_mem_of_stabilizer g
        ⟨_, QuotientGroup.eq.mp ((QuotientGroup.out_eq' (act k g v)).trans hq)⟩
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using h⟩
  have hres_mul : ∀ (k₁ k₂ : K₀) g v, res k₁ g (act k₂ g v) * res k₂ g v = res (k₁ * k₂) g v := by
    intro k₁ k₂ g v; ext1
    have hact : act k₁ g (act k₂ g v) = act (k₁ * k₂) g v := (mul_smul k₁ k₂ v).symm
    simp only [res, Subgroup.coe_mul, Subgroup.coe_inv, hact]; group
  have hres_one : ∀ g v, res 1 g v = 1 := fun g v ↦ by
    ext1; simp [res, act]
  let Φ (k : K₀) (x : I₁ × I₂) : I₁ × I₂ := (act k g₁ x.1, act (res k g₁ x.1) g₂ x.2)
  have hΦ_bij : ∀ k : K₀, Function.Bijective (Φ k) := fun k ↦
    ⟨fun x y hxy ↦ by
      have h1 : Φ k⁻¹ (Φ k x) = x := by
        ext <;> simp [Φ, act, smul_smul, hres_mul, hres_one]
      have h2 : Φ k⁻¹ (Φ k y) = y := by
        ext <;> simp [Φ, act, smul_smul, hres_mul, hres_one]
      rw [← h1, ← h2, hxy],
     fun y ↦ ⟨Φ k⁻¹ y, by ext <;> simp [Φ, act, smul_smul, hres_mul, hres_one]⟩⟩
  have hp_Φ : ∀ k : K₀, ∀ x : I₁ × I₂,
      (p (Φ k x) : GL (Fin 2) (New.LocField u) ⧸ K₀) = ((k : GL (Fin 2) (New.LocField u)) * p x : _ ⧸ K₀) := by
    intro k x; symm; rw [QuotientGroup.eq]
    have heq : ((k : GL (Fin 2) (New.LocField u)) * p x)⁻¹ * p (Φ k x) =
        (res (res k g₁ x.1) g₂ x.2 : GL (Fin 2) (New.LocField u))⁻¹ := by
      simp only [p, a, b, Φ, res, Subgroup.coe_inv]; group
    rw [heq]; exact K₀.inv_mem (res _ g₂ x.2).2
  let Q := Σ r : Fin m, DecompQuotient K₀ K₀ (h r)
  have (r : Fin m) : Finite (DecompQuotient K₀ K₀ (h r)) := hfin (h r)
  let (r : Fin m) : Fintype (DecompQuotient K₀ K₀ (h r)) := Fintype.ofFinite _
  let repQ (q : Q) : GL (Fin 2) (New.LocField u) := (q.2.out : _) * h q.1
  have hQ_inj : Function.Injective fun q : Q ↦ (repQ q : GL (Fin 2) (New.LocField u) ⧸ K₀) := by
    intro ⟨r₁, v₁⟩ ⟨r₂, v₂⟩ hq
    have hdc : DoubleCoset.mk K₀ K₀ (repQ ⟨r₁, v₁⟩) = DoubleCoset.mk K₀ K₀ (repQ ⟨r₂, v₂⟩) :=
      DoubleCoset.eq.mpr ⟨1, K₀.one_mem, _, QuotientGroup.eq.mp hq, by simp⟩
    have hmk1 : DoubleCoset.mk K₀ K₀ (repQ ⟨r₁, v₁⟩) = (eS.symm r₁).1 :=
      have h1 : DoubleCoset.mk K₀ K₀ (repQ ⟨r₁, v₁⟩) = DoubleCoset.mk K₀ K₀ (h r₁) :=
        DoubleCoset.eq.mpr ⟨(v₁.out : _)⁻¹, K₀.inv_mem v₁.out.2, 1, K₀.one_mem,
          by dsimp only [repQ]; group⟩
      h1.trans (Quotient.out_eq' ((eS.symm r₁).1 : _))
    have hmk2 : DoubleCoset.mk K₀ K₀ (repQ ⟨r₂, v₂⟩) = (eS.symm r₂).1 :=
      have h2 : DoubleCoset.mk K₀ K₀ (repQ ⟨r₂, v₂⟩) = DoubleCoset.mk K₀ K₀ (h r₂) :=
        DoubleCoset.eq.mpr ⟨(v₂.out : _)⁻¹, K₀.inv_mem v₂.out.2, 1, K₀.one_mem,
          by dsimp only [repQ]; group⟩
      h2.trans (Quotient.out_eq' ((eS.symm r₂).1 : _))
    have hr : r₁ = r₂ := eS.symm.injective (Subtype.ext (hmk1.symm.trans (hdc.trans hmk2)))
    subst hr
    exact Sigma.ext rfl (heq_of_eq (mk_out_mul_injective K₀ K₀ (h r₁) hq))
  have hp_mem : ∀ x : I₁ × I₂, ∃ q : Q,
      (p x : GL (Fin 2) (New.LocField u) ⧸ K₀) = (repQ q : _ ⧸ K₀) := by
    intro x
    let d : S := ⟨DoubleCoset.mk K₀ K₀ (p x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    let r := eS d
    have hdr : DoubleCoset.mk K₀ K₀ (p x) = DoubleCoset.mk K₀ K₀ (h r) := by
      have h1 : d.1 = DoubleCoset.mk K₀ K₀ (eS.symm (eS d)).1.out := by
        rw [Equiv.symm_apply_apply]; exact (Quotient.out_eq' (d.1 : _)).symm
      exact h1
    obtain ⟨k₁, hk₁, k₂, hk₂, hpx⟩ := DoubleCoset.eq.mp hdr
    let v : DecompQuotient K₀ K₀ (h r) := QuotientGroup.mk ⟨k₁⁻¹, K₀.inv_mem hk₁⟩
    refine ⟨⟨r, v⟩, QuotientGroup.eq.mpr ?_⟩
    have hstab := conj_mem_of_stabilizer (h r) ⟨_, QuotientGroup.eq.mp (QuotientGroup.out_eq' v)⟩
    dsimp only [repQ]
    have hpx' : p x = k₁⁻¹ * h r * k₂⁻¹ := by rw [hpx]; group
    rw [hpx', show (k₁⁻¹ * h r * k₂⁻¹)⁻¹ * (v.out * h r) =
        k₂ * ((h r)⁻¹ * (k₁ * v.out) * h r) by group]
    refine K₀.mul_mem hk₂ ?_
    simpa [mul_assoc] using K₀.inv_mem hstab
  let assign (x : I₁ × I₂) : Q := (hp_mem x).choose
  have hassign (x : I₁ × I₂) :
      (p x : GL (Fin 2) (New.LocField u) ⧸ K₀) = (repQ (assign x) : _ ⧸ K₀) :=
    (hp_mem x).choose_spec
  have hcard : ∀ q : Q, (Finset.univ.filter fun x : I₁ × I₂ ↦ assign x = q).card =
      (Finset.univ.filter fun x : I₁ × I₂ ↦
        (p x : GL (Fin 2) (New.LocField u) ⧸ K₀) = (h q.1 : _ ⧸ K₀)).card := by
    intro ⟨r, v⟩
    have hfilt1 : (Finset.univ.filter fun x : I₁ × I₂ ↦ assign x = ⟨r, v⟩) =
        Finset.univ.filter fun x : I₁ × I₂ ↦
          (p x : GL (Fin 2) (New.LocField u) ⧸ K₀) = (repQ ⟨r, v⟩ : _ ⧸ K₀) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ hx ▸ hassign x, fun hx ↦ hQ_inj ((hassign x).symm.trans hx)⟩
    have hq_mul : ∀ (k : GL (Fin 2) (New.LocField u)) {a b : GL (Fin 2) (New.LocField u)},
        (a : GL (Fin 2) (New.LocField u) ⧸ K₀) = b → (k * a : _ ⧸ K₀) = k * b := fun k {a b} hab ↦
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hab)
    rw [hfilt1]
    refine Finset.card_bij (fun x _ ↦ Φ v.out⁻¹ x) (fun x hx ↦ ?_)
      (fun x y _ _ hxy ↦ (hΦ_bij v.out⁻¹).1 hxy) (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hp_Φ, hq_mul _ hx, show ((v.out⁻¹ : K₀) : GL (Fin 2) (New.LocField u)) *
          repQ ⟨r, v⟩ = h r by simp [repQ]]
    · obtain ⟨x, rfl⟩ := (hΦ_bij v.out⁻¹).2 y
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hp_Φ] at hy
      have hy' := hq_mul v.out.1 hy
      rw [← mul_assoc, Subgroup.coe_inv, mul_inv_cancel, one_mul] at hy'
      simpa [repQ] using hy'
  rw [Finset.sum_congr rfl fun x _ ↦ hcoset_eq (hassign x)]
  rw [← Finset.sum_fiberwise Finset.univ assign]
  have hsum_Q : ∑ q : Q, ∑ x ∈ Finset.univ.filter (fun x ↦ assign x = q),
        quatRightTranslate (quatLocEmb D' u' φ' (e (repQ q))) f =
      ∑ r : Fin m, c r • quatHeckeOp (quatLocEmb D' u' φ' (e (h r))) K' f := by
    simp_rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ]
    dsimp only [Q]; rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨hmr, hcr, hir⟩ := hreps (h r)
    rw [quatHeckeOp_eq_sum_of_local_reps hlev hmr hcr hir hf, Finset.smul_sum]
  exact (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2]).trans hsum_Q

end HeckeOpsAux3

end Lib.HilbertGalois.BaseChange
