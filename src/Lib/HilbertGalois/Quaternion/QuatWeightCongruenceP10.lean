module

public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP09
import Lib.HilbertGalois.Quaternion.ClassNumber
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP04
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section EigenformSpan
open DoubleCoset ComplexConjugate Pointwise

def DoubleCosetLift' (D : QuatAlg F) (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    (q q' : QuatDoubleCoset D K) : Type _ :=
  { x : D.Carrierˣ ⧸ D.centerUnitsIn K //
    q.out⁻¹ * D.diagEmb x.out * q'.out ∈ doubleCoset g (K : Set D.QuatAdelic) K }

open scoped Pointwise in
omit [IsTotallyReal F] in
lemma doubleCosetFiberExists' (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (q q' : QuatDoubleCoset D K) :
    ∃ e : { v : DecompQuotient K K g //
          Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' } ×
        (D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)) ≃
        DoubleCosetLift' D K g q q',
      ∀ v h', ∃ k : K,
        D.diagEmb (e (v, h')).1.out * q'.out = q.out * (v.1.out : D.QuatAdelic) * g * (k : D.QuatAdelic) := by
  classical
  let V := { v : DecompQuotient K K g //
    Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' }
  let H' := D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)
  have hex (v : V) : ∃ (γ : D.Carrierˣ) (u : K),
      q.out * (v.1.out : D.QuatAdelic) * g = D.diagEmb γ * q'.out * (u : D.QuatAdelic) :=
    Quotient.exact ((Quotient.out_eq q').trans v.2.symm)
  let γv (v : V) := (hex v).choose; let uv (v : V) := (hex v).choose_spec.choose
  have hγv (v : V) :
      q.out * (v.1.out : D.QuatAdelic) * g = D.diagEmb (γv v) * q'.out * (uv v : D.QuatAdelic) :=
    (hex v).choose_spec.choose_spec
  have hprod (v : V) (h' : H') : ∃ (z : D.centerUnitsIn K) (k : K),
      (QuotientGroup.mk (s := D.centerUnitsIn K) (γv v * h'.out.1)).out = γv v * h'.out.1 * z.1 ∧
      q.out⁻¹ * D.diagEmb (QuotientGroup.mk (s := D.centerUnitsIn K) (γv v * h'.out.1)).out * q'.out =
        (v.1.out : D.QuatAdelic) * g * (k : D.QuatAdelic) := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (D.centerUnitsIn K) (γv v * h'.out.1)
    have hzK := diagEmb_centerUnitsIn' D K z.2
    have hh'K : q'.out⁻¹ * D.diagEmb h'.out.1 * q'.out ∈ K :=
      (quat_mem_cosetStab_iff' D K q'.out h'.out.1).mp h'.out.2
    refine ⟨z, ⟨_, K.mul_mem (K.mul_mem (K.inv_mem (uv v).2) hh'K) hzK.1⟩, hz, ?_⟩
    rw [hz]; simp only [map_mul]
    have h1 : q.out⁻¹ * D.diagEmb (γv v) * q'.out =
        (v.1.out : D.QuatAdelic) * g * (uv v : D.QuatAdelic)⁻¹ := by
      simpa [mul_assoc] using (congrArg (fun t ↦ q.out⁻¹ * t * (uv v : D.QuatAdelic)⁻¹) (hγv v)).symm
    calc q.out⁻¹ * (D.diagEmb (γv v) * D.diagEmb h'.out.1 * D.diagEmb z.1) * q'.out
        = (q.out⁻¹ * D.diagEmb (γv v) * q'.out) *
            (q'.out⁻¹ * D.diagEmb h'.out.1 * q'.out) * D.diagEmb z.1 := by
          rw [mul_assoc q.out⁻¹ _ q'.out, mul_assoc (D.diagEmb (γv v) * D.diagEmb h'.out.1) _ q'.out,
            ← hzK.2 q'.out]; group
      _ = _ := by rw [h1]; group
  let toFun : V × H' → DoubleCosetLift' D K g q q' := fun ⟨v, h'⟩ ↦
    ⟨QuotientGroup.mk (γv v * h'.out.1), by
      obtain ⟨_, k, _, hk⟩ := hprod v h'; rw [hk]
      exact mem_doubleCoset.mpr ⟨v.1.out, v.1.out.2, k, k.2, by group⟩⟩
  let hdecomp (x : DoubleCosetLift' D K g q q') := mem_doubleCoset.mp x.2
  let k₁ (x : DoubleCosetLift' D K g q q') := (hdecomp x).choose
  let k₂ (x : DoubleCosetLift' D K g q q') := (hdecomp x).choose_spec.2.choose
  let v0 (x : DoubleCosetLift' D K g q q') : DecompQuotient K K g :=
    QuotientGroup.mk ⟨k₁ x, (hdecomp x).choose_spec.1⟩
  let n_el (x : DoubleCosetLift' D K g q q') : K :=
    let m := (QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K)
      ⟨k₁ x, (hdecomp x).choose_spec.1⟩).choose
    ⟨(k₂ x)⁻¹ * (g⁻¹ * (m : D.QuatAdelic) * g),
      K.mul_mem (K.inv_mem (hdecomp x).choose_spec.2.choose_spec.1) (conj_mem_of_stabilizer g m)⟩
  have hqeq (x : DoubleCosetLift' D K g q q') :
      q.out * ((v0 x).out : D.QuatAdelic) * g = D.diagEmb x.1.out * q'.out * (n_el x : D.QuatAdelic) := by
    have hm := (QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g • K).subgroupOf K)
      ⟨k₁ x, (hdecomp x).choose_spec.1⟩).choose_spec
    have hvn : ((v0 x).out : D.QuatAdelic) = k₁ x * ((QuotientGroup.mk_out_eq_mul
        ((ConjAct.toConjAct g • K).subgroupOf K) ⟨k₁ x, (hdecomp x).choose_spec.1⟩).choose : D.QuatAdelic) := by
      simpa [v0, Subgroup.coe_mul] using congrArg Subtype.val hm
    have hdec : q.out⁻¹ * D.diagEmb x.1.out * q'.out = k₁ x * g * k₂ x :=
      (hdecomp x).choose_spec.2.choose_spec.2
    calc q.out * ((v0 x).out : D.QuatAdelic) * g
        = q.out * (k₁ x * g * k₂ x) * (n_el x : D.QuatAdelic) := by rw [hvn]; dsimp [n_el]; group
      _ = _ := by rw [← hdec]; group
  have hv_rel (x : DoubleCosetLift' D K g q q') :
      Quotient.mk (quatDoubleCosetSetoid D K) (q.out * ((v0 x).out : D.QuatAdelic) * g) = q' := by
    rw [← Quotient.out_eq q', eq_comm]; exact Quotient.sound ⟨x.1.out, n_el x, hqeq x⟩
  let invV (x : DoubleCosetLift' D K g q q') : V := ⟨v0 x, hv_rel x⟩
  have hstab (x : DoubleCosetLift' D K g q q') : (γv (invV x))⁻¹ * x.1.out ∈ D.cosetStab K q'.out := by
    rw [quat_mem_cosetStab_iff']
    have h1 := congrArg
      (fun t ↦ q'.out⁻¹ * (D.diagEmb (γv (invV x)))⁻¹ * t * (n_el x : D.QuatAdelic)⁻¹)
      ((hγv (invV x)).symm.trans (hqeq x))
    rw [show q'.out⁻¹ * D.diagEmb ((γv (invV x))⁻¹ * x.1.out) * q'.out =
        (uv (invV x) : D.QuatAdelic) * (n_el x : D.QuatAdelic)⁻¹ from by
      simpa [map_mul, map_inv, mul_assoc] using h1.symm]
    exact K.mul_mem (uv (invV x)).2 (K.inv_mem (n_el x).2)
  let invFun : DoubleCosetLift' D K g q q' → V × H' := fun x ↦
    (invV x, QuotientGroup.mk ⟨(γv (invV x))⁻¹ * x.1.out, hstab x⟩)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, fun v h' ↦ ?_⟩
  · rintro ⟨v, h'⟩; set x := toFun (v, h')
    obtain ⟨z, k, hz, hk⟩ := hprod v h'
    have hv_eq : v0 x = v.1 := by
      rw [← QuotientGroup.out_eq' v.1]; dsimp [v0]; rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change ((k₁ x)⁻¹ * (v.1.out : D.QuatAdelic)) ∈ ConjAct.toConjAct g • K
      have hrel : (k₁ x)⁻¹ * (v.1.out : D.QuatAdelic) = g * ((k₂ x) * (k : D.QuatAdelic)⁻¹) * g⁻¹ := by
        calc (k₁ x)⁻¹ * (v.1.out : D.QuatAdelic)
            = (k₁ x)⁻¹ * ((v.1.out : D.QuatAdelic) * g * k) * k⁻¹ * g⁻¹ := by simp; group
          _ = (k₁ x)⁻¹ * (k₁ x * g * k₂ x) * k⁻¹ * g⁻¹ := by
            rw [← hk, (hdecomp x).choose_spec.2.choose_spec.2]
          _ = _ := by simp; group
      rw [hrel]; exact ⟨_, K.mul_mem (hdecomp x).choose_spec.2.choose_spec.1 (K.inv_mem k.2), rfl⟩
    have hv_sub : invV x = v := Subtype.ext hv_eq
    have hmk : ∀ (v₁ : V) (hv₁ : v₁ = v) hst,
        (QuotientGroup.mk ⟨(γv v₁)⁻¹ * x.1.out, hst⟩ : H') = h' := by
      rintro v₁ rfl _; rw [← QuotientGroup.out_eq' h', QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change ((γv v₁)⁻¹ * x.1.out)⁻¹ * h'.out.1 ∈ D.centerUnitsIn K
      rw [show ((γv v₁)⁻¹ * x.1.out)⁻¹ * h'.out.1 = z.1⁻¹ by
        change ((γv v₁)⁻¹ * (QuotientGroup.mk _).out)⁻¹ * _ = _; rw [hz]; group]
      exact (D.centerUnitsIn K).inv_mem z.2
    exact Prod.ext hv_sub (hmk _ hv_sub _)
  · intro x; apply Subtype.ext; dsimp [toFun, invFun]
    let h' : H' := QuotientGroup.mk ⟨(γv (invV x))⁻¹ * x.1.out, hstab x⟩
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul
      ((D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)) ⟨(γv (invV x))⁻¹ * x.1.out, hstab x⟩
    have hz' : h'.out.1 = (γv (invV x))⁻¹ * x.1.out * z.1 := by
      simpa [h', Subgroup.coe_mul] using congrArg Subtype.val hz
    change QuotientGroup.mk (γv (invV x) * h'.out.1) = x.1
    rw [show γv (invV x) * h'.out.1 = x.1.out * z.1 by rw [hz', ← mul_assoc, mul_inv_cancel_left],
      ← QuotientGroup.out_eq' x.1, QuotientGroup.eq]
    simpa [show (x.1.out * z.1)⁻¹ * x.1.out = ((z.1 : D.Carrierˣ))⁻¹ by group] using
      (D.centerUnitsIn K).inv_mem z.2
  · obtain ⟨_, k, _, hk⟩ := hprod v h'; refine ⟨k, ?_⟩
    change D.diagEmb (toFun (v, h')).1.out * q'.out = _
    rw [← show q.out * (q.out⁻¹ * D.diagEmb (toFun (v, h')).1.out * q'.out) =
      D.diagEmb (toFun (v, h')).1.out * q'.out by group, hk]; group

omit [IsTotallyReal F] in
lemma out_inv_eq_inv_out_mul' (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (y : D.Carrierˣ ⧸ D.centerUnitsIn K) :
    ∃ z : D.centerUnitsIn K, (y⁻¹).out = y.out⁻¹ * z.1 := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (D.centerUnitsIn K) y.out⁻¹
  have hmk : (QuotientGroup.mk (s := D.centerUnitsIn K) y.out⁻¹ : D.Carrierˣ ⧸ D.centerUnitsIn K) = y⁻¹ := by
    change (QuotientGroup.mk y.out)⁻¹ = y⁻¹; rw [QuotientGroup.out_eq']
  exact ⟨z, by rw [← hmk]; exact hz⟩

omit [IsTotallyReal F] in
lemma doubleCosetLiftInv_exists' (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (g : D.QuatAdelic) (q q' : QuatDoubleCoset D K) :
    ∃ e : DoubleCosetLift' D K g q q' ≃ DoubleCosetLift' D K g⁻¹ q' q, ∀ x, (e x).1 = x.1⁻¹ := by
  have hmem {g' : D.QuatAdelic} {q₁ q₂ : QuatDoubleCoset D K} (x : DoubleCosetLift' D K g' q₁ q₂) :
      q₂.out⁻¹ * D.diagEmb (x.1⁻¹).out * q₁.out ∈ doubleCoset g'⁻¹ (K : Set D.QuatAdelic) K := by
    obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ := mem_doubleCoset.mp x.2
    obtain ⟨z, hout⟩ := out_inv_eq_inv_out_mul' D K x.1
    have hzK := diagEmb_centerUnitsIn' D K z.2
    have hk'' : q₂.out⁻¹ * (D.diagEmb x.1.out)⁻¹ * q₁.out = k₂⁻¹ * g'⁻¹ * k₁⁻¹ := by
      simpa [mul_assoc, _root_.mul_inv_rev] using congrArg Inv.inv hk
    have hinv_eq : q₂.out⁻¹ * D.diagEmb (x.1⁻¹).out * q₁.out = k₂⁻¹ * g'⁻¹ * (k₁⁻¹ * D.diagEmb z.1) := by
      rw [hout, map_mul, map_inv, mul_assoc q₂.out⁻¹, mul_assoc (D.diagEmb x.1.out)⁻¹ _ q₁.out,
        ← hzK.2 q₁.out, ← mul_assoc (D.diagEmb x.1.out)⁻¹ q₁.out, ← mul_assoc q₂.out⁻¹ _ (D.diagEmb z.1),
        ← mul_assoc q₂.out⁻¹ (D.diagEmb x.1.out)⁻¹ q₁.out, hk'']; group
    rw [hinv_eq]
    exact mem_doubleCoset.mpr ⟨k₂⁻¹, K.inv_mem hk₂, k₁⁻¹ * D.diagEmb z.1, K.mul_mem (K.inv_mem hk₁) hzK.1, rfl⟩
  exact ⟨⟨fun x ↦ ⟨x.1⁻¹, hmem x⟩, fun y ↦ ⟨y.1⁻¹, by simpa only [inv_inv] using hmem y⟩,
    fun x ↦ Subtype.ext (inv_inv x.1), fun y ↦ Subtype.ext (inv_inv y.1)⟩, fun _ ↦ rfl⟩

lemma weightPetersson_left_expand (D : QuatAlg F) (k : ℕ) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic)
    [Fintype (QuatDoubleCoset D K)] [Fintype (DecompQuotient K K g)]
    (f₁ f₂ : DefiniteQuatFn D w) :
    weightPetersson D k w K (quatHeckeOp g K f₁) f₂ =
      ((finIdeleNorm (D.adelicNrd g)) ^ (2 - (k : ℤ)) : ℂ) *
        ∑ q : QuatDoubleCoset D K, (D.stabProjCard K q.out : ℂ)⁻¹ *
          ∑ v : DecompQuotient K K g, weightPeterssonPair D k w f₁ f₂ (q.out * (v.out : D.QuatAdelic) * g) q.out := by
  simp only [weightPetersson, tsum_fintype, quatHeckeOp, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [quatWeightInner]; simp_rw [Finset.sum_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hnrd : ((finIdeleNorm (D.adelicNrd q.out)) ^ ((k : ℤ) - 2) : ℂ) =
      ((finIdeleNorm (D.adelicNrd g)) ^ (2 - (k : ℤ)) : ℂ) *
        ((finIdeleNorm (D.adelicNrd (q.out * (v.out : D.QuatAdelic) * g))) ^ ((k : ℤ) - 2) : ℂ) := by
    rw [map_mul, map_mul, finIdeleNorm_mul, finIdeleNorm_mul,
      finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt v.out.2, mul_one, Complex.ofReal_mul, mul_zpow]
    have hpos : (finIdeleNorm (D.adelicNrd g) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (finIdeleNorm_pos _).ne'
    rw [show (2 : ℤ) - k = -((k : ℤ) - 2) by ring, _root_.zpow_neg,
      mul_left_comm ((finIdeleNorm (D.adelicNrd g) : ℂ) ^ ((k : ℤ) - 2))⁻¹,
      inv_mul_cancel₀ (zpow_ne_zero _ hpos), mul_one]
  simp only [weightPeterssonPair, quatWeightInner, Finset.mul_sum]
  rw [hnrd]; exact Finset.sum_congr rfl fun idx _ ↦ by rw [← mul_assoc q.out]; ring

lemma weightPetersson_right_expand (D : QuatAlg F) (k : ℕ) (w : QuatWeight F)
    (K : Subgroup D.QuatAdelic) (g : D.QuatAdelic)
    [Fintype (QuatDoubleCoset D K)] [Fintype (DecompQuotient K K g⁻¹)]
    (f₁ f₂ : DefiniteQuatFn D w) :
    weightPetersson D k w K f₁ (quatHeckeOp g⁻¹ K f₂) =
      ∑ q' : QuatDoubleCoset D K, (D.stabProjCard K q'.out : ℂ)⁻¹ *
        ∑ w' : DecompQuotient K K g⁻¹,
          weightPeterssonPair D k w f₁ f₂ q'.out (q'.out * (w'.out : D.QuatAdelic) * g⁻¹) := by
  simp only [weightPetersson, tsum_fintype, quatHeckeOp, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply, Finset.sum_apply, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  simp only [quatWeightInner]; simp_rw [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ ↦ ?_
  simp only [weightPeterssonPair, quatWeightInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [← mul_assoc q'.out]; ring

lemma sum_prod_fst' {A B : Type*} [Fintype A] [Fintype B] (φ : A → ℂ) :
    (∑ p : A × B, φ p.1) = (Nat.card B : ℂ) * ∑ a : A, φ a := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, ← Finset.mul_sum]

lemma weightPetersson_fiber_eq (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (w : QuatWeight F) (hw2 : ∀ τ, 2 ≤ w.k τ)
    (hwk : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic)
    {f₁ f₂ : DefiniteQuatFn D w}
    (hf₁ : f₁ ∈ DefiniteQuatForms D w K) (hf₂ : f₂ ∈ DefiniteQuatForms D w K)
    (q q' : QuatDoubleCoset D K)
    [Fintype { v : DecompQuotient K K g //
      Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' }]
    [Fintype { w' : DecompQuotient K K g⁻¹ //
      Quotient.mk (quatDoubleCosetSetoid D K) (q'.out * (w'.out : D.QuatAdelic) * g⁻¹) = q }] :
    (D.stabProjCard K q.out : ℂ)⁻¹ *
        ∑ v : { v : DecompQuotient K K g //
          Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' },
          weightPeterssonPair D k w f₁ f₂ (q.out * (v.1.out : D.QuatAdelic) * g) q.out =
      (D.stabProjCard K q'.out : ℂ)⁻¹ *
        ∑ w' : { w' : DecompQuotient K K g⁻¹ //
          Quotient.mk (quatDoubleCosetSetoid D K) (q'.out * (w'.out : D.QuatAdelic) * g⁻¹) = q },
          weightPeterssonPair D k w f₁ f₂ q'.out (q'.out * (w'.1.out : D.QuatAdelic) * g⁻¹) := by
  classical
  obtain ⟨e₁, he₁⟩ := doubleCosetFiberExists' D K g q q'
  obtain ⟨e₂', he₂'⟩ := doubleCosetFiberExists' D K g⁻¹ q' q
  obtain ⟨eInv, heInv⟩ := doubleCosetLiftInv_exists' D K g q q'
  let e := (e₁.trans eInv).trans e₂'.symm
  have := finite_cosetStab_quot D hdef K hopen hcpt q'.out
  have := finite_cosetStab_quot D hdef K hopen hcpt q.out
  have : Fintype (D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)) :=
    Fintype.ofFinite _
  have : Fintype (D.cosetStab K q.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q.out)) :=
    Fintype.ofFinite _
  have hc₁ : (D.stabProjCard K q.out : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stabProjCard_pos' D hdef K hopen hcpt q.out).ne'
  have hc₂ : (D.stabProjCard K q'.out : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stabProjCard_pos' D hdef K hopen hcpt q'.out).ne'
  have hpt (p) : weightPeterssonPair D k w f₁ f₂ (q.out * (p.1.1.out : D.QuatAdelic) * g) q.out =
      weightPeterssonPair D k w f₁ f₂ q'.out (q'.out * ((e p).1.1.out : D.QuatAdelic) * g⁻¹) := by
    obtain ⟨u₁, hu₁⟩ := he₁ p.1 p.2; let p' := e p; obtain ⟨u₂, hu₂⟩ := he₂' p'.1 p'.2
    let x := e₁ p; let y := eInv x
    have hy : e₂' (p'.1, p'.2) = y := e₂'.apply_symm_apply y
    have hinv : x.1 = y.1⁻¹ := by rw [show y = eInv x from rfl, heInv x, inv_inv]
    obtain ⟨z, hz⟩ := out_inv_eq_inv_out_mul' D K y.1; have hzK := diagEmb_centerUnitsIn' D K z.2
    have h1 : D.diagEmb x.1.out * q'.out = (D.diagEmb y.1.out)⁻¹ * (q'.out * D.diagEmb z.1) := by
      rw [hinv, hz, map_mul, map_inv, mul_assoc (D.diagEmb y.1.out)⁻¹ _ q'.out, ← hzK.2 q'.out]
    rw [← weightPeterssonPair_mul_left hcpt hf₁ u₁.2, ← hu₁, h1,
      ← weightPeterssonPair_diagEmb D hdef hk w hw2 hwk K hf₁ hf₂ y.1.out _ q.out,
      show D.diagEmb y.1.out * ((D.diagEmb y.1.out)⁻¹ * (q'.out * D.diagEmb z.1)) =
        q'.out * D.diagEmb z.1 by group,
      weightPeterssonPair_mul_left hcpt hf₁ hzK.1, show y = e₂' (p'.1, p'.2) from hy.symm, hu₂,
      weightPeterssonPair_mul_right hf₂ u₂.2]
  have hM : (D.stabProjCard K q'.out : ℂ) *
        ∑ v : { v : DecompQuotient K K g //
          Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g) = q' },
          weightPeterssonPair D k w f₁ f₂ (q.out * (v.1.out : D.QuatAdelic) * g) q.out =
      (D.stabProjCard K q.out : ℂ) *
        ∑ w' : { w' : DecompQuotient K K g⁻¹ //
          Quotient.mk (quatDoubleCosetSetoid D K) (q'.out * (w'.out : D.QuatAdelic) * g⁻¹) = q },
          weightPeterssonPair D k w f₁ f₂ q'.out (q'.out * (w'.1.out : D.QuatAdelic) * g⁻¹) := by
    simp only [QuatAlg.stabProjCard]
    rw [← sum_prod_fst' (B := D.cosetStab K q'.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q'.out)),
        ← sum_prod_fst' (B := D.cosetStab K q.out ⧸ (D.centerUnitsIn K).subgroupOf (D.cosetStab K q.out))]
    exact Fintype.sum_equiv e _ _ hpt
  have h := congrArg ((D.stabProjCard K q.out : ℂ)⁻¹ * (D.stabProjCard K q'.out : ℂ)⁻¹ * ·) hM
  rwa [mul_assoc, inv_mul_cancel_left₀ hc₂, mul_assoc,
    mul_left_comm _ (D.stabProjCard K q.out : ℂ), inv_mul_cancel_left₀ hc₁] at h

lemma weightPetersson_quatHeckeOp_adjoint (D : QuatAlg F) (hdef : D.IsDefiniteQuat)
    {k : ℕ} (hk : 2 ≤ k) (w : QuatWeight F) (hw2 : ∀ τ, 2 ≤ w.k τ)
    (hwk : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (K : Subgroup D.QuatAdelic) (hopen : IsOpen (K : Set D.QuatAdelic))
    (hcpt : IsCompact (K : Set D.QuatAdelic)) (g : D.QuatAdelic)
    {f₁ f₂ : DefiniteQuatFn D w}
    (hf₁ : f₁ ∈ DefiniteQuatForms D w K) (hf₂ : f₂ ∈ DefiniteQuatForms D w K) :
    weightPetersson D k w K (quatHeckeOp g K f₁) f₂ =
      ((finIdeleNorm (D.adelicNrd g)) ^ (2 - (k : ℤ)) : ℂ) *
        weightPetersson D k w K f₁ (quatHeckeOp g⁻¹ K f₂) := by
  classical
  have := D.finite_quatDoubleCoset_of_definite hdef K hopen
  have := finite_decompQuotient_quat hopen hcpt g
  have := finite_decompQuotient_quat hopen hcpt g⁻¹
  have : Fintype (QuatDoubleCoset D K) := Fintype.ofFinite _
  have : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  have : Fintype (DecompQuotient K K g⁻¹) := Fintype.ofFinite _
  rw [weightPetersson_left_expand D k w K hcpt g f₁ f₂, weightPetersson_right_expand D k w K g f₁ f₂]
  congr 1
  have hfib (g' : D.QuatAdelic) [Fintype (DecompQuotient K K g')]
      (F_val : QuatDoubleCoset D K → D.QuatAdelic → ℂ) (q : QuatDoubleCoset D K) :
      (∑ v : DecompQuotient K K g', F_val q (q.out * (v.out : D.QuatAdelic) * g')) =
        ∑ q' : QuatDoubleCoset D K, ∑ v : { v : DecompQuotient K K g' //
          Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g') = q' },
            F_val q (q.out * (v.1.out : D.QuatAdelic) * g') :=
    ((Fintype.sum_equiv (Equiv.sigmaFiberEquiv (fun v : DecompQuotient K K g' ↦
      Quotient.mk (quatDoubleCosetSetoid D K) (q.out * (v.out : D.QuatAdelic) * g'))) _ _ fun _ ↦ rfl).symm).trans
      (Fintype.sum_sigma _)
  simp_rw [hfib g (fun q x ↦ weightPeterssonPair D k w f₁ f₂ x q.out),
    hfib g⁻¹ (fun q' y ↦ weightPeterssonPair D k w f₁ f₂ q'.out y)]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦
    weightPetersson_fiber_eq D hdef hk w hw2 hwk K hopen hcpt g hf₁ hf₂ q q'

end EigenformSpan

end Lib.HilbertGalois.QWC
