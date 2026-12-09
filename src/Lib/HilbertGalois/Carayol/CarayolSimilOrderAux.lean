module

public import Lib.HilbertGalois.Carayol.CarayolAdelicOrder
import Lib.HilbertGalois.Carayol.CarayolSimilFactor
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma isOpen_quatAdelicOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) :
    IsOpen {x : D.AdelicRing | ∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v} := by
  let S : AddSubgroup D.AdelicRing :=
    { carrier := {x | ∀ v, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v}
      zero_mem' v := by rw [map_zero]; exact (D.localOrder 𝒪 v).zero_mem
      add_mem' ha hb v := by rw [map_add]; exact (D.localOrder 𝒪 v).add_mem (ha v) (hb v)
      neg_mem' ha v := by rw [map_neg]; exact (D.localOrder 𝒪 v).neg_mem (ha v) }
  let basis : Fin 4 → D.Carrier := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have h_one (x : D.Carrier) : ∃ n : ℕ, 0 < n ∧ (n : F) • x ∈ 𝒪.carrier := by
    obtain ⟨c, hc, hsum⟩ := Submodule.mem_span_set.mp (𝒪.span_eq_top ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨n, hn, hmem⟩ := New.exists_forall_mul_mem_Ô
      (fun y : c.support ↦ algebraMap F (New.𝔸f F) (c y.1))
    refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    rw [← hsum, Finsupp.sum, Finset.smul_sum, ← Finset.sum_attach c.support]
    refine 𝒪.carrier.sum_mem fun y _ ↦ ?_
    have hint : IsIntegral ℤ ((n : F) * c y.1) := New.algebraMap_mem_Ô.mp <| by
      simpa [map_mul, map_natCast] using hmem y
    rw [show (n : F) • (c y.1 • y.1) = algebraMap F D.Carrier (((⟨_, hint⟩ : 𝓞 F) : F)) * y.1 by
      rw [← Algebra.smul_def, smul_smul]]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem ⟨_, hint⟩) (hc y.2)
  choose n hn_pos hn_mem using fun i : Fin 4 ↦ h_one (basis i)
  let N₁ : ℕ := ∏ i : Fin 4, n i
  have hN₁_pos : 0 < N₁ := Finset.prod_pos fun i _ ↦ hn_pos i
  have hbasis (i : Fin 4) : (N₁ : F) • basis i ∈ 𝒪.carrier := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [show (N₁ : F) • basis i = algebraMap F D.Carrier (((k : 𝓞 F) : F)) * ((n i : F) • basis i) by
      dsimp only [N₁]; rw [hk, Nat.cast_mul, mul_comm, ← Algebra.smul_def, smul_smul]; simp]
    exact 𝒪.carrier.mul_mem (𝒪.int_mem _) (hn_mem i)
  let eqv := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  let uN := (New.isUnit_natCast_finAdele (E := F) hN₁_pos.ne').unit
  let U : Set D.AdelicRing :=
    (fun y : D.AdelicRing ↦ fun i : Fin 4 ↦ uN⁻¹.val * eqv y i) ⁻¹'
      Set.pi Set.univ (fun _ : Fin 4 ↦ (New.Ô F : Set (New.𝔸f F)))
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô).preimage
      (continuous_pi fun i ↦ continuous_const.mul
        ((continuous_apply i).comp (continuous_induced_dom : Continuous eqv)))
  have hU_mem : (0 : D.AdelicRing) ∈ U := fun i _ ↦ by
    have : eqv (0 : D.AdelicRing) i = 0 := by fin_cases i <;> rfl
    simp [this]
  have hU_sub : U ⊆ (S : Set D.AdelicRing) := fun y hy v ↦ by
    let c (i : Fin 4) : New.LocInt v :=
      ⟨(uN⁻¹.val * eqv y i) v, New.mem_LocInt.mpr (New.mem_Ô.mp (hy i (Set.mem_univ i)) v)⟩
    have heq : quatMap (New.evalAt v) y = ∑ i : Fin 4,
        (algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap (New.LocInt v) (New.LocField v) (c i))) *
          quatMap (algebraMap F (New.LocField v)) ((N₁ : F) • basis i) := by
      have hcoord (i : Fin 4) : (c i : New.LocField v) * (N₁ : New.LocField v) = (eqv y i) v := by
        change (uN⁻¹.val v * (eqv y i) v) * uN.val v = (eqv y i) v
        rw [mul_right_comm, ← New.evalAt_apply, ← New.evalAt_apply, ← map_mul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, map_one, one_mul]
      rw [Fin.sum_univ_four]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        (simp only [quatMap, basis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
          QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul];
         simp_rw [show ∀ r : New.LocField v,
           algebraMap (New.LocField v) (D.atFinPlace v) r = ⟨r, 0, 0, 0⟩ from fun _ ↦ rfl];
         dsimp; simp only [map_zero, map_natCast, mul_zero, zero_mul, mul_one,
           add_zero, zero_add, sub_zero];
         first | exact (hcoord 0).symm | exact (hcoord 1).symm | exact (hcoord 2).symm | exact (hcoord 3).symm)
    rw [heq]; exact (D.localOrder 𝒪 v).sum_mem fun i _ ↦
      (D.localOrder 𝒪 v).mul_mem (Subring.subset_closure (Or.inl ⟨c i, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨_, hbasis i, rfl⟩))
  let _ : ContinuousAdd D.AdelicRing := quat_continuousAdd
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ⟨(fun z ↦ z + -x) ⁻¹' U,
    fun z hz ↦ by rw [show z = x + (z + -x) by abel]; exact S.add_mem hx (hU_sub hz),
    hU_open.preimage (continuous_id.add continuous_const), by simpa using hU_mem⟩

omit [IsTotallyReal F] in
lemma carayolQuatInclRing_mem_adelicOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] {x : D.AdelicRing}
    (hx : ∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v) :
    carayolQuatInclRing D (cmCompositum F d) x ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
  let locF := New.locMap (algebraMap F (cmCompositum F d)) (rfl : w.below F = w.below F)
  let locQ : D.atFinPlace (w.below F) →+* carayolLocalAlg D (cmCompositum F d) w :=
    { toFun z := ⟨locF z.re, locF z.imI, locF z.imJ, locF z.imK⟩
      map_zero' := QuaternionAlgebra.ext (map_zero _) (map_zero _) (map_zero _) (map_zero _)
      map_one' := QuaternionAlgebra.ext (map_one _) (map_zero _) (map_zero _) (map_zero _)
      map_add' a b := QuaternionAlgebra.ext
        (map_add _ _ _) (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)
      map_mul' a b := by
        have hloc (c : F) : locF (algebraMap F (New.LocField (w.below F)) c) =
            New.evalAt w (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))
              (algebraMap F (cmCompositum F d) c)) :=
          New.locMap_algebraMap (algebraMap F (cmCompositum F d)) rfl c
        rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
        refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
          simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, map_add, map_sub, map_mul,
            zero_mul, add_zero, RingHom.comp_apply, hloc] }
  have hsub : ∀ z ∈ D.localOrder 𝒪 (w.below F), locQ z ∈ localCarayolOrder 𝒪 d w := by
    intro z hz; induction hz using Subring.closure_induction with
    | mem a ha =>
      rcases ha with ⟨r, rfl⟩ | ⟨b, hb, rfl⟩
      · refine Subring.subset_closure (Or.inl ⟨⟨locF r.1, New.mem_LocInt.mpr
          ((New.v_locMap_le_one_iff (algebraMap F (cmCompositum F d)) rfl).mpr
            (New.mem_LocInt.mp r.2))⟩, ?_⟩)
        refine QuaternionAlgebra.ext rfl ?_ ?_ ?_ <;>
          exact (map_zero locF).symm
      · refine Subring.subset_closure (Or.inr ⟨quatMap (algebraMap F (cmCompositum F d)) b,
          Subring.subset_closure (Or.inr ⟨b, hb, rfl⟩), ?_⟩)
        have hloc (c : F) : locF (algebraMap F (New.LocField (w.below F)) c) =
            New.evalAt w (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))
              (algebraMap F (cmCompositum F d) c)) :=
          New.locMap_algebraMap (algebraMap F (cmCompositum F d)) rfl c
        refine QuaternionAlgebra.ext (hloc b.re).symm (hloc b.imI).symm (hloc b.imJ).symm (hloc b.imK).symm
    | zero => rw [map_zero]; exact (localCarayolOrder 𝒪 d w).zero_mem
    | one => rw [map_one]; exact (localCarayolOrder 𝒪 d w).one_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact (localCarayolOrder 𝒪 d w).add_mem ha hb
    | neg _ _ ha => rw [map_neg]; exact (localCarayolOrder 𝒪 d w).neg_mem ha
    | mul _ _ _ _ ha hb => rw [map_mul]; exact (localCarayolOrder 𝒪 d w).mul_mem ha hb
  have heq : carayolEvalAtE D (cmCompositum F d) w (carayolQuatInclRing D (cmCompositum F d) x) =
      locQ (quatMap (New.evalAt (w.below F)) x) := by
    have hcomp (a : New.𝔸f F) : New.evalAt w (New.finAdeleIncl F (cmCompositum F d) a) =
        locF (New.evalAt (w.below F) a) :=
      New.adeleMap_apply (algebraMap F (cmCompositum F d)) rfl a
    refine QuaternionAlgebra.ext (hcomp x.re) (hcomp x.imI) (hcomp x.imJ) (hcomp x.imK)
  rw [heq]; exact hsub _ (hx (w.below F))

lemma quatNrd_mem_Ô_of_adelicOrderUnits {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (N₂ : ℕ) (hN₂_ne : N₂ ≠ 0)
    (hN₂ : ∀ y ∈ adelicCarayolOrder 𝒪 d, ((N₂ : ℤ) • y).re ∈ New.Ô (cmCompositum F d))
    (k : D.QuatAdelic) (hk : k ∈ D.adelicOrderUnits 𝒪) : quatNrd k.val ∈ New.Ô F := by
  let E := cmCompositum F d
  have hF := cmCompositum_star_algebraMap F d
  have hpow (m : ℕ) : (N₂ : New.𝔸f F) * (quatNrd k.val) ^ m ∈ New.Ô F := by
    have hkm : k ^ m ∈ D.adelicOrderUnits 𝒪 := (D.adelicOrderUnits 𝒪).pow_mem hk m
    have hxm : carayolQuatInclRing D E (k ^ m).val ∈ adelicCarayolOrder 𝒪 d :=
      carayolQuatInclRing_mem_adelicOrder 𝒪 d fun v ↦ (hkm v).1
    have hprod : carayolQuatInclRing D E (k ^ m).val *
        carayolStarAdelic (carayolQuatInclRing D E (k ^ m).val) ∈ adelicCarayolOrder 𝒪 d :=
      (adelicCarayolOrder 𝒪 d).mul_mem hxm (star_mem_adelicCarayolOrder 𝒪 d hxm)
    have hre : (carayolQuatInclRing D E (k ^ m).val *
        carayolStarAdelic (carayolQuatInclRing D E (k ^ m).val)).re =
        New.finAdeleIncl F E ((quatNrd k.val) ^ m) := by
      have hre0 (z : D.AdelicRing) : (z * star z).re = quatNrd z := by
        rcases z with ⟨_, _, _, _⟩; simp [quatNrd]
      rw [carayolStarAdelic_quatIncl hF, ← map_mul]
      change New.finAdeleIncl F E ((k ^ m).val * star (k ^ m).val).re = _
      rw [hre0, Units.val_pow_eq_pow_val, map_pow (quatNrd : D.AdelicRing →*₀ New.𝔸f F)]
    have hmemE : New.finAdeleIncl F E ((N₂ : New.𝔸f F) * (quatNrd k.val) ^ m) ∈ New.Ô E := by
      have hN := hN₂ _ hprod
      rw [show ((N₂ : ℤ) • (carayolQuatInclRing D E (k ^ m).val *
          carayolStarAdelic (carayolQuatInclRing D E (k ^ m).val))).re =
          New.finAdeleIncl F E ((N₂ : New.𝔸f F) * (quatNrd k.val) ^ m) by
        rw [show ((N₂ : ℤ) • (carayolQuatInclRing D E (k ^ m).val *
          carayolStarAdelic (carayolQuatInclRing D E (k ^ m).val))).re =
          (N₂ : ℤ) • (carayolQuatInclRing D E (k ^ m).val *
          carayolStarAdelic (carayolQuatInclRing D E (k ^ m).val)).re from rfl,
          zsmul_eq_mul, hre, map_mul, Int.cast_natCast, map_natCast]] at hN
      exact hN
    exact (New.adeleMap_mem_Ô (f := algebraMap F E)).mp hmemE
  refine New.mem_Ô.mpr fun v ↦ ?_
  by_contra hgt
  have hgt1 : (1 : WithZero (Multiplicative ℤ)) < Valued.v (quatNrd k.val v) := lt_of_not_ge hgt
  have hne : Valued.v (quatNrd k.val v) ≠ 0 := (zero_lt_one.trans hgt1).ne'
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hne
  have ha_pos : 0 < Multiplicative.toAdd a :=
    Multiplicative.toAdd_lt.mpr (WithZero.coe_lt_coe.mp (ha.symm ▸ hgt1))
  have hN₂_ne_v : Valued.v ((N₂ : New.𝔸f F) v) ≠ 0 := by
    have hu := (New.isUnit_natCast_finAdele (E := F) hN₂_ne).map (New.evalAt v)
    exact left_ne_zero_of_mul_eq_one
      (by rw [← map_mul]; change Valued.v (hu.unit.val * hu.unit⁻¹.val) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])
  obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.mp hN₂_ne_v
  let m : ℕ := (Multiplicative.toAdd b).natAbs + 1
  have hle := New.mem_Ô.mp (hpow m) v
  change Valued.v ((N₂ : New.𝔸f F) v * (quatNrd k.val v) ^ m) ≤ 1 at hle
  rw [map_mul, map_pow, ← ha, ← hb, ← WithZero.coe_pow, ← WithZero.coe_mul,
    ← WithZero.coe_one, WithZero.coe_le_coe] at hle
  change Multiplicative.toAdd b + m • Multiplicative.toAdd a ≤ 0 at hle
  rw [nsmul_eq_mul] at hle
  have hm_ge : (1 : ℤ) - Multiplicative.toAdd b ≤ (m : ℤ) := by dsimp [m]; omega
  nlinarith [ha_pos]

def finAdeleCongr (E : Type) [Field E] [NumberField E] (M₀ : ℕ) : Subgroup (New.𝔸f E)ˣ where
  carrier := {e | (∃ y ∈ New.Ô E, e.val = 1 + (M₀ : ℤ) • y) ∧
    (∃ y' ∈ New.Ô E, e⁻¹.val = 1 + (M₀ : ℤ) • y')}
  one_mem' := ⟨⟨0, (New.Ô E).zero_mem, by simp⟩, ⟨0, (New.Ô E).zero_mem, by simp⟩⟩
  mul_mem' {a b} ha hb := by
    have hm {x₁ x₂ y₁ y₂ : New.𝔸f E} (hy₁ : y₁ ∈ New.Ô E) (hy₂ : y₂ ∈ New.Ô E)
        (hx₁ : x₁ = 1 + (M₀ : ℤ) • y₁) (hx₂ : x₂ = 1 + (M₀ : ℤ) • y₂) :
        ∃ y ∈ New.Ô E, x₁ * x₂ = 1 + (M₀ : ℤ) • y :=
      ⟨y₁ + y₂ + (M₀ : ℤ) • (y₁ * y₂), (New.Ô E).add_mem ((New.Ô E).add_mem hy₁ hy₂)
        ((New.Ô E).toAddSubgroup.zsmul_mem ((New.Ô E).mul_mem hy₁ hy₂) _), by
        rw [hx₁, hx₂]; simp [zsmul_eq_mul]; ring⟩
    exact ⟨hm ha.1.choose_spec.1 hb.1.choose_spec.1 ha.1.choose_spec.2 hb.1.choose_spec.2, by
      simpa [mul_inv_rev] using hm hb.2.choose_spec.1 ha.2.choose_spec.1
        hb.2.choose_spec.2 ha.2.choose_spec.2⟩
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

lemma isOpen_finAdeleCongr (E : Type) [Field E] [NumberField E] {M₀ : ℕ} (hM₀ : M₀ ≠ 0) :
    IsOpen (finAdeleCongr E M₀ : Set (New.𝔸f E)ˣ) := by
  let uM := (New.isUnit_natCast_finAdele (E := E) hM₀).unit
  let T_E : New.𝔸f E → New.𝔸f E := fun z ↦ uM⁻¹.val * (z - 1)
  let U_E : Set (New.𝔸f E) := T_E ⁻¹' (New.Ô E : Set (New.𝔸f E))
  have hU_E : IsOpen U_E := New.isOpen_Ô.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have heq (z : New.𝔸f E) : z ∈ U_E ↔ ∃ y ∈ New.Ô E, z = 1 + (M₀ : ℤ) • y := by
    have hu_eq : ((M₀ : ℤ) : New.𝔸f E) = uM.val := by simp [uM]
    refine ⟨fun hz ↦ ⟨T_E z, hz, ?_⟩, fun ⟨y, hy, hy_eq⟩ ↦ ?_⟩
    · dsimp [T_E]; rw [zsmul_eq_mul, hu_eq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]; ring
    · change T_E z ∈ New.Ô E
      rw [hy_eq, zsmul_eq_mul, hu_eq]; dsimp [T_E]
      rw [add_sub_cancel_left, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      exact hy
  have hcar : (finAdeleCongr E M₀ : Set (New.𝔸f E)ˣ) = {e | e.val ∈ U_E ∧ e⁻¹.val ∈ U_E} := by
    ext e; simp [finAdeleCongr, heq]
  rw [hcar]
  exact (hU_E.preimage (continuous_fst.comp Units.isInducing_embedProduct.continuous)).inter
    (hU_E.preimage (MulOpposite.continuous_unop.comp
      (continuous_snd.comp Units.isInducing_embedProduct.continuous)))

omit [IsTotallyReal F] in
def quatAdelicOrderSubring (D : QuatAlg F) (𝒪 : D.QuatOrder) : Subring D.AdelicRing where
  carrier := {x | ∀ v : New.FinPlace F, quatMap (New.evalAt v) x ∈ D.localOrder 𝒪 v}
  one_mem' v := by rw [map_one]; exact (D.localOrder 𝒪 v).one_mem
  mul_mem' ha hb v := by rw [map_mul]; exact (D.localOrder 𝒪 v).mul_mem (ha v) (hb v)
  zero_mem' v := by rw [map_zero]; exact (D.localOrder 𝒪 v).zero_mem
  add_mem' ha hb v := by rw [map_add]; exact (D.localOrder 𝒪 v).add_mem (ha v) (hb v)
  neg_mem' ha v := by rw [map_neg]; exact (D.localOrder 𝒪 v).neg_mem (ha v)

omit [IsTotallyReal F] in
def quatAdelicCongr (D : QuatAlg F) (𝒪 : D.QuatOrder) (M₀ : ℕ) : Subgroup D.QuatAdelic where
  carrier := {q | (∃ y ∈ quatAdelicOrderSubring D 𝒪, q.val = 1 + (M₀ : ℤ) • y) ∧
    (∃ y' ∈ quatAdelicOrderSubring D 𝒪, q⁻¹.val = 1 + (M₀ : ℤ) • y')}
  one_mem' := ⟨⟨0, (quatAdelicOrderSubring D 𝒪).zero_mem, by simp⟩,
    ⟨0, (quatAdelicOrderSubring D 𝒪).zero_mem, by simp⟩⟩
  mul_mem' {a b} ha hb := by
    let S_D := quatAdelicOrderSubring D 𝒪
    have hm {x₁ x₂ y₁ y₂ : D.AdelicRing} (hy₁ : y₁ ∈ S_D) (hy₂ : y₂ ∈ S_D)
        (hx₁ : x₁ = 1 + (M₀ : ℤ) • y₁) (hx₂ : x₂ = 1 + (M₀ : ℤ) • y₂) :
        ∃ y ∈ S_D, x₁ * x₂ = 1 + (M₀ : ℤ) • y := by
      refine ⟨y₁ + y₂ + (M₀ : ℤ) • (y₁ * y₂), S_D.add_mem (S_D.add_mem hy₁ hy₂)
        (S_D.toAddSubgroup.zsmul_mem (S_D.mul_mem hy₁ hy₂) _), ?_⟩
      rw [hx₁, hx₂, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul]
      simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
    exact ⟨hm ha.1.choose_spec.1 hb.1.choose_spec.1 ha.1.choose_spec.2 hb.1.choose_spec.2, by
      simpa [mul_inv_rev] using hm hb.2.choose_spec.1 ha.2.choose_spec.1
        hb.2.choose_spec.2 ha.2.choose_spec.2⟩
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma isOpen_quatAdelicCongr (D : QuatAlg F) (𝒪 : D.QuatOrder) {M₀ : ℕ} (hM₀ : M₀ ≠ 0) :
    IsOpen (quatAdelicCongr D 𝒪 M₀ : Set D.QuatAdelic) := by
  let S_D := quatAdelicOrderSubring D 𝒪
  let uM := (New.isUnit_natCast_finAdele (E := F) hM₀).unit
  let T_D : D.AdelicRing → D.AdelicRing :=
    fun z ↦ ⟨uM⁻¹.val * (z.re - 1), uM⁻¹.val * z.imI, uM⁻¹.val * z.imJ, uM⁻¹.val * z.imK⟩
  let eqvD := QuaternionAlgebra.equivTuple (algebraMap F (New.𝔸f F) D.a) 0 (algebraMap F (New.𝔸f F) D.b)
  have hT_D : Continuous T_D := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const.mul (((continuous_apply 0).comp (continuous_induced_dom : Continuous eqvD)).sub continuous_const)
    · exact continuous_const.mul ((continuous_apply 1).comp (continuous_induced_dom : Continuous eqvD))
    · exact continuous_const.mul ((continuous_apply 2).comp (continuous_induced_dom : Continuous eqvD))
    · exact continuous_const.mul ((continuous_apply 3).comp (continuous_induced_dom : Continuous eqvD)))
  let U_D : Set D.AdelicRing := T_D ⁻¹' (S_D : Set D.AdelicRing)
  have hU_D : IsOpen U_D := (isOpen_quatAdelicOrder 𝒪).preimage hT_D
  have hmul (x : New.𝔸f F) : uM.val * (uM⁻¹.val * x) = x := by
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hmul' (x : New.𝔸f F) : uM⁻¹.val * (uM.val * x) = x := by
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have heq (z : D.AdelicRing) : z ∈ U_D ↔ ∃ y ∈ S_D, z = 1 + (M₀ : ℤ) • y := by
    have hu_eq : (M₀ : New.𝔸f F) = uM.val := rfl
    constructor
    · intro hz
      refine ⟨T_D z, hz, QuaternionAlgebra.ext ?_ ?_ ?_ ?_⟩ <;>
        simp [zsmul_eq_mul, hu_eq, T_D, hmul]
    · rintro ⟨y, hy, rfl⟩
      have hT : T_D (1 + (M₀ : ℤ) • y) = y := QuaternionAlgebra.ext
        (by simp [T_D, zsmul_eq_mul, hu_eq, hmul'])
        (by simp [T_D, zsmul_eq_mul, hu_eq, hmul'])
        (by simp [T_D, zsmul_eq_mul, hu_eq, hmul'])
        (by simp [T_D, zsmul_eq_mul, hu_eq, hmul'])
      change T_D (1 + (M₀ : ℤ) • y) ∈ S_D; rwa [hT]
  have hcar : (quatAdelicCongr D 𝒪 M₀ : Set D.QuatAdelic) = {q | q.val ∈ U_D ∧ q⁻¹.val ∈ U_D} := by
    ext q; simp [quatAdelicCongr, heq, S_D]
  rw [hcar]
  exact (hU_D.preimage (continuous_fst.comp Units.isInducing_embedProduct.continuous)).inter
    (hU_D.preimage (MulOpposite.continuous_unop.comp
      (continuous_snd.comp Units.isInducing_embedProduct.continuous)))

end Lib.HilbertGalois.Carayol
