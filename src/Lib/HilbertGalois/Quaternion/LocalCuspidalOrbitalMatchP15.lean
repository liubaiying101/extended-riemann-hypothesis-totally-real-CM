module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP14
import Lib.HilbertGalois.Quaternion.MaximalOrders
import Lib.HilbertGalois.Quaternion.OrderPatching
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivMaxOrder

omit [NumberField.IsTotallyReal F] in
lemma exists_open_divMaxOrderSubring (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) :
    ∃ N : ℕ, ∀ u : D.atFinPlace v₀,
      (∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (-(N : ℤ))) →
      u ∈ divMaxOrderSubring D v₀ hram := by
  let K := New.LocField v₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_v_le_exp v₀ (algebraMap F K D.a)
  obtain ⟨N₂, hN₂⟩ := exists_nat_v_le_exp v₀ (algebraMap F K D.b)
  refine ⟨N₁ + N₂, fun u hu => ?_⟩
  change Valued.v (quatNrd u) ≤ 1
  rw [show quatNrd u = u.re ^ 2 - algebraMap F K D.a * u.imI ^ 2 -
      algebraMap F K D.b * u.imJ ^ 2 + algebraMap F K D.a * algebraMap F K D.b * u.imK ^ 2 by
    simp [quatNrd, sq]; ring]
  have hre : Valued.v (u.re ^ 2) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le ((hu 0).trans (WithZero.exp_le_exp.mpr (by omega)))
  have hi : Valued.v (algebraMap F K D.a * u.imI ^ 2) ≤ 1 := by
    rw [map_mul, map_pow]
    calc Valued.v (algebraMap F K D.a) * Valued.v u.imI ^ 2
        ≤ WithZero.exp (N₁ : ℤ) * WithZero.exp (-((N₁ + N₂ : ℕ) : ℤ)) ^ 2 := by
          gcongr
          · exact zero_le
          · exact hu 1
      _ = WithZero.exp ((N₁ : ℤ) + 2 * -((N₁ + N₂ : ℕ) : ℤ)) := by
          rw [sq, ← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega
      _ ≤ 1 := WithZero.exp_le_exp.mpr (by omega)
  have hj : Valued.v (algebraMap F K D.b * u.imJ ^ 2) ≤ 1 := by
    rw [map_mul, map_pow]
    calc Valued.v (algebraMap F K D.b) * Valued.v u.imJ ^ 2
        ≤ WithZero.exp (N₂ : ℤ) * WithZero.exp (-((N₁ + N₂ : ℕ) : ℤ)) ^ 2 := by
          gcongr
          · exact zero_le
          · exact hu 2
      _ = WithZero.exp ((N₂ : ℤ) + 2 * -((N₁ + N₂ : ℕ) : ℤ)) := by
          rw [sq, ← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega
      _ ≤ 1 := WithZero.exp_le_exp.mpr (by omega)
  have hk : Valued.v (algebraMap F K D.a * algebraMap F K D.b * u.imK ^ 2) ≤ 1 := by
    rw [map_mul, map_mul, map_pow]
    calc Valued.v (algebraMap F K D.a) * Valued.v (algebraMap F K D.b) * Valued.v u.imK ^ 2
        ≤ WithZero.exp (N₁ : ℤ) * WithZero.exp (N₂ : ℤ) *
            WithZero.exp (-((N₁ + N₂ : ℕ) : ℤ)) ^ 2 := by
          gcongr
          · exact zero_le
          · exact hu 3
      _ = WithZero.exp ((N₁ : ℤ) + (N₂ : ℤ) + 2 * -((N₁ + N₂ : ℕ) : ℤ)) := by
          rw [sq, ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega
      _ ≤ 1 := WithZero.exp_le_exp.mpr (by omega)
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le
    ((Valuation.map_sub _ _ _).trans (max_le hre hi)) hj)) hk)

omit [NumberField.IsTotallyReal F] in
lemma localOrder_maximal_eq_valLeOne (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    D.localOrder 𝒪 v₀ = divMaxOrderSubring D v₀ hram := by
  classical
  have hle_sub : D.localOrder 𝒪 v₀ ≤ divMaxOrderSubring D v₀ hram := by
    rw [QuatAlg.localOrder, Subring.closure_le]
    rintro z (⟨r, rfl⟩ | ⟨x, hx, rfl⟩)
    · change Valued.v (quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀))) ≤ 1
      rw [show quatNrd (algebraMap (New.LocField v₀) (D.atFinPlace v₀) (r : New.LocField v₀)) =
        (r : New.LocField v₀) ^ 2 by simp [quatNrd, sq], map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp r.property)
    · obtain ⟨_, ⟨y, hy⟩⟩ := D.order_trd_nrd_mem_int 𝒪 hx
      change Valued.v (quatNrd (quatMap (algebraMap F (New.LocField v₀)) x)) ≤ 1
      have hnrd_map : quatNrd (quatMap (algebraMap F (New.LocField v₀)) x) =
          algebraMap F (New.LocField v₀) (D.nrd x) := by
        rcases x with ⟨x₀, x₁, x₂, x₃⟩
        simp [quatMap, quatNrd, QuatAlg.nrd]
      rw [hnrd_map, ← hy, ← IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField v₀)]
      exact (algebraMap (𝓞 F) (New.LocInt v₀) y).property
  let L (w : New.FinPlace F) : Subring (D.atFinPlace w) :=
    if h : w = v₀ then h ▸ divMaxOrderSubring D v₀ hram else D.localOrder 𝒪 w
  have hint (w : New.FinPlace F) (hw : w ∈ ({v₀} : Finset (New.FinPlace F))) (r : New.LocInt w) :
      algebraMap (New.LocField w) (D.atFinPlace w) (r : New.LocField w) ∈ L w := by
    rcases Finset.mem_singleton.mp hw with rfl
    dsimp only [L]; rw [dite_eq_left rfl]
    change Valued.v (quatNrd (algebraMap (New.LocField w) (D.atFinPlace w) (r : New.LocField w))) ≤ 1
    rw [show quatNrd (algebraMap (New.LocField w) (D.atFinPlace w) (r : New.LocField w)) =
      (r : New.LocField w) ^ 2 by simp [quatNrd, sq], map_pow]
    exact pow_le_one₀ zero_le (New.mem_LocInt.mp r.property)
  obtain ⟨𝒪', h𝒪'C, h𝒪'loc⟩ := exists_patchedOrder_aux D 𝒪 {v₀} L
    (fun w hw => dite_eq_right (Finset.notMem_singleton.mp hw))
    hint
    (fun w hw => by rcases Finset.mem_singleton.mp hw with rfl; simpa [L] using exists_open_divMaxOrderSubring D w hram)
    (fun w hw => by rcases Finset.mem_singleton.mp hw with rfl; simpa [L] using exists_bdd_divMaxOrderSubring D w hram)
  have hle : 𝒪.carrier ≤ 𝒪'.carrier := fun x hx => by
    change x ∈ (𝒪'.carrier : Set D.Carrier)
    rw [h𝒪'C]
    intro w
    by_cases hw : w = v₀
    · subst hw; dsimp only [L]; rw [dite_eq_left rfl]
      exact hle_sub (Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩))
    · dsimp only [L]; rw [dite_eq_right hw]
      exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  have heq : 𝒪'.carrier = 𝒪.carrier := le_antisymm (hmax 𝒪' hle) hle
  have hloc_eq := h𝒪'loc v₀
  rw [show D.localOrder 𝒪' v₀ = D.localOrder 𝒪 v₀ from by simp [QuatAlg.localOrder, heq],
    show L v₀ = divMaxOrderSubring D v₀ hram from dite_eq_left rfl] at hloc_eq
  exact hloc_eq

def addSubgroup_quotient_equiv_prod {G : Type*} [AddCommGroup G]
    (A B C : AddSubgroup G) (hAB : A ≤ B) (hBC : B ≤ C) :
    (C ⧸ A.addSubgroupOf C) ≃ (B ⧸ A.addSubgroupOf B) × (C ⧸ B.addSubgroupOf C) := by
  let πBC : C →+ (C ⧸ B.addSubgroupOf C) := QuotientAddGroup.mk' (B.addSubgroupOf C)
  have hπBC_ker (c : C) : πBC c = 0 ↔ c.1 ∈ B := QuotientAddGroup.eq_zero_iff c
  let toFun : (C ⧸ A.addSubgroupOf C) → (B ⧸ A.addSubgroupOf B) × (C ⧸ B.addSubgroupOf C) := fun z =>
    let y : C ⧸ B.addSubgroupOf C := πBC z.out
    (QuotientAddGroup.mk ⟨z.out.1 - y.out.1, by
        have hy : πBC ⟨z.out.1 - y.out.1, C.sub_mem z.out.2 y.out.2⟩ = 0 := by
          have : (⟨z.out.1 - y.out.1, C.sub_mem z.out.2 y.out.2⟩ : C) = z.out - y.out := rfl
          rw [this, map_sub, sub_eq_zero]
          exact (Quotient.out_eq' y).symm
        exact (hπBC_ker _).mp hy⟩, y)
  let invFun : (B ⧸ A.addSubgroupOf B) × (C ⧸ B.addSubgroupOf C) → (C ⧸ A.addSubgroupOf C) := fun p =>
    QuotientAddGroup.mk ⟨p.1.out.1 + p.2.out.1, C.add_mem (hBC p.1.out.2) p.2.out.2⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro z
    dsimp only [toFun, invFun]
    let y := πBC z.out
    let d : B := ⟨z.out.1 - y.out.1, by
      have hy : πBC ⟨z.out.1 - y.out.1, C.sub_mem z.out.2 y.out.2⟩ = 0 := by
        have : (⟨z.out.1 - y.out.1, C.sub_mem z.out.2 y.out.2⟩ : C) = z.out - y.out := rfl
        rw [this, map_sub, sub_eq_zero]
        exact (Quotient.out_eq' y).symm
      exact (hπBC_ker _).mp hy⟩
    let qd : B ⧸ A.addSubgroupOf B := QuotientAddGroup.mk d
    conv_rhs => rw [← Quotient.out_eq' z]
    change QuotientAddGroup.mk ⟨qd.out.1 + y.out.1, C.add_mem (hBC qd.out.2) y.out.2⟩ =
      QuotientAddGroup.mk z.out
    rw [QuotientAddGroup.eq]
    have hdiff : qd.out.1 - d.1 ∈ A := by
      have heq := QuotientAddGroup.eq.mp (Quotient.out_eq' qd)
      have heq' : (-qd.out + d).1 ∈ A := heq
      convert A.neg_mem heq' using 1
      change qd.out.1 - d.1 = -(-qd.out.1 + d.1)
      abel
    have hout_z : (-(⟨qd.out.1 + y.out.1, C.add_mem (hBC qd.out.2) y.out.2⟩ : C) + z.out).1 =
        -(qd.out.1 - d.1) := by
      change -(qd.out.1 + y.out.1) + z.out.1 = -(qd.out.1 - (z.out.1 - y.out.1))
      abel
    change (-(⟨qd.out.1 + y.out.1, _⟩ : C) + z.out).1 ∈ A
    rw [hout_z]
    exact A.neg_mem hdiff
  · rintro ⟨x, y⟩
    dsimp only [toFun, invFun]
    let z : C := ⟨x.out.1 + y.out.1, C.add_mem (hBC x.out.2) y.out.2⟩
    let qz : C ⧸ A.addSubgroupOf C := QuotientAddGroup.mk z
    have hz_out : qz.out.1 - z.1 ∈ A := by
      have heq := QuotientAddGroup.eq.mp (Quotient.out_eq' qz)
      have heq' : (-qz.out + z).1 ∈ A := heq
      convert A.neg_mem heq' using 1
      change qz.out.1 - z.1 = -(-qz.out.1 + z.1)
      abel
    have hy_eq : πBC qz.out = y := by
      have h1 : πBC qz.out = πBC z := by
        rw [← sub_eq_zero, ← map_sub, hπBC_ker]
        exact hAB hz_out
      have h2 : πBC z = πBC y.out := by
        rw [← sub_eq_zero, ← map_sub, hπBC_ker]
        change (x.out.1 + y.out.1) - y.out.1 ∈ B
        simp
      rw [h1, h2]
      exact Quotient.out_eq' y
    have hy_out : (πBC qz.out).out.1 = y.out.1 := congrArg (fun t => t.out.1) hy_eq
    have hd_mem_B : qz.out.1 - (πBC qz.out).out.1 ∈ B := by
      have hy : πBC ⟨qz.out.1 - (πBC qz.out).out.1, C.sub_mem qz.out.2 (πBC qz.out).out.2⟩ = 0 := by
        have : (⟨qz.out.1 - (πBC qz.out).out.1, C.sub_mem qz.out.2 (πBC qz.out).out.2⟩ : C) =
            qz.out - (πBC qz.out).out := rfl
        rw [this, map_sub, sub_eq_zero]
        exact (Quotient.out_eq' (πBC qz.out)).symm
      exact (hπBC_ker _).mp hy
    refine Prod.ext ?_ hy_eq
    conv_rhs => rw [← Quotient.out_eq' x]
    change QuotientAddGroup.mk ⟨qz.out.1 - (πBC qz.out).out.1, hd_mem_B⟩ = QuotientAddGroup.mk x.out
    rw [QuotientAddGroup.eq]
    have hval : (-(⟨qz.out.1 - (πBC qz.out).out.1, hd_mem_B⟩ : B) + x.out).1 = -(qz.out.1 - z.1) := by
      change -(qz.out.1 - (πBC qz.out).out.1) + x.out.1 = -(qz.out.1 - (x.out.1 + y.out.1))
      rw [hy_out]; abel
    change (-(⟨qz.out.1 - (πBC qz.out).out.1, hd_mem_B⟩ : B) + x.out).1 ∈ A
    rw [hval]
    exact A.neg_mem hz_out

omit [NumberField.IsTotallyReal F] in
lemma locInt_residue_eq_zero_iff (v₀ : New.FinPlace F) (r : New.LocInt v₀) :
    IsLocalRing.residue (New.LocInt v₀) r = 0 ↔ Valued.v (r : New.LocField v₀) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnot
    refine lt_of_le_of_ne (New.mem_LocInt.mp r.property) fun h1 => hnot ?_
    have hr0 : (r : New.LocField v₀) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : Valued.v ((r : New.LocField v₀)⁻¹) ≤ 1 := by rw [map_inv₀, h1, inv_one]
    exact ⟨⟨r, ⟨(r : New.LocField v₀)⁻¹, New.mem_LocInt.mpr hinv⟩,
      Subtype.ext (mul_inv_cancel₀ hr0), Subtype.ext (inv_mul_cancel₀ hr0)⟩, rfl⟩
  · rintro hlt ⟨u, rfl⟩
    have hmul : Valued.v (u.1 : New.LocField v₀) * Valued.v (u.inv : New.LocField v₀) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, u.val_inv, Subring.coe_one, map_one]
    have hle : Valued.v (u.1 : New.LocField v₀) * Valued.v (u.inv : New.LocField v₀) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le (New.mem_LocInt.mp u.inv.property)) hlt
    exact (ne_of_lt hle) hmul

omit [NumberField.IsTotallyReal F] in
def locIntPowIdeal (v₀ : New.FinPlace F) (n : ℕ) : AddSubgroup (New.LocInt v₀) where
  carrier := {r : New.LocInt v₀ | Valued.v (r : New.LocField v₀) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Valued.v ((a + b : New.LocInt v₀) : New.LocField v₀) ≤ WithZero.exp (-(n : ℤ))
    rw [Subring.coe_add]
    exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  neg_mem' {a} ha := by
    change Valued.v ((-a : New.LocInt v₀) : New.LocField v₀) ≤ WithZero.exp (-(n : ℤ))
    rw [Subring.coe_neg, Valuation.map_neg]
    exact ha

omit [NumberField.IsTotallyReal F] in
lemma card_fin_locInt_mod_pi_pow (v₀ : New.FinPlace F) (n : ℕ) :
    Finite (New.LocInt v₀ ⧸ locIntPowIdeal v₀ n) ∧
    Nat.card (New.LocInt v₀ ⧸ locIntPowIdeal v₀ n) = v₀.q ^ n := by
  let R := New.LocInt v₀
  let K := New.LocField v₀
  let k := New.ResField v₀
  have _ : Finite k := New.instFiniteResField v₀
  let I : ℕ → AddSubgroup R := locIntPowIdeal v₀
  have hI_le (m : ℕ) : I (m + 1) ≤ I m := fun r (hr : Valued.v (r : K) ≤ _) =>
    hr.trans (WithZero.exp_le_exp.mpr (by omega))
  let ϖ : K := New.uniformizer v₀
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hmid (m : ℕ) : (I m ⧸ (I (m + 1)).addSubgroupOf (I m)) ≃ k := by
    let φ : I m → k := fun r =>
      IsLocalRing.residue R ⟨(r.1 : K) / ϖ ^ m, New.mem_LocInt.mpr (by
        rw [map_div₀, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul]
        have hr : Valued.v (r.1 : K) ≤ WithZero.exp (-(m : ℤ)) := r.2
        rw [div_le_one₀ (by simp)]
        convert hr using 2
        omega)⟩
    have hφ_ker (r s : I m) : φ r = φ s ↔ (-r + s) ∈ (I (m + 1)).addSubgroupOf (I m) := by
      have hsub_eq : φ s - φ r = IsLocalRing.residue R ⟨(((-r + s).1 : R) : K) / ϖ ^ m,
          New.mem_LocInt.mpr (by
            rw [map_div₀, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul, div_le_one₀ (by simp)]
            have hrs : Valued.v (((-r + s).1 : R) : K) ≤ WithZero.exp (-(m : ℤ)) :=
              (I m).add_mem ((I m).neg_mem r.2) s.2
            convert hrs using 2; omega)⟩ := by
        dsimp only [φ]
        rw [← map_sub]
        congr 1
        ext1
        push_cast
        ring
      have heq_iff : φ r = φ s ↔ φ s - φ r = 0 := by rw [sub_eq_zero, eq_comm]
      rw [heq_iff, hsub_eq, locInt_residue_eq_zero_iff]
      change Valued.v ((((-r + s).1 : R) : K) / ϖ ^ m) < 1 ↔
        Valued.v ((((-r + s).1 : R) : K)) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ))
      rw [map_div₀, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul,
        div_lt_iff₀ (by simp), one_mul]
      rcases eq_or_ne ((((-r + s).1 : R) : K)) 0 with h0 | hne
      · rw [h0, map_zero]; simp
      · obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hne)
        rw [← ht, show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
          WithZero.exp_lt_exp, WithZero.exp_le_exp]
        omega
    let f : (I m ⧸ (I (m + 1)).addSubgroupOf (I m)) → k :=
      fun q => Quotient.liftOn' q φ (fun a b h => by
        have hab := QuotientAddGroup.leftRel_apply.mp h
        exact (hφ_ker a b).mpr hab)
    refine Equiv.ofBijective f ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using QuotientAddGroup.induction_on with | _ a =>
      induction q₂ using QuotientAddGroup.induction_on with | _ b =>
      exact QuotientAddGroup.eq.mpr ((hφ_ker a b).mp hq)
    · intro x
      obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective x
      let r : I m := ⟨⟨(u : K) * ϖ ^ m, New.mem_LocInt.mpr (by
        rw [map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul]
        exact mul_le_one' (New.mem_LocInt.mp u.property) (WithZero.exp_le_exp.mpr (by omega)))⟩, by
        change Valued.v ((u : K) * ϖ ^ m) ≤ WithZero.exp (-(m : ℤ))
        rw [map_mul, map_pow, hϖ_val, ← WithZero.exp_nsmul, nsmul_eq_mul,
          show (m : ℤ) * -1 = -(m : ℤ) from by ring]
        have hu_le : Valued.v (u : K) ≤ 1 := New.mem_LocInt.mp u.property
        simpa [one_mul] using mul_le_mul_of_nonneg_right hu_le (zero_le : 0 ≤ WithZero.exp (-(m : ℤ)))⟩
      refine ⟨QuotientAddGroup.mk r, ?_⟩
      change φ r = IsLocalRing.residue R u
      exact congrArg (IsLocalRing.residue R) (Subtype.ext (by simp [r, hϖ_ne]))
  induction n with
  | zero =>
    have hI0 : I 0 = ⊤ := eq_top_iff.mpr fun r _ => New.mem_LocInt.mp r.property
    have _ : Subsingleton (R ⧸ I 0) := by
      rw [hI0]; exact QuotientAddGroup.subsingleton_quotient_top
    exact ⟨inferInstance, by rw [Nat.card_eq_one_iff_exists.mpr ⟨0, fun x => Subsingleton.elim x 0⟩, pow_zero]⟩
  | succ n ih =>
    obtain ⟨hfin_n, hcard_n⟩ := ih
    have heqv := addSubgroup_quotient_equiv_prod (I (n + 1)) (I n) ⊤ (hI_le n) le_top
    have _ : Finite (I n ⧸ (I (n + 1)).addSubgroupOf (I n)) := Finite.of_equiv k (hmid n).symm
    have hcard_mid : Nat.card (I n ⧸ (I (n + 1)).addSubgroupOf (I n)) = v₀.q := by
      rw [Nat.card_congr (hmid n)]; exact New.card_ResField v₀
    have heqv' : (R ⧸ I (n + 1)) ≃ (I n ⧸ (I (n + 1)).addSubgroupOf (I n)) × (R ⧸ I n) := by
      refine (Equiv.trans ?_ heqv).trans (Equiv.prodCongr (Equiv.refl _) ?_)
      · exact (QuotientAddGroup.congr ((I (n + 1)).addSubgroupOf ⊤) (I (n + 1))
          (AddSubgroup.topEquiv (G := R))
          (by ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
              exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩)).symm.toEquiv
      · exact (QuotientAddGroup.congr ((I n).addSubgroupOf ⊤) (I n)
          (AddSubgroup.topEquiv (G := R))
          (by ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
              exact ⟨fun ⟨a, ha, hae⟩ => hae ▸ ha, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩)).toEquiv
    have hfin_succ : Finite (R ⧸ I (n + 1)) := Finite.of_equiv _ heqv'.symm
    refine ⟨hfin_succ, ?_⟩
    rw [Nat.card_congr heqv', Nat.card_prod, hcard_mid, hcard_n, pow_succ']

end DivMaxOrder

end Lib.HilbertGalois.LCO
