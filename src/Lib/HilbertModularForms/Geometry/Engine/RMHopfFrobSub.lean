module

public import Lib.HilbertModularForms.Geometry.Engine.RMHopfConv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMHopfInvMem
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section
noncomputable section
open TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine

theorem rmHopf_exists_frobInvHopf {k S : Type} [Field k] [CommRing S] [Algebra k S]
    [FiniteDimensional k S] (H : FiniteCommHopfAlg k S) (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ H_inv : FiniteCommHopfAlg k (rmHopfFrobInvSubalg H p),
      (∀ h : rmHopfFrobInvSubalg H p,
        Algebra.TensorProduct.map (rmHopfFrobInvSubalg H p).val
          (rmHopfFrobInvSubalg H p).val (H_inv.comul h) = H.comul h.val) ∧
      (∀ h : rmHopfFrobInvSubalg H p, H_inv.counit h = H.counit h.val) := by
  let H_inv := rmHopfFrobInvSubalg H p
  obtain ⟨r, hr, hcomul⟩ := comul_mem_frobeniusInvariant H p
  let ι : H_inv ⊗[k] H_inv →ₐ[k] S ⊗[k] S := Algebra.TensorProduct.map H_inv.val H_inv.val
  have hι_inj : Function.Injective ι :=
    Function.LeftInverse.injective (g := TensorProduct.map r r) fun x ↦ by
      induction x using TensorProduct.inductionOn <;> simp_all [ι, map_add]
  have hι3_inj : Function.Injective (Algebra.TensorProduct.map H_inv.val ι) :=
    Function.LeftInverse.injective (g := TensorProduct.map r (TensorProduct.map r r)) fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a bc =>
        induction bc using TensorProduct.inductionOn <;> simp_all [ι, tmul_add, map_add]
      | add _ _ h1 h2 => simp_all [map_add]
  let comul_inv : H_inv →ₐ[k] H_inv ⊗[k] H_inv :=
    { toFun := fun h ↦ TensorProduct.map r r (H.comul h.1)
      map_one' := hι_inj (by rw [hcomul]; simp [ι])
      map_mul' := fun a b ↦ hι_inj (by
        change ι (TensorProduct.map r r (H.comul (a.1 * b.1))) =
          ι (TensorProduct.map r r (H.comul a.1) * TensorProduct.map r r (H.comul b.1))
        rw [map_mul ι, ← Subalgebra.coe_mul, hcomul (a * b), Subalgebra.coe_mul, map_mul,
          hcomul a, hcomul b])
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [map_add]
      commutes' := fun c ↦ hι_inj (by
        rw [hcomul, AlgHom.commutes]
        change H.comul (algebraMap k S c) = algebraMap k (S ⊗[k] S) c
        exact AlgHom.commutes H.comul c) }
  let counit_inv : H_inv →ₐ[k] k := H.counit.comp H_inv.val
  let antipode_inv : H_inv →ₐ[k] H_inv :=
    { toFun := fun h ↦ ⟨H.antipode h.1, antipode_mem_frobeniusInvariant H p h.2⟩
      map_one' := Subtype.ext (map_one H.antipode)
      map_mul' := fun a b ↦ Subtype.ext (map_mul H.antipode a.1 b.1)
      map_zero' := Subtype.ext (map_zero H.antipode)
      map_add' := fun a b ↦ Subtype.ext (map_add H.antipode a.1 b.1)
      commutes' := fun c ↦ Subtype.ext (AlgHom.commutes H.antipode c) }
  refine ⟨⟨comul_inv, counit_inv, antipode_inv, ?_, ?_, ?_, ?_, ?_⟩,
    fun h ↦ hcomul h, fun _ ↦ rfl⟩
  · apply AlgHom.ext; intro h; apply hι3_inj
    have hl : (Algebra.TensorProduct.map H_inv.val ι).comp
        (Algebra.TensorProduct.assoc k k k H_inv H_inv H_inv).toAlgHom =
        (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
          (Algebra.TensorProduct.map ι H_inv.val) := by
      apply Algebra.TensorProduct.ext'; intro ab c
      induction ab using TensorProduct.inductionOn <;>
        simp_all [ι, add_tmul, map_add, Algebra.TensorProduct.assoc_tmul]
    have hm1 : (Algebra.TensorProduct.map ι H_inv.val).comp
        (Algebra.TensorProduct.map comul_inv (AlgHom.id k H_inv)) =
        (Algebra.TensorProduct.map H.comul (AlgHom.id k S)).comp ι :=
      Algebra.TensorProduct.ext' fun a b ↦ by
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change (ι (comul_inv a)) ⊗ₜ[k] H_inv.val b = H.comul a.1 ⊗ₜ[k] H_inv.val b
        rw [show ι (comul_inv a) = H.comul a.1 from hcomul a]
    have hm2 : (Algebra.TensorProduct.map H_inv.val ι).comp
        (Algebra.TensorProduct.map (AlgHom.id k H_inv) comul_inv) =
        (Algebra.TensorProduct.map (AlgHom.id k S) H.comul).comp ι :=
      Algebra.TensorProduct.ext' fun a b ↦ by
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change H_inv.val a ⊗ₜ[k] ι (comul_inv b) = H_inv.val a ⊗ₜ[k] H.comul b.1
        rw [show ι (comul_inv b) = H.comul b.1 from hcomul b]
    simp only [AlgHom.comp_apply]
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.map H_inv.val ι)
        (Algebra.TensorProduct.assoc k k k H_inv H_inv H_inv).toAlgHom, hl, AlgHom.comp_apply,
      ← AlgHom.comp_apply (Algebra.TensorProduct.map ι H_inv.val), hm1, AlgHom.comp_apply,
      show ι (comul_inv h) = H.comul h.1 from hcomul h,
      ← AlgHom.comp_apply (Algebra.TensorProduct.map H_inv.val ι), hm2, AlgHom.comp_apply,
      show ι (comul_inv h) = H.comul h.1 from hcomul h]
    exact AlgHom.congr_fun H.coassoc h.1
  · apply AlgHom.ext; intro h; apply Subtype.ext
    have hm : H_inv.val.comp ((Algebra.TensorProduct.lid k H_inv).toAlgHom.comp
        (Algebra.TensorProduct.map counit_inv (AlgHom.id k H_inv))) =
        (Algebra.TensorProduct.lid k S).toAlgHom.comp
          ((Algebra.TensorProduct.map H.counit (AlgHom.id k S)).comp ι) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [ι, counit_inv]
    change H_inv.val (((Algebra.TensorProduct.lid k H_inv).toAlgHom.comp
      (Algebra.TensorProduct.map counit_inv (AlgHom.id k H_inv))) (comul_inv h)) = h.1
    rw [← AlgHom.comp_apply H_inv.val, hm, AlgHom.comp_apply, AlgHom.comp_apply,
      show ι (comul_inv h) = H.comul h.1 from hcomul h]
    exact AlgHom.congr_fun H.counit_left h.1
  · apply AlgHom.ext; intro h; apply Subtype.ext
    have hm : H_inv.val.comp ((Algebra.TensorProduct.rid k k H_inv).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H_inv) counit_inv)) =
        (Algebra.TensorProduct.rid k k S).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k S) H.counit).comp ι) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [ι, counit_inv]
    change H_inv.val (((Algebra.TensorProduct.rid k k H_inv).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H_inv) counit_inv)) (comul_inv h)) = h.1
    rw [← AlgHom.comp_apply H_inv.val, hm, AlgHom.comp_apply, AlgHom.comp_apply,
      show ι (comul_inv h) = H.comul h.1 from hcomul h]
    exact AlgHom.congr_fun H.counit_right h.1
  · apply AlgHom.ext; intro h; apply Subtype.ext
    have hm : H_inv.val.comp ((Algebra.TensorProduct.lmul' k (S := H_inv)).comp
        (Algebra.TensorProduct.map antipode_inv (AlgHom.id k H_inv))) =
        (Algebra.TensorProduct.lmul' k (S := S)).comp
          ((Algebra.TensorProduct.map H.antipode (AlgHom.id k S)).comp ι) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [ι, antipode_inv]
    change H_inv.val (((Algebra.TensorProduct.lmul' k (S := H_inv)).comp
      (Algebra.TensorProduct.map antipode_inv (AlgHom.id k H_inv))) (comul_inv h)) =
      H_inv.val ((Algebra.ofId k H_inv) (counit_inv h))
    rw [← AlgHom.comp_apply H_inv.val, hm, AlgHom.comp_apply, AlgHom.comp_apply,
      show ι (comul_inv h) = H.comul h.1 from hcomul h]
    exact AlgHom.congr_fun H.antipode_left h.1
  · apply AlgHom.ext; intro h; apply hι_inj
    have hm : ι.comp (Algebra.TensorProduct.comm k H_inv H_inv).toAlgHom =
        (Algebra.TensorProduct.comm k S S).toAlgHom.comp ι :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [ι]
    change (ι.comp (Algebra.TensorProduct.comm k H_inv H_inv).toAlgHom) (comul_inv h) = ι (comul_inv h)
    rw [hm, AlgHom.comp_apply, show ι (comul_inv h) = H.comul h.1 from hcomul h]
    exact AlgHom.congr_fun H.cocomm h.1


section DimHelpers

open Algebra.TensorProduct (map lmul' assoc lid rid)

def transMap {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (α : S →ₐ[k] k) : S →ₐ[k] S :=
  (lid k S).toAlgHom.comp ((map α (AlgHom.id k S)).comp H.comul)

lemma counit_comp_transMap {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (α : S →ₐ[k] k) :
    H.counit.comp (transMap H α) = α := by
  have h1 : H.counit.comp ((lid k S).toAlgHom.comp (map α (AlgHom.id k S))) =
      α.comp ((rid k k S).toAlgHom.comp (map (AlgHom.id k S) H.counit)) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [Algebra.smul_def, mul_comm]
  calc H.counit.comp (transMap H α)
      = (H.counit.comp ((lid k S).toAlgHom.comp (map α (AlgHom.id k S)))).comp H.comul := by
        simp only [transMap, AlgHom.comp_assoc]
    _ = α := by rw [h1, AlgHom.comp_assoc, AlgHom.comp_assoc, H.counit_right, AlgHom.comp_id]

lemma transMap_comp {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (α β : S →ₐ[k] k) :
    (transMap H α).comp (transMap H β) = transMap H (conv H β α) := by
  have h1 : (transMap H α).comp ((lid k S).toAlgHom.comp (map β (AlgHom.id k S))) =
      (lid k S).toAlgHom.comp (map β (transMap H α)) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [Algebra.smul_def]
  have h2 : (lid k S).toAlgHom.comp (map β (transMap H α)) =
      ((lid k S).toAlgHom.comp (map (lmul' k (S := k)) (AlgHom.id k S))).comp
        ((map (map β α) (AlgHom.id k S)).comp
          ((assoc k k k S S S).symm.toAlgHom.comp (map (AlgHom.id k S) H.comul))) := by
    apply Algebra.TensorProduct.ext'; intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, transMap]
    generalize H.comul b = ub
    induction ub using TensorProduct.inductionOn with
    | tmul b₁ b₂ => simp [Algebra.TensorProduct.assoc_symm_tmul, Algebra.smul_def, mul_assoc]
    | add _ _ h1 h2 =>
      simp only [tmul_add, map_add]
      exact congrArg₂ (· + ·) h1 h2
  have hca : (assoc k k k S S S).symm.toAlgHom.comp ((map (AlgHom.id k S) H.comul).comp H.comul) =
      (map H.comul (AlgHom.id k S)).comp H.comul := by
    rw [← H.coassoc]; ext x; simp
  have h3 : ((lid k S).toAlgHom.comp (map (lmul' k (S := k)) (AlgHom.id k S))).comp
      ((map (map β α) (AlgHom.id k S)).comp (map H.comul (AlgHom.id k S))) =
      (lid k S).toAlgHom.comp (map (conv H β α) (AlgHom.id k S)) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [conv]
  calc (transMap H α).comp (transMap H β)
      = ((transMap H α).comp ((lid k S).toAlgHom.comp (map β (AlgHom.id k S)))).comp H.comul := by
        simp only [transMap, AlgHom.comp_assoc]
    _ = ((lid k S).toAlgHom.comp (map (lmul' k (S := k)) (AlgHom.id k S))).comp
          ((map (map β α) (AlgHom.id k S)).comp
            ((assoc k k k S S S).symm.toAlgHom.comp
              ((map (AlgHom.id k S) H.comul).comp H.comul))) := by
        rw [h1, h2]; simp only [AlgHom.comp_assoc]
    _ = (((lid k S).toAlgHom.comp (map (lmul' k (S := k)) (AlgHom.id k S))).comp
          ((map (map β α) (AlgHom.id k S)).comp (map H.comul (AlgHom.id k S)))).comp H.comul := by
        rw [hca]; simp only [AlgHom.comp_assoc]
    _ = transMap H (conv H β α) := by rw [h3]; rfl

def transEquiv {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (α : S →ₐ[k] k) : S ≃ₐ[k] S where
  toFun := transMap H α
  invFun := transMap H (α.comp H.antipode)
  map_mul' := map_mul (transMap H α)
  map_add' := map_add (transMap H α)
  commutes' := (transMap H α).commutes
  left_inv s := by
    have hinv : conv H (α.comp H.antipode) α = H.counit := by
      have h1 : (lmul' k (S := k)).comp (map (α.comp H.antipode) α) =
          α.comp ((lmul' k (S := S)).comp (map H.antipode (AlgHom.id k S))) :=
        Algebra.TensorProduct.ext' fun a b ↦ by simp
      rw [conv, ← AlgHom.comp_assoc, h1, AlgHom.comp_assoc, AlgHom.comp_assoc, H.antipode_left]
      ext x; simp
    have hid : transMap H H.counit = AlgHom.id k S := H.counit_left
    change ((transMap H (α.comp H.antipode)).comp (transMap H α)) s = s
    rw [transMap_comp, conv_comm, hinv, hid]; rfl
  right_inv s := by
    have hinv : conv H (α.comp H.antipode) α = H.counit := by
      have h1 : (lmul' k (S := k)).comp (map (α.comp H.antipode) α) =
          α.comp ((lmul' k (S := S)).comp (map H.antipode (AlgHom.id k S))) :=
        Algebra.TensorProduct.ext' fun a b ↦ by simp
      rw [conv, ← AlgHom.comp_assoc, h1, AlgHom.comp_assoc, AlgHom.comp_assoc, H.antipode_left]
      ext x; simp
    have hid : transMap H H.counit = AlgHom.id k S := H.counit_left
    change ((transMap H α).comp (transMap H (α.comp H.antipode))) s = s
    rw [transMap_comp, hinv, hid]; rfl

lemma transMap_mem_frobeniusInvariant {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) (α : S →ₐ[k] k) {h : S}
    (hh : h ∈ rmHopfFrobInvSubalg H p) :
    transMap H α h ∈ rmHopfFrobInvSubalg H p := by
  change rmHopfComulQuot H p (transMap H α h) = transMap H α h ⊗ₜ[k] 1
  have h1 : H.comul.comp (transMap H α) = (map (transMap H α) (AlgHom.id k S)).comp H.comul := by
    have hl : H.comul.comp ((lid k S).toAlgHom.comp (map α (AlgHom.id k S))) =
        (map (lid k S).toAlgHom (AlgHom.id k S)).comp
          ((assoc k k k k S S).symm.toAlgHom.comp
            ((map α (AlgHom.id k (S ⊗[k] S))).comp (map (AlgHom.id k S) H.comul))) := by
      apply Algebra.TensorProduct.ext'; intro a b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      change H.comul (α a • b) = (map (lid k S).toAlgHom (AlgHom.id k S))
        ((assoc k k k k S S).symm.toAlgHom (α a ⊗ₜ[k] H.comul b))
      rw [map_smul]
      generalize H.comul b = ub
      induction ub using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp [Algebra.TensorProduct.assoc_symm_tmul, TensorProduct.smul_tmul']
      | add _ _ h1 h2 => simp only [tmul_add, smul_add, map_add]; exact congrArg₂ (· + ·) h1 h2
    have hm2 : (map (lid k S).toAlgHom (AlgHom.id k S)).comp
        ((assoc k k k k S S).symm.toAlgHom.comp
          ((map α (AlgHom.id k (S ⊗[k] S))).comp (assoc k k k S S S).toAlgHom)) =
        map ((lid k S).toAlgHom.comp (map α (AlgHom.id k S))) (AlgHom.id k S) := by
      apply Algebra.TensorProduct.ext'; intro ab c
      induction ab using TensorProduct.inductionOn <;>
        simp_all [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.assoc_symm_tmul,
          add_tmul, map_add]
    have hm3 : (map ((lid k S).toAlgHom.comp (map α (AlgHom.id k S))) (AlgHom.id k S)).comp
        (map H.comul (AlgHom.id k S)) =
        map (transMap H α) (AlgHom.id k S) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [transMap]
    calc H.comul.comp (transMap H α)
        = (H.comul.comp ((lid k S).toAlgHom.comp (map α (AlgHom.id k S)))).comp H.comul := by
          simp only [transMap, AlgHom.comp_assoc]
      _ = (map (lid k S).toAlgHom (AlgHom.id k S)).comp
            ((assoc k k k k S S).symm.toAlgHom.comp
              ((map α (AlgHom.id k (S ⊗[k] S))).comp
                ((map (AlgHom.id k S) H.comul).comp H.comul))) := by
          rw [hl]; simp only [AlgHom.comp_assoc]
      _ = ((map (lid k S).toAlgHom (AlgHom.id k S)).comp
            ((assoc k k k k S S).symm.toAlgHom.comp
              ((map α (AlgHom.id k (S ⊗[k] S))).comp (assoc k k k S S S).toAlgHom))).comp
            ((map H.comul (AlgHom.id k S)).comp H.comul) := by
          rw [← H.coassoc]; simp only [AlgHom.comp_assoc]
      _ = (map (transMap H α) (AlgHom.id k S)).comp H.comul := by
          rw [hm2, ← AlgHom.comp_assoc _ (map H.comul (AlgHom.id k S)), hm3]
  have h2 : (map (AlgHom.id k S) (rmHopfFrobQuotMap H p)).comp (map (transMap H α) (AlgHom.id k S)) =
      (map (transMap H α) (AlgHom.id k (rmHopfFrobQuot H p))).comp
        (map (AlgHom.id k S) (rmHopfFrobQuotMap H p)) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp
  have hc : rmHopfComulQuot H p (transMap H α h) =
      (map (transMap H α) (AlgHom.id k (rmHopfFrobQuot H p))) (rmHopfComulQuot H p h) := by
    simp only [rmHopfComulQuot, AlgHom.comp_apply]
    rw [← AlgHom.comp_apply H.comul (transMap H α), h1, AlgHom.comp_apply, ← AlgHom.comp_apply,
      h2, AlgHom.comp_apply]
  rw [hc, show rmHopfComulQuot H p h = h ⊗ₜ[k] 1 from hh]
  simp

lemma exists_algHom_ker_eq {k S : Type} [Field k] [IsAlgClosed k] [CommRing S]
    [Algebra k S] [FiniteDimensional k S] (I : MaximalSpectrum S) :
    ∃ α : S →ₐ[k] k, RingHom.ker α.toRingHom = I.asIdeal := by
  let := Ideal.Quotient.field I.asIdeal
  let q := Ideal.Quotient.mkₐ k I.asIdeal
  have hsurj : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k I.asIdeal
  have : Module.Finite k (S ⧸ I.asIdeal) := Module.Finite.of_surjective q.toLinearMap hsurj
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := S ⧸ I.asIdeal)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ I.asIdeal)) hbij
  refine ⟨e.symm.toAlgHom.comp q, ?_⟩
  ext s
  simp [q, Ideal.Quotient.eq_zero_iff_mem]

lemma ideal_sup_pow_le {R : Type} [CommRing R] (A B : Ideal R) (n M : ℕ) :
    (A ⊔ B) ^ (n + M) ≤ A ^ n ⊔ B ^ M := by
  have hpow : ∀ k : ℕ, (A ⊔ B) ^ k ≤ ⨆ i ∈ Finset.range (k + 1), A ^ i * B ^ (k - i) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      exact le_iSup₂_of_le 0 (Finset.mem_range.mpr Nat.zero_lt_one) (by simp)
    | succ k ih =>
      rw [pow_succ']
      refine (Ideal.mul_mono_right ih).trans ?_
      rw [Ideal.mul_le]
      rintro x hx y hy
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      rw [add_mul]
      refine Ideal.add_mem _ ?_ ?_
      · have hmulA : A * (⨆ i ∈ Finset.range (k + 1), A ^ i * B ^ (k - i)) ≤
            ⨆ i ∈ Finset.range (k + 2), A ^ i * B ^ (k + 1 - i) := by
          simp only [Ideal.mul_iSup]
          refine iSup₂_le fun i hi ↦ ?_
          refine le_iSup₂_of_le (i + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hi))) ?_
          rw [pow_succ', mul_assoc, Nat.succ_sub_succ]
        exact hmulA (Ideal.mul_mem_mul ha hy)
      · have hmulB : B * (⨆ i ∈ Finset.range (k + 1), A ^ i * B ^ (k - i)) ≤
            ⨆ i ∈ Finset.range (k + 2), A ^ i * B ^ (k + 1 - i) := by
          simp only [Ideal.mul_iSup]
          refine iSup₂_le fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine le_iSup₂_of_le i (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ_of_le hik))) ?_
          rw [← mul_assoc, mul_comm B (A ^ i), mul_assoc, ← pow_succ', Nat.sub_add_comm hik]
        exact hmulB (Ideal.mul_mem_mul hb hy)
  refine (hpow (n + M)).trans (iSup₂_le fun i hi ↦ ?_)
  by_cases hni : n ≤ i
  · exact le_sup_of_le_left ((Ideal.mul_le_left).trans (Ideal.pow_le_pow_right hni))
  · have hMi : M ≤ n + M - i := by omega
    exact le_sup_of_le_right ((Ideal.mul_le_right).trans (Ideal.pow_le_pow_right hMi))

lemma iSup_ideal_pow_eq_bot {R : Type} [CommRing R] (p : ℕ) :
    ∀ (m : ℕ) (f : Fin m → Ideal R), (∀ i, f i ^ p = ⊥) →
      (⨆ i : Fin m, f i) ^ (m * p + 1) = ⊥
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    have hsplit : (⨆ i : Fin (m + 1), f i) = (⨆ i : Fin m, f i.castSucc) ⊔ f (Fin.last m) := by
      apply le_antisymm
      · refine iSup_le fun i ↦ Fin.lastCases le_sup_right (fun j ↦
          le_sup_of_le_left (le_iSup (fun j : Fin m ↦ f j.castSucc) j)) i
      · exact sup_le (iSup_le fun j ↦ le_iSup f j.castSucc) (le_iSup f (Fin.last m))
    rw [hsplit, show (m + 1) * p + 1 = (m * p + 1) + p by ring, eq_bot_iff]
    refine (ideal_sup_pow_le _ _ (m * p + 1) p).trans ?_
    rw [iSup_ideal_pow_eq_bot p m (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc), hf (Fin.last m),
      sup_bot_eq]

end DimHelpers

end Lib.HilbertModularForms.Geometry.Engine
