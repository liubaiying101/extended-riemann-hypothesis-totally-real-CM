module

public import Lib.HilbertModularForms.Geometry.Engine.RMHopfDualBound
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section
open TensorProduct
namespace Lib.HilbertModularForms.Geometry.Engine

/-- Augmentation ideal `ker ε` of a commutative Hopf algebra `H`. -/
def rmHopfAugIdeal {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) : Ideal S :=
  RingHom.ker H.counit.toRingHom

/-- Frobenius ideal `⟨a ^ p | a ∈ ker ε⟩` of `H`. -/
def rmHopfFrobIdeal {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : Ideal S :=
  Ideal.span {s : S | ∃ a ∈ rmHopfAugIdeal H, a ^ p = s}

/-- Height-1 Frobenius quotient `S ⧸ rmHopfFrobIdeal H p`. -/
abbrev rmHopfFrobQuot {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : Type :=
  S ⧸ rmHopfFrobIdeal H p

/-- Quotient map `π : S →ₐ[k] rmHopfFrobQuot H p`. -/
def rmHopfFrobQuotMap {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : S →ₐ[k] rmHopfFrobQuot H p :=
  Ideal.Quotient.mkₐ k (rmHopfFrobIdeal H p)

/-- Reduced comultiplication `Δ_Q = (id ⊗ π) ∘ Δ : S →ₐ[k] S ⊗_k Q`. -/
def rmHopfComulQuot {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : S →ₐ[k] S ⊗[k] rmHopfFrobQuot H p :=
  (Algebra.TensorProduct.map (AlgHom.id k S) (rmHopfFrobQuotMap H p)).comp H.comul

/-- The subalgebra `{h ∈ S | (id ⊗ π)(Δ h) = h ⊗ 1}` of Frobenius-kernel invariants. -/
def rmHopfFrobInvSubalg {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : Subalgebra k S where
  carrier := {h : S | rmHopfComulQuot H p h = h ⊗ₜ[k] (1 : rmHopfFrobQuot H p)}
  mul_mem' {a b} ha hb := by
    change rmHopfComulQuot H p (a * b) = (a * b) ⊗ₜ[k] 1
    rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by simp [Algebra.TensorProduct.one_def]
  add_mem' {a b} ha hb := by
    change rmHopfComulQuot H p (a + b) = (a + b) ⊗ₜ[k] 1
    rw [map_add, ha, hb, add_tmul]
  zero_mem' := by simp
  algebraMap_mem' c := by
    change rmHopfComulQuot H p (algebraMap k S c) = (algebraMap k S c) ⊗ₜ[k] 1
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]


section Helpers

open Algebra.TensorProduct (map lmul' assoc comm lid rid includeLeft includeRight lift)

def conv {k S A : Type} [Field k] [CommRing S] [Algebra k S]
    [CommRing A] [Algebra k A] (H : FiniteCommHopfAlg k S) (f g : S →ₐ[k] A) : S →ₐ[k] A :=
  (lmul' k (S := A)).comp ((map f g).comp H.comul)

lemma conv_comm {k S A : Type} [Field k] [CommRing S] [Algebra k S]
    [CommRing A] [Algebra k A] (H : FiniteCommHopfAlg k S) (f g : S →ₐ[k] A) :
    conv H f g = conv H g f := by
  have h1 : (lmul' k (S := A)).comp (comm k A A).toAlgHom = lmul' k (S := A) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [mul_comm]
  have h2 : (comm k A A).toAlgHom.comp (map g f) = (map f g).comp (comm k S S).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp
  dsimp only [conv]
  conv_lhs => rw [← H.cocomm]
  rw [← AlgHom.comp_assoc (map f g), ← h2, AlgHom.comp_assoc (comm k A A).toAlgHom,
    ← AlgHom.comp_assoc (lmul' k (S := A)), h1]

lemma conv_assoc {k S A : Type} [Field k] [CommRing S] [Algebra k S]
    [CommRing A] [Algebra k A] (H : FiniteCommHopfAlg k S) (f g h : S →ₐ[k] A) :
    conv H (conv H f g) h = conv H f (conv H g h) := by
  let L := lmul' k (S := A)
  have hL : L.comp (map L (AlgHom.id k A)) =
      (L.comp (map (AlgHom.id k A) L)).comp (assoc k k k A A A).toAlgHom := by
    apply Algebra.TensorProduct.ext'; intro ab c
    induction ab using TensorProduct.inductionOn <;> simp_all [L, mul_assoc, add_tmul, map_add]
  have hm1 : map (conv H f g) h = (map L (AlgHom.id k A)).comp
      ((map (map f g) h).comp (map H.comul (AlgHom.id k S))) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [conv, L]
  have hm2 : map f (conv H g h) = (map (AlgHom.id k A) L).comp
      ((map f (map g h)).comp (map (AlgHom.id k S) H.comul)) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [conv, L]
  have ha : (assoc k k k A A A).toAlgHom.comp (map (map f g) h) =
      (map f (map g h)).comp (assoc k k k S S S).toAlgHom := by
    apply Algebra.TensorProduct.ext'; intro ab c
    induction ab using TensorProduct.inductionOn <;> simp_all [add_tmul, map_add]
  change L.comp ((map (conv H f g) h).comp H.comul) = L.comp ((map f (conv H g h)).comp H.comul)
  rw [hm1, hm2]
  calc L.comp (((map L (AlgHom.id k A)).comp ((map (map f g) h).comp
        (map H.comul (AlgHom.id k S)))).comp H.comul)
      = ((L.comp (map L (AlgHom.id k A))).comp (map (map f g) h)).comp
          ((map H.comul (AlgHom.id k S)).comp H.comul) := by simp only [AlgHom.comp_assoc]
    _ = (L.comp (map (AlgHom.id k A) L)).comp
          (((assoc k k k A A A).toAlgHom.comp (map (map f g) h)).comp
            ((map H.comul (AlgHom.id k S)).comp H.comul)) := by
        rw [hL]; simp only [AlgHom.comp_assoc]
    _ = (L.comp (map (AlgHom.id k A) L)).comp ((map f (map g h)).comp
          ((assoc k k k S S S).toAlgHom.comp ((map H.comul (AlgHom.id k S)).comp H.comul))) := by
        rw [ha]; simp only [AlgHom.comp_assoc]
    _ = _ := by rw [H.coassoc]; simp only [AlgHom.comp_assoc]

lemma conv_unit_left {k S A : Type} [Field k] [CommRing S] [Algebra k S]
    [CommRing A] [Algebra k A] (H : FiniteCommHopfAlg k S) (f : S →ₐ[k] A) :
    conv H ((Algebra.ofId k A).comp H.counit) f = f := by
  have h1 : (lmul' k (S := A)).comp (map ((Algebra.ofId k A).comp H.counit) f) =
      f.comp ((lid k S).toAlgHom.comp (map H.counit (AlgHom.id k S))) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [Algebra.smul_def]
  rw [conv, ← AlgHom.comp_assoc, h1, AlgHom.comp_assoc, AlgHom.comp_assoc, H.counit_left,
    AlgHom.comp_id]

lemma counit_antipode {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (x : S) : H.counit (H.antipode x) = H.counit x := by
  have h1 : ∀ t : S ⊗[k] S,
      H.counit (lmul' k (S := S) (map H.antipode (AlgHom.id k S) t)) =
      H.counit (H.antipode (rid k k S (map (AlgHom.id k S) H.counit t))) := by
    intro t; induction t using TensorProduct.inductionOn <;> simp_all [Algebra.smul_def, mul_comm]
  have h2 := h1 (H.comul x)
  have hl := AlgHom.congr_fun H.antipode_left x
  have hr := AlgHom.congr_fun H.counit_right x
  simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply] at hl hr
  change H.counit ((lmul' k (S := S)) (map H.antipode (AlgHom.id k S) (H.comul x))) =
    H.counit (H.antipode ((rid k k S).toAlgHom (map (AlgHom.id k S) H.counit (H.comul x)))) at h2
  rw [hl, AlgHom.commutes, hr] at h2
  exact h2.symm

def antipodeQuot {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : rmHopfFrobQuot H p →ₐ[k] rmHopfFrobQuot H p :=
  Ideal.Quotient.liftₐ (rmHopfFrobIdeal H p) ((rmHopfFrobQuotMap H p).comp H.antipode) (by
    have hmem : ∀ s ∈ rmHopfFrobIdeal H p,
        s ∈ RingHom.ker ((rmHopfFrobQuotMap H p).comp H.antipode).toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.comp_apply, map_pow]
      change Ideal.Quotient.mkₐ k (rmHopfFrobIdeal H p) ((H.antipode a) ^ p) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨H.antipode a, by
        change H.counit (H.antipode a) = 0; rw [counit_antipode]; exact ha, rfl⟩
    exact fun s hs ↦ hmem s hs)

lemma comul_antipode {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) :
    H.comul.comp H.antipode = (map H.antipode H.antipode).comp H.comul := by
  let f₁ : S →ₐ[k] S ⊗[k] S := H.comul.comp H.antipode
  let f₂ : S →ₐ[k] S ⊗[k] S := (map H.antipode H.antipode).comp H.comul
  let u : S →ₐ[k] S ⊗[k] S := (Algebra.ofId k (S ⊗[k] S)).comp H.counit
  have hf₁ : conv H f₁ H.comul = u := by
    have h1 : (lmul' k (S := S ⊗[k] S)).comp (map f₁ H.comul) =
        H.comul.comp ((lmul' k (S := S)).comp (map H.antipode (AlgHom.id k S))) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [f₁]
    rw [conv, ← AlgHom.comp_assoc, h1, AlgHom.comp_assoc, AlgHom.comp_assoc, H.antipode_left]
    ext x; simp [u]
  have hf₂ : conv H f₂ H.comul = u := by
    let swap23 : (S ⊗[k] S) ⊗[k] (S ⊗[k] S) →ₐ[k] (S ⊗[k] S) ⊗[k] (S ⊗[k] S) :=
      lift (lift (includeLeft.comp includeLeft) (includeRight.comp includeLeft) (fun _ _ ↦ Commute.all _ _))
        (lift (includeLeft.comp includeRight) (includeRight.comp includeRight) (fun _ _ ↦ Commute.all _ _))
        (fun _ _ ↦ Commute.all _ _)
    have hmul : (lmul' k (S := S ⊗[k] S)).comp (map f₂ H.comul) =
        ((map (lmul' k (S := S)) (lmul' k (S := S))).comp
          ((map (map H.antipode (AlgHom.id k S)) (map H.antipode (AlgHom.id k S))).comp swap23)).comp
          (map H.comul H.comul) := by
      apply Algebra.TensorProduct.ext'; intro a b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, f₂]
      generalize H.comul a = ua; generalize H.comul b = ub
      induction ua using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        induction ub using TensorProduct.inductionOn <;>
          simp_all [swap23, tmul_add, map_add]
      | add _ _ h1 h2 => simp [add_tmul, map_add, h1, h2]
    have hΔ : swap23.comp ((map H.comul H.comul).comp H.comul) =
        (map H.comul H.comul).comp H.comul := by
      let A := assoc k k k S S S
      let Ψ : S ⊗[k] (S ⊗[k] (S ⊗[k] S)) →ₐ[k] (S ⊗[k] S) ⊗[k] (S ⊗[k] S) :=
        lift (includeLeft.comp includeLeft)
          (lift (includeLeft.comp includeRight)
            (lift (includeRight.comp includeLeft) (includeRight.comp includeRight) (fun _ _ ↦ Commute.all _ _))
            (fun _ _ ↦ Commute.all _ _)) (fun _ _ ↦ Commute.all _ _)
      have hΨ1 : (map (AlgHom.id k (S ⊗[k] S)) H.comul).comp A.symm.toAlgHom =
          Ψ.comp (map (AlgHom.id k S) (map (AlgHom.id k S) H.comul)) := by
        apply Algebra.TensorProduct.ext'; intro a bc
        induction bc using TensorProduct.inductionOn with
        | tmul b c =>
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          rw [show A.symm.toAlgHom (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = (a ⊗ₜ[k] b) ⊗ₜ[k] c by simp [A]]
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          generalize H.comul c = uc
          induction uc using TensorProduct.inductionOn <;> simp_all [Ψ, tmul_add, map_add]
        | add _ _ h1 h2 => simp [tmul_add, map_add, h1, h2]
      have hΨ2 : swap23.comp (Ψ.comp (map (AlgHom.id k S) A.toAlgHom)) =
          (Ψ.comp (map (AlgHom.id k S) A.toAlgHom)).comp
            (map (AlgHom.id k S) (map (comm k S S).toAlgHom (AlgHom.id k S))) := by
        apply Algebra.TensorProduct.ext'; intro a bcd
        induction bcd using TensorProduct.inductionOn with
        | tmul bc d =>
          induction bc using TensorProduct.inductionOn <;>
            simp_all [Ψ, swap23, A, add_tmul, tmul_add, map_add]
        | add _ _ h1 h2 => simp [tmul_add, map_add, h1, h2]
      have hm : map H.comul H.comul =
          (map (AlgHom.id k (S ⊗[k] S)) H.comul).comp (map H.comul (AlgHom.id k S)) :=
        Algebra.TensorProduct.ext' fun a b ↦ by simp
      have hca : (map H.comul (AlgHom.id k S)).comp H.comul =
          A.symm.toAlgHom.comp ((map (AlgHom.id k S) H.comul).comp H.comul) := by
        rw [← H.coassoc]; ext y; simp [A]
      have hco2 : (map (AlgHom.id k S) (map (AlgHom.id k S) H.comul)).comp
          (map (AlgHom.id k S) H.comul) =
          (map (AlgHom.id k S) A.toAlgHom).comp
            (map (AlgHom.id k S) ((map H.comul (AlgHom.id k S)).comp H.comul)) :=
        Algebra.TensorProduct.ext' fun a b ↦ by
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          change a ⊗ₜ[k] ((map (AlgHom.id k S) H.comul).comp H.comul) b =
            a ⊗ₜ[k] (A (((map H.comul (AlgHom.id k S)).comp H.comul) b))
          rw [← H.coassoc]; rfl
      have hco : (map H.comul H.comul).comp H.comul =
          Ψ.comp ((map (AlgHom.id k S) A.toAlgHom).comp
            ((map (AlgHom.id k S) ((map H.comul (AlgHom.id k S)).comp H.comul)).comp H.comul)) := by
        calc (map H.comul H.comul).comp H.comul
            = (map (AlgHom.id k (S ⊗[k] S)) H.comul).comp
                ((map H.comul (AlgHom.id k S)).comp H.comul) := by rw [hm, AlgHom.comp_assoc]
          _ = ((map (AlgHom.id k (S ⊗[k] S)) H.comul).comp A.symm.toAlgHom).comp
                ((map (AlgHom.id k S) H.comul).comp H.comul) := by
              rw [hca]; simp only [AlgHom.comp_assoc]
          _ = Ψ.comp (((map (AlgHom.id k S) (map (AlgHom.id k S) H.comul)).comp
                (map (AlgHom.id k S) H.comul)).comp H.comul) := by
              rw [hΨ1]; simp only [AlgHom.comp_assoc]
          _ = _ := by rw [hco2]; simp only [AlgHom.comp_assoc]
      have hcc : (map (AlgHom.id k S) (map (comm k S S).toAlgHom (AlgHom.id k S))).comp
          (map (AlgHom.id k S) ((map H.comul (AlgHom.id k S)).comp H.comul)) =
          map (AlgHom.id k S) ((map H.comul (AlgHom.id k S)).comp H.comul) := by
        have hc : (map (comm k S S).toAlgHom (AlgHom.id k S)).comp (map H.comul (AlgHom.id k S)) =
            map H.comul (AlgHom.id k S) :=
          Algebra.TensorProduct.ext' fun u v ↦ by
            simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
            exact congrArg (· ⊗ₜ[k] v) (AlgHom.congr_fun H.cocomm u)
        exact Algebra.TensorProduct.ext' fun a b ↦ by
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          congr 1; exact AlgHom.congr_fun (congrArg (·.comp H.comul) hc) b
      rw [hco]
      calc swap23.comp (Ψ.comp ((map (AlgHom.id k S) A.toAlgHom).comp
            ((map (AlgHom.id k S) ((map H.comul (AlgHom.id k S)).comp H.comul)).comp H.comul)))
          = (swap23.comp (Ψ.comp (map (AlgHom.id k S) A.toAlgHom))).comp
              ((map (AlgHom.id k S) ((map H.comul (AlgHom.id k S)).comp H.comul)).comp H.comul) := by
            simp only [AlgHom.comp_assoc]
        _ = (Ψ.comp (map (AlgHom.id k S) A.toAlgHom)).comp
              (((map (AlgHom.id k S) (map (comm k S S).toAlgHom (AlgHom.id k S))).comp
                (map (AlgHom.id k S) ((map H.comul (AlgHom.id k S)).comp H.comul))).comp H.comul) := by
            rw [hΨ2]; simp only [AlgHom.comp_assoc]
        _ = _ := by rw [hcc]; simp only [AlgHom.comp_assoc]
    have hswap : (map (lmul' k (S := S)) (lmul' k (S := S))).comp
        ((map (map H.antipode (AlgHom.id k S)) (map H.antipode (AlgHom.id k S))).comp
        ((map H.comul H.comul).comp H.comul)) = u := by
      have h2 : (map (lmul' k (S := S)) (lmul' k (S := S))).comp
          ((map (map H.antipode (AlgHom.id k S)) (map H.antipode (AlgHom.id k S))).comp
          (map H.comul H.comul)) =
          map ((Algebra.ofId k S).comp H.counit) ((Algebra.ofId k S).comp H.counit) :=
        Algebra.TensorProduct.ext' fun a b ↦ by
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
          change ((lmul' k (S := S)) (map H.antipode (AlgHom.id k S) (H.comul a))) ⊗ₜ[k]
              ((lmul' k (S := S)) (map H.antipode (AlgHom.id k S) (H.comul b))) = _
          simp only [← AlgHom.comp_apply]
          rw [H.antipode_left]
      have h3 : map ((Algebra.ofId k S).comp H.counit) ((Algebra.ofId k S).comp H.counit) =
          u.comp ((lid k S).toAlgHom.comp (map H.counit (AlgHom.id k S))) :=
        Algebra.TensorProduct.ext' fun a b ↦ by
          change (algebraMap k S (H.counit a)) ⊗ₜ[k] (algebraMap k S (H.counit b)) =
            algebraMap k (S ⊗[k] S) (H.counit (H.counit a • b))
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
            ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
            ← Algebra.TensorProduct.one_def, smul_smul]
      calc (map (lmul' k (S := S)) (lmul' k (S := S))).comp
            ((map (map H.antipode (AlgHom.id k S)) (map H.antipode (AlgHom.id k S))).comp
              ((map H.comul H.comul).comp H.comul))
          = ((map (lmul' k (S := S)) (lmul' k (S := S))).comp
              ((map (map H.antipode (AlgHom.id k S)) (map H.antipode (AlgHom.id k S))).comp
                (map H.comul H.comul))).comp H.comul := by simp only [AlgHom.comp_assoc]
        _ = (u.comp ((lid k S).toAlgHom.comp (map H.counit (AlgHom.id k S)))).comp H.comul := by
            rw [h2, h3]
        _ = u := by simp only [AlgHom.comp_assoc, H.counit_left, AlgHom.comp_id]
    calc conv H f₂ H.comul
        = ((map (lmul' k (S := S)) (lmul' k (S := S))).comp
            ((map (map H.antipode (AlgHom.id k S)) (map H.antipode (AlgHom.id k S))).comp
              (swap23.comp ((map H.comul H.comul).comp H.comul)))) := by
          rw [conv, ← AlgHom.comp_assoc, hmul]; simp only [AlgHom.comp_assoc]
      _ = u := by rw [hΔ]; exact hswap
  calc f₁
      = conv H f₁ u := by rw [conv_comm, conv_unit_left]
    _ = conv H f₁ (conv H H.comul f₂) := by rw [conv_comm H H.comul f₂, hf₂]
    _ = conv H (conv H f₁ H.comul) f₂ := by rw [conv_assoc]
    _ = f₂ := by rw [hf₁, conv_unit_left]

end Helpers

end Lib.HilbertModularForms.Geometry.Engine
