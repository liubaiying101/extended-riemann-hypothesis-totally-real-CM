module

public import Lib.HilbertModularForms.Geometry.Engine.RMHopfDualBound
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMHopfFrobSub
import Lib.HilbertModularForms.Geometry.Engine.RMHopfLocalDim
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Frobenius-Kernel Invariant Sub-Hopf Algebra and Dimension Bound

For a finite commutative cocommutative Hopf algebra `H` over an algebraically closed field `k` of
char `p`, defines the augmentation ideal `augIdeal H`, the Frobenius ideal `frobeniusIdeal H p`,
the height-1 quotient `frobeniusQuotient H p`, and the Frobenius-invariant subalgebra
`frobeniusInvariantSubalg H p`. Proves that if `frobeniusQuotient H p` has a truncated polynomial
`k`-basis of size `p ^ g`, then `dim_k H_inv * p ^ g ≤ dim_k S`, whence `dim_k Prim(H_inv) ≤ g`
whenever `dim_k S = p ^ (2 * g)`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Augmentation ideal `ker ε` of a commutative Hopf algebra `H`. -/
def augIdeal {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) : Ideal S :=
  RingHom.ker H.counit.toRingHom

/-- Frobenius ideal `⟨a ^ p | a ∈ ker ε⟩` of `H`. -/
def frobeniusIdeal {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : Ideal S :=
  Ideal.span {s : S | ∃ a ∈ augIdeal H, a ^ p = s}

/-- Height-1 Frobenius quotient `S ⧸ frobeniusIdeal H p`. -/
abbrev frobeniusQuotient {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : Type :=
  S ⧸ frobeniusIdeal H p

/-- Quotient map `π : S →ₐ[k] frobeniusQuotient H p`. -/
def frobeniusQuotMap {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : S →ₐ[k] frobeniusQuotient H p :=
  Ideal.Quotient.mkₐ k (frobeniusIdeal H p)

/-- Reduced comultiplication `Δ_Q = (id ⊗ π) ∘ Δ : S →ₐ[k] S ⊗_k Q`. -/
def comulQuot {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : S →ₐ[k] S ⊗[k] frobeniusQuotient H p :=
  (Algebra.TensorProduct.map (AlgHom.id k S) (frobeniusQuotMap H p)).comp H.comul

/-- The subalgebra `{h ∈ S | (id ⊗ π)(Δ h) = h ⊗ 1}` of Frobenius-kernel invariants. -/
def frobeniusInvariantSubalg {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (H : FiniteCommHopfAlg k S) (p : ℕ) : Subalgebra k S where
  carrier := {h : S | comulQuot H p h = h ⊗ₜ[k] (1 : frobeniusQuotient H p)}
  mul_mem' {a b} ha hb := by
    change comulQuot H p (a * b) = (a * b) ⊗ₜ[k] 1
    rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  one_mem' := by simp [Algebra.TensorProduct.one_def]
  add_mem' {a b} ha hb := by
    change comulQuot H p (a + b) = (a + b) ⊗ₜ[k] 1
    rw [map_add, ha, hb, add_tmul]
  zero_mem' := by simp
  algebraMap_mem' c := by
    change comulQuot H p (algebraMap k S c) = (algebraMap k S c) ⊗ₜ[k] 1
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]

theorem mem_frobeniusInvariant_of_prim_of_quot_eq_zero {k S : Type} [Field k] [CommRing S]
    [Algebra k S] (H : FiniteCommHopfAlg k S) (p : ℕ) {x : S}
    (hx : x ∈ primSubmodule H) (hπ : frobeniusQuotMap H p x = 0) :
    x ∈ frobeniusInvariantSubalg H p := by
  change comulQuot H p x = x ⊗ₜ[k] (1 : frobeniusQuotient H p)
  have h1 : H.comul x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x := hx
  simp [comulQuot, h1, hπ]


theorem exists_frobeniusInvariantHopf {k S : Type} [Field k] [CommRing S] [Algebra k S]
    [FiniteDimensional k S] (H : FiniteCommHopfAlg k S) (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ H_inv : FiniteCommHopfAlg k (frobeniusInvariantSubalg H p),
      (∀ h : frobeniusInvariantSubalg H p,
        Algebra.TensorProduct.map (frobeniusInvariantSubalg H p).val
          (frobeniusInvariantSubalg H p).val (H_inv.comul h) = H.comul h.val) ∧
      (∀ h : frobeniusInvariantSubalg H p, H_inv.counit h = H.counit h.val) :=
  rmHopf_exists_frobInvHopf H p

theorem finrank_frobeniusInvariant_mul_le {k S : Type} [Field k] [IsAlgClosed k]
    [CommRing S] [Algebra k S] [FiniteDimensional k S]
    (H : FiniteCommHopfAlg k S) (p g : ℕ) [Fact p.Prime] [CharP k p]
    (x : Fin g → S) (hx0 : ∀ i, H.counit (x i) = 0)
    (hbasis : LinearIndependent k
      (fun a : Fin g → Fin p ↦ ∏ i : Fin g, (frobeniusQuotMap H p (x i)) ^ (a i : ℕ)) ∧
      Submodule.span k (Set.range
        (fun a : Fin g → Fin p ↦ ∏ i : Fin g, (frobeniusQuotMap H p (x i)) ^ (a i : ℕ))) = ⊤) :
    Module.finrank k (frobeniusInvariantSubalg H p) * p ^ g ≤ Module.finrank k S := by
  by_cases hS : Nontrivial S
  · have : IsArtinianRing S := isArtinian_of_tower k inferInstance
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical S
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0; simp only [pow_zero] at hn
      exact one_ne_zero hn
    let e_nil : (S ⧸ nilradical S ^ n) ≃ₐ[S] ∀ I : MaximalSpectrum S, S ⧸ I.asIdeal ^ n :=
      IsArtinianRing.quotNilradicalPowEquivPi S n
    let e_prod : S ≃ₐ[k] ∀ I : MaximalSpectrum S, S ⧸ I.asIdeal ^ n :=
      { __ := ((AlgEquiv.quotientBot k S).symm.trans
          (Ideal.quotientEquivAlgOfEq k hn.symm)).toRingEquiv.trans e_nil.toRingEquiv
        commutes' := fun c ↦ by ext I; rfl }
    have : Fintype (MaximalSpectrum S) := Fintype.ofFinite (MaximalSpectrum S)
    let I₀ : MaximalSpectrum S := ⟨augIdeal H, RingHom.ker_isMaximal_of_surjective _ fun c ↦
      ⟨algebraMap k S c, AlgHom.commutes H.counit c⟩⟩
    have hpow : augIdeal H ^ n = augIdeal H ^ (n + (g * p + 1)) := by
      apply le_antisymm _ (Ideal.pow_le_pow_right (by omega))
      intro s hs
      classical
      let e : S := e_prod.symm (fun I ↦ if I = I₀ then 0 else 1)
      have hse : s * e = s := by
        apply e_prod.injective
        ext I
        simp only [map_mul, e, AlgEquiv.apply_symm_apply, Pi.mul_apply]
        by_cases hI : I = I₀
        · subst hI
          have hs0 : e_prod s I₀ = 0 := by
            change Ideal.Quotient.mk (I₀.asIdeal ^ n) s = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
          simp [hs0]
        · simp [hI]
      have he_mem : e ∈ augIdeal H := by
        have he0 : e_prod e I₀ = 0 := by simp [e]
        have heI : e ∈ I₀.asIdeal ^ n := Ideal.Quotient.eq_zero_iff_mem.mp he0
        exact Ideal.pow_le_self (by omega) heI
      have hpow_mul : ∀ m : ℕ, s * e ^ m = s := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ← mul_assoc, ih, hse]
      rw [← hpow_mul (g * p + 1), pow_add]
      exact Ideal.mul_mem_mul hs (Ideal.pow_mem_pow he_mem (g * p + 1))
    have hloc := rmHopf_local_finrank_mul_le H p g n hn1 hpow x hx0 hbasis
    let H_inv := frobeniusInvariantSubalg H p
    let L : ∀ I : MaximalSpectrum S, Submodule k (S ⧸ I.asIdeal ^ n) :=
      fun I ↦ Submodule.map (Ideal.Quotient.mkₐ k (I.asIdeal ^ n)).toLinearMap H_inv.toSubmodule
    have h_iso : ∀ I : MaximalSpectrum S,
        ∃ Φ : (S ⧸ I.asIdeal ^ n) ≃ₐ[k] (S ⧸ augIdeal H ^ n),
          ∀ x, x ∈ L I ↔ Φ x ∈ L I₀ := by
      intro I
      obtain ⟨α, hα⟩ := exists_algHom_ker_eq (k := k) (S := S) I
      let T := transEquiv H α
      have hI_map : augIdeal H ^ n = (I.asIdeal ^ n).map T.toRingHom := by
        have h1 : augIdeal H = I.asIdeal.map T.toRingHom := by
          apply le_antisymm
          · intro s hs
            rw [← T.apply_symm_apply s]
            refine Ideal.mem_map_of_mem _ ?_
            rw [← hα, RingHom.mem_ker]
            change α (T.symm s) = 0
            rw [show α = H.counit.comp T.toAlgHom from (counit_comp_transMap H α).symm]
            change H.counit (T (T.symm s)) = 0
            rw [T.apply_symm_apply]; exact hs
          · rw [Ideal.map_le_iff_le_comap]
            intro s hs
            rw [Ideal.mem_comap]
            have hcT : H.counit.comp T.toAlgHom = α := counit_comp_transMap H α
            change (H.counit.comp T.toAlgHom) s = 0
            rw [hcT]
            rw [← hα] at hs; exact hs
        rw [h1, Ideal.map_pow]
      let Φ := Ideal.quotientEquivAlg (I.asIdeal ^ n) (augIdeal H ^ n) T hI_map
      refine ⟨Φ, fun z ↦ ?_⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (I.asIdeal ^ n) z
      constructor
      · rintro ⟨h, hh, hhs⟩
        refine ⟨T h, show T h ∈ H_inv.toSubmodule from transMap_mem_frobeniusInvariant H p α hh, ?_⟩
        change Ideal.Quotient.mkₐ k (augIdeal H ^ n) (T h) = Φ (Ideal.Quotient.mkₐ k (I.asIdeal ^ n) s)
        rw [← hhs]
        rfl
      · rintro ⟨h, hh, hhs⟩
        refine ⟨T.symm h, show T.symm h ∈ H_inv.toSubmodule from
          transMap_mem_frobeniusInvariant H p (α.comp H.antipode) hh, ?_⟩
        apply Φ.injective
        change Φ (Ideal.Quotient.mkₐ k (I.asIdeal ^ n) (T.symm h)) =
          Φ (Ideal.Quotient.mkₐ k (I.asIdeal ^ n) s)
        rw [show Φ (Ideal.Quotient.mkₐ k (I.asIdeal ^ n) (T.symm h)) =
          Ideal.Quotient.mkₐ k (augIdeal H ^ n) (T (T.symm h)) from rfl, T.apply_symm_apply]
        exact hhs
    have hfin_S : Module.finrank k S =
        Fintype.card (MaximalSpectrum S) * Module.finrank k (S ⧸ augIdeal H ^ n) := by
      rw [e_prod.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
      have hcard : ∀ I : MaximalSpectrum S,
          Module.finrank k (S ⧸ I.asIdeal ^ n) = Module.finrank k (S ⧸ augIdeal H ^ n) := by
        intro I; obtain ⟨Φ, _⟩ := h_iso I; exact Φ.toLinearEquiv.finrank_eq
      simp [hcard]
    have hfin_H : Module.finrank k H_inv ≤
        Fintype.card (MaximalSpectrum S) * Module.finrank k (L I₀) := by
      let ψ : H_inv →ₗ[k] (∀ I : MaximalSpectrum S, L I) :=
        { toFun := fun h I ↦ ⟨e_prod h.1 I, h.1, h.2, rfl⟩
          map_add' := fun a b ↦ by ext I; simp [map_add]
          map_smul' := fun c a ↦ by ext I; simp [map_smul] }
      have hψ_inj : Function.Injective ψ := by
        intro a b hab
        apply Subtype.ext; apply e_prod.injective; ext I
        exact congrArg Subtype.val (congrFun hab I)
      have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
      rw [Module.finrank_pi_fintype] at h1
      have hL_eq : ∀ I : MaximalSpectrum S, Module.finrank k (L I) = Module.finrank k (L I₀) := by
        intro I
        obtain ⟨Φ, hΦ⟩ := h_iso I
        let eL : L I ≃ₗ[k] L I₀ :=
          { toFun := fun x ↦ ⟨Φ x.1, (hΦ x.1).mp x.2⟩
            invFun := fun y ↦ ⟨Φ.symm y.1, (hΦ (Φ.symm y.1)).mpr (by simp [y.2])⟩
            left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1)
            map_add' := fun a b ↦ Subtype.ext (map_add Φ a.1 b.1)
            map_smul' := fun c a ↦ Subtype.ext (map_smul Φ c a.1) }
        exact eL.finrank_eq
      simpa [hL_eq] using h1
    rw [hfin_S]
    calc Module.finrank k H_inv * p ^ g
        ≤ (Fintype.card (MaximalSpectrum S) * Module.finrank k (L I₀)) * p ^ g :=
          Nat.mul_le_mul_right _ hfin_H
      _ = Fintype.card (MaximalSpectrum S) * (Module.finrank k (L I₀) * p ^ g) := by ring
      _ ≤ Fintype.card (MaximalSpectrum S) * Module.finrank k (S ⧸ augIdeal H ^ n) :=
          Nat.mul_le_mul_left _ hloc
  · rw [not_nontrivial_iff_subsingleton] at hS
    have h0 : Module.finrank k S = 0 := Module.finrank_zero_of_subsingleton
    have h1 : Module.finrank k (frobeniusInvariantSubalg H p) = 0 :=
      Module.finrank_zero_of_subsingleton
    simp [h0, h1]

theorem finrank_prim_frobeniusInvariant_le {k S : Type} [Field k] [IsAlgClosed k]
    [CommRing S] [Algebra k S] [FiniteDimensional k S]
    (H : FiniteCommHopfAlg k S) (p g : ℕ) [Fact p.Prime] [CharP k p]
    (hdim : Module.finrank k S = p ^ (2 * g))
    (x : Fin g → S) (hx0 : ∀ i, H.counit (x i) = 0)
    (hbasis : LinearIndependent k
      (fun a : Fin g → Fin p ↦ ∏ i : Fin g, (frobeniusQuotMap H p (x i)) ^ (a i : ℕ)) ∧
      Submodule.span k (Set.range
        (fun a : Fin g → Fin p ↦ ∏ i : Fin g, (frobeniusQuotMap H p (x i)) ^ (a i : ℕ))) = ⊤)
    (H_inv : FiniteCommHopfAlg k (frobeniusInvariantSubalg H p)) :
    Module.finrank k (primSubmodule H_inv) ≤ g := by
  have hmul := finrank_frobeniusInvariant_mul_le H p g x hx0 hbasis
  rw [hdim, two_mul, pow_add] at hmul
  have hp_pos : 0 < p ^ g := pow_pos (Nat.Prime.pos Fact.out) g
  have hle : Module.finrank k (frobeniusInvariantSubalg H p) ≤ p ^ g :=
    Nat.le_of_mul_le_mul_right hmul hp_pos
  have hprim := pow_finrank_primSubmodule_le H_inv p
  exact (Nat.pow_le_pow_iff_right (Nat.Prime.one_lt Fact.out)).mp (hprim.trans hle)

end Lib.HilbertModularForms.Geometry.Engine
