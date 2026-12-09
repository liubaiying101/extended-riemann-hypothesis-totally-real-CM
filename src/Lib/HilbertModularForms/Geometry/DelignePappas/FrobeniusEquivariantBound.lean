module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Frobenius Algebra Structure and Equivariant Tangent-Space Bound

Proves:
* `adjoinRoot_X_pow_frobenius`: `L[X]/(X^e)` is a Frobenius `L`-algebra (`A ≃ₗ[L] Dual L A` as
  `A`-modules);
* `equivariantMaps`: the `L`-subspace of `A₀`-equivariant linear maps `N →ₗ[L] (M ⧸ N)`;
* `finrank_algEquiv_maps_le`: when `A ≃ₐ[L] L ⊗ A₀` is Frobenius and `M ⧸ N` is cyclic over `A₀`
  with `N` isotropic, `dim_L(equivariantMaps g N hstab) ≤ g`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

theorem adjoinRoot_X_pow_frobenius (L : Type) [Field L] (e : ℕ) (he : 0 < e) :
    ∃ φ : AdjoinRoot (Polynomial.X ^ e : Polynomial L) ≃ₗ[L]
        Module.Dual L (AdjoinRoot (Polynomial.X ^ e : Polynomial L)),
      ∀ a b c, φ (a * b) c = φ b (a * c) := by
  let P : Polynomial L := Polynomial.X ^ e
  let R := AdjoinRoot P
  have hP0 : P ≠ 0 := pow_ne_zero e Polynomial.X_ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  have hdim : pb.dim = e := by
    rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_X_pow]
  let idx : Fin pb.dim := ⟨e - 1, by omega⟩
  let lam : R →ₗ[L] L := (Finsupp.lapply idx).comp pb.basis.repr.toLinearMap
  let φ : R →ₗ[L] Module.Dual L R :=
    { toFun r :=
        { toFun s := lam (r * s)
          map_add' x y := by simp [mul_add]
          map_smul' c x := by simp }
      map_add' x y := by ext s; simp [add_mul]
      map_smul' c x := by ext s; simp }
  have hinj : Function.Injective φ := by
    intro r₁ r₂ h
    rw [← sub_eq_zero]
    by_contra hne
    set r := r₁ - r₂
    have hrep : pb.basis.repr r ≠ 0 := fun h0 ↦ hne (pb.basis.repr.injective (by simpa using h0))
    have hsupp : (pb.basis.repr r).support.Nonempty := Finsupp.support_nonempty_iff.mpr hrep
    let k0 : Fin pb.dim := (pb.basis.repr r).support.min' hsupp
    have hk0_mem : k0 ∈ (pb.basis.repr r).support := Finset.min'_mem _ hsupp
    have hk0_ne : pb.basis.repr r k0 ≠ 0 := Finsupp.mem_support_iff.mp hk0_mem
    have hk0_lt : k0.val < e := hdim ▸ k0.isLt
    let s : R := pb.gen ^ (e - 1 - k0.val)
    have h0 : φ r s = 0 := by
      have : φ r₁ s = φ r₂ s := congrArg (fun f : Module.Dual L R ↦ f s) h
      dsimp [r, φ] at this ⊢
      rw [sub_mul, map_sub, sub_eq_zero, this]
    have hsum : r = ∑ k : Fin pb.dim, pb.basis.repr r k • pb.gen ^ k.val := by
      conv_lhs => rw [← pb.basis.sum_repr r]
      simp [pb.basis_eq_pow]
    have hpow_e : pb.gen ^ e = 0 := by
      change (AdjoinRoot.root P) ^ e = 0
      rw [← AdjoinRoot.mk_X, ← map_pow]
      exact AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    have hmul : r * s = pb.basis.repr r k0 • pb.gen ^ (e - 1) := by
      conv_lhs => rw [hsum]
      rw [Finset.sum_mul, Finset.sum_eq_single k0]
      · simp only [s, Algebra.smul_mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : k0.val ≤ e - 1)]
      · intro k _ hkne
        by_cases hk : pb.basis.repr r k = 0
        · simp [hk]
        · have hk_mem : k ∈ (pb.basis.repr r).support := Finsupp.mem_support_iff.mpr hk
          have hle : k0 < k := lt_of_le_of_ne (Finset.min'_le _ _ hk_mem) hkne.symm
          have hk_lt : k.val < e := hdim ▸ k.isLt
          have hge : e ≤ k.val + (e - 1 - k0.val) := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
          rw [Algebra.smul_mul_assoc, ← pow_add, hm, pow_add, hpow_e, zero_mul, smul_zero]
      · intro hk0; exact absurd (Finset.mem_univ k0) hk0
    have hlam : lam (r * s) = pb.basis.repr r k0 := by
      rw [hmul]
      have hidx : pb.gen ^ (e - 1) = pb.basis idx := by simp [pb.basis_eq_pow, idx]
      rw [hidx, map_smul, smul_eq_mul]
      simp only [lam, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        Finsupp.lapply_apply, pb.basis.repr_self, Finsupp.single_eq_same, mul_one]
    exact hk0_ne (hlam ▸ h0)
  have : FiniteDimensional L R := pb.finite
  have hfin : Module.finrank L R = Module.finrank L (Module.Dual L R) :=
    (Subspace.dual_finrank_eq (K := L) (V := R)).symm
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact ⟨LinearEquiv.ofBijective φ hbij, fun a b c ↦ by simp [φ, mul_assoc, mul_left_comm]⟩

def equivariantMaps {k L A₀ : Type} [CommRing k] [Field L] [Algebra k L]
    [CommRing A₀] [Algebra k A₀]
    (g : ℕ) (N : Module.Grassmannian L (L ⊗[k] (A₀ × Module.Dual k A₀)) g)
    (hstab : ∀ a : A₀, N.toSubmodule ∈
      Module.End.invtSubmodule ((algActionEnd k A₀ a).baseChange L)) :
    Submodule L (N.toSubmodule →ₗ[L]
      ((L ⊗[k] (A₀ × Module.Dual k A₀)) ⧸ N.toSubmodule)) where
  carrier := { f | ∀ (a : A₀) (n : N.toSubmodule),
    f ⟨(algActionEnd k A₀ a).baseChange L n.val, hstab a n.property⟩ =
      Submodule.mapQ N.toSubmodule N.toSubmodule
        ((algActionEnd k A₀ a).baseChange L) (hstab a) (f n) }
  zero_mem' := by intro a n; simp
  add_mem' := by intro f h hf hh a n; simp [hf a n, hh a n]
  smul_mem' := by intro c f hf a n; simp [hf a n]

theorem finrank_algEquiv_maps_le {k L A₀ A : Type} [Field k] [Field L] [Algebra k L]
    [CommRing A₀] [Algebra k A₀] [FiniteDimensional k A₀]
    [CommRing A] [Algebra L A] (eA : (L ⊗[k] A₀) ≃ₐ[L] A)
    (g : ℕ) (hA₀ : Module.finrank k A₀ = g)
    (φA : A ≃ₗ[L] Module.Dual L A) (hφA : ∀ a b c, φA (a * b) c = φA b (a * c))
    (N : Module.Grassmannian L (L ⊗[k] (A₀ × Module.Dual k A₀)) g)
    (hiso : N.toSubmodule ≤
      ((canonicalSymplecticForm k A₀).baseChange L).orthogonal N.toSubmodule)
    (hstab : ∀ a : A₀, N.toSubmodule ∈
      Module.End.invtSubmodule ((algActionEnd k A₀ a).baseChange L))
    (q₀ : (L ⊗[k] (A₀ × Module.Dual k A₀)) ⧸ N.toSubmodule)
    (hq₀ : Submodule.span L (Set.range fun a : A₀ ↦ Submodule.Quotient.mk (p := N.toSubmodule)
      ((algActionEnd k A₀ a).baseChange L (Quotient.out q₀))) = ⊤) :
    Module.finrank L (equivariantMaps g N hstab) ≤ g := by
  let M := L ⊗[k] (A₀ × Module.Dual k A₀)
  let Q := M ⧸ N.toSubmodule
  have : FiniteDimensional L (L ⊗[k] A₀) := inferInstance
  have : FiniteDimensional L A := Module.Finite.equiv eA.toLinearEquiv
  have : FiniteDimensional L M := inferInstance
  have hfinA : Module.finrank L A = g := by
    rw [← eA.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct,
      Module.finrank_self, one_mul, hA₀]
  have hfinM : Module.finrank L M = 2 * g := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul,
      Module.finrank_prod, Subspace.dual_finrank_eq, hA₀, two_mul]
  have hfinQ : Module.finrank L Q = g := N.finrank_quotient
  have hfinN : Module.finrank L N.toSubmodule = g := by
    have hsum := Submodule.finrank_quotient_add_finrank N.toSubmodule
    change Module.finrank L Q + Module.finrank L N.toSubmodule = Module.finrank L M at hsum
    omega
  let act₀ : A₀ →ₐ[k] Module.End k (A₀ × Module.Dual k A₀) :=
    { toFun := algActionEnd k A₀
      map_one' := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [algActionEnd])
        (LinearMap.ext fun _ ↦ by simp [algActionEnd])
      map_mul' a b := LinearMap.ext fun ⟨_, x₂⟩ ↦ Prod.ext (by simp [algActionEnd, mul_assoc])
        (LinearMap.ext fun y ↦ by
          change x₂ (a * b * y) = x₂ (b * (a * y))
          rw [mul_assoc, mul_left_comm])
      map_zero' := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [algActionEnd])
        (LinearMap.ext fun _ ↦ by simp [algActionEnd])
      map_add' a b := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [algActionEnd, add_mul])
        (LinearMap.ext fun _ ↦ by simp [algActionEnd, add_mul])
      commutes' c := LinearMap.ext fun ⟨x₁, x₂⟩ ↦ Prod.ext
        (by simp [algActionEnd, Algebra.smul_def])
        (LinearMap.ext fun y ↦ by simp [algActionEnd, ← Algebra.smul_def]) }
  let actM₀ : A₀ →ₐ[k] Module.End L M :=
    { toFun a := (act₀ a).baseChange L
      map_one' := by simp [LinearMap.baseChange_one]
      map_mul' a b := by simp [LinearMap.baseChange_mul]
      map_zero' := by simp [LinearMap.baseChange_zero]
      map_add' a b := by simp [LinearMap.baseChange_add]
      commutes' c := by
        rw [act₀.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.baseChange_smul,
          LinearMap.baseChange_one]; rfl }
  let actML : (L ⊗[k] A₀) →ₐ[L] Module.End L M :=
    Algebra.TensorProduct.lift (Algebra.ofId L (Module.End L M)) actM₀ fun l a ↦
      LinearMap.ext fun x ↦ by
        change l • actM₀ a x = actM₀ a (l • x)
        rw [map_smul]
  let actA : A →ₐ[L] Module.End L M := actML.comp eA.symm.toAlgHom
  have hact_tmul (a : A₀) (m : M) : actA (eA (1 ⊗ₜ[k] a)) m = (algActionEnd k A₀ a).baseChange L m := by
    change actML (eA.symm (eA (1 ⊗ₜ[k] a))) m = _
    rw [eA.symm_apply_apply]
    simp [actML, actM₀, act₀]
  have hact_stab (a : A) {m : M} (hm : m ∈ N.toSubmodule) : actA a m ∈ N.toSubmodule := by
    obtain ⟨t, rfl⟩ := eA.surjective a
    induction t using TensorProduct.inductionOn with
    | tmul l a₀ =>
      have hl : eA (l ⊗ₜ[k] a₀) = l • eA (1 ⊗ₜ[k] a₀) := by
        rw [← map_smul]; congr 1; simp [TensorProduct.smul_tmul']
      rw [hl, map_smul, LinearMap.smul_apply, hact_tmul]
      exact N.toSubmodule.smul_mem l (hstab a₀ hm)
    | add u v hu hv =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact N.toSubmodule.add_mem hu hv
  let actQ (a : A) : Q →ₗ[L] Q :=
    Submodule.mapQ N.toSubmodule N.toSubmodule (actA a) fun _ hx ↦ hact_stab a hx
  have hactQ_mul (a b : A) (q : Q) : actQ (a * b) q = actQ a (actQ b q) := by
    induction q using Quotient.inductionOn' with | h m =>
      change Submodule.Quotient.mk (actA (a * b) m) = Submodule.Quotient.mk (actA a (actA b m))
      rw [map_mul]; rfl
  let ψ : A →ₗ[L] Q :=
    { toFun a := actQ a q₀
      map_add' a b := by
        induction q₀ using Quotient.inductionOn' with | h m =>
          change Submodule.Quotient.mk (actA (a + b) m) =
            Submodule.Quotient.mk (actA a m) + Submodule.Quotient.mk (actA b m)
          rw [map_add]; rfl
      map_smul' c a := by
        induction q₀ using Quotient.inductionOn' with | h m =>
          change Submodule.Quotient.mk (actA (c • a) m) = c • Submodule.Quotient.mk (actA a m)
          rw [map_smul]; rfl }
  have hψ_surj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hq₀, Submodule.span_le]
    rintro _ ⟨a₀, rfl⟩
    refine ⟨eA (1 ⊗ₜ[k] a₀), ?_⟩
    dsimp [ψ]
    conv_lhs => rw [← Quotient.out_eq q₀]
    change Submodule.Quotient.mk (actA (eA (1 ⊗ₜ[k] a₀)) (Quotient.out q₀)) = _
    rw [hact_tmul]
  let ψE : A ≃ₗ[L] Q := LinearEquiv.ofBijective ψ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfinA.trans hfinQ.symm)).mpr hψ_surj,
      hψ_surj⟩
  have hψE_mul (a b : A) : ψE (a * b) = actQ a (ψE b) := hactQ_mul a b q₀
  let ωL := (canonicalSymplecticForm k A₀).baseChange L
  have hω_adj (a : A) (x y : M) : ωL (actA a x) y = ωL x (actA a y) := by
    obtain ⟨t, rfl⟩ := eA.surjective a
    induction t using TensorProduct.inductionOn with
    | tmul l a₀ =>
      have hl : eA (l ⊗ₜ[k] a₀) = l • eA (1 ⊗ₜ[k] a₀) := by
        rw [← map_smul]; congr 1; simp [TensorProduct.smul_tmul']
      rw [hl, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
        LinearMap.smul_apply, hact_tmul, hact_tmul]
      congr 1
      induction x using TensorProduct.inductionOn with
      | tmul lx x₀ =>
        induction y using TensorProduct.inductionOn with
        | tmul ly y₀ =>
          simp only [ωL, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
            canonicalSymplecticForm, algActionEnd, LinearMap.mk₂_apply, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.comp_apply]
          rfl
        | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply]; rw [hx₁, hx₂]
    | add u v hu hv => simp [map_add, hu, hv]
  have hω_nondeg : ∀ m : M, (∀ m' : M, ωL m m' = 0) → m = 0 := by
    classical
    let b := Module.Basis.ofVectorSpace k A₀
    let bL := Algebra.TensorProduct.basis L b
    let bdL := Algebra.TensorProduct.basis L b.dualBasis
    let eM : M ≃ₗ[L] (L ⊗[k] A₀) × (L ⊗[k] Module.Dual k A₀) :=
      TensorProduct.prodRight k L L A₀ (Module.Dual k A₀)
    intro m hm
    apply eM.injective
    rw [map_zero]
    ext1
    · refine bL.ext_elem fun i ↦ ?_
      have h0 := hm (1 ⊗ₜ[k] (0, b.coord i))
      have hev : ∀ u : M, ωL u (1 ⊗ₜ[k] (0, b.coord i)) = bL.repr (eM u).1 i := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul l u₀ =>
          simp only [ωL, LinearMap.BilinForm.baseChange_tmul, canonicalSymplecticForm,
            LinearMap.mk₂_apply, mul_one, map_zero, sub_zero, eM]
          rw [TensorProduct.prodRight_tmul]
          change (b.coord i u₀.1) • l = (bL.repr (l ⊗ₜ[k] u₀.1)) i
          rw [Algebra.smul_def, mul_comm]
          simp [bL]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
      rw [← hev m, h0]; simp
    · refine bdL.ext_elem fun i ↦ ?_
      have h0 := hm (1 ⊗ₜ[k] (b i, 0))
      have hev : ∀ u : M, ωL u (1 ⊗ₜ[k] (b i, 0)) = -(bdL.repr (eM u).2 i) := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul l u₀ =>
          simp only [ωL, LinearMap.BilinForm.baseChange_tmul, canonicalSymplecticForm,
            LinearMap.mk₂_apply, mul_one, LinearMap.zero_apply, zero_sub, eM]
          rw [TensorProduct.prodRight_tmul]
          change -(u₀.2 (b i)) • l = -(bdL.repr (l ⊗ₜ[k] u₀.2) i)
          rw [neg_smul, Algebra.smul_def, mul_comm]
          congr 1
          have hcoord : u₀.2 (b i) = b.dualBasis.repr u₀.2 i :=
            (b.dualBasis_repr u₀.2 i).symm
          rw [hcoord]
          simp [bdL]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]; ring
      have hneg : -(bdL.repr (eM m).2 i) = 0 := hev m ▸ h0
      simp only [map_zero, Prod.snd_zero, Finsupp.zero_apply]
      exact neg_eq_zero.mp hneg
  have hω_symm (x y : M) : ωL x y = - ωL y x := by
    induction x using TensorProduct.inductionOn with
    | tmul lx x₀ =>
      induction y using TensorProduct.inductionOn with
      | tmul ly y₀ =>
        simp only [ωL, LinearMap.BilinForm.baseChange_tmul, canonicalSymplecticForm,
          LinearMap.mk₂_apply]
        rw [← neg_smul]
        congr 1 <;> ring
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]; abel
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]; abel
  let η : N.toSubmodule →ₗ[L] Module.Dual L Q :=
    { toFun n := Submodule.liftQ N.toSubmodule (ωL n.val) fun m hm ↦ by
        change ωL n.val m = 0
        rw [hω_symm]
        exact neg_eq_zero.mpr (hiso n.property m hm)
      map_add' x y := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun m ↦ by simp
      map_smul' c x := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun m ↦ by simp }
  have hη_inj : Function.Injective η := by
    intro n₁ n₂ h
    ext1
    apply sub_eq_zero.mp
    apply hω_nondeg (n₁.val - n₂.val)
    intro m'
    have h0 := congrArg (fun f : Module.Dual L Q ↦ f (Submodule.Quotient.mk m')) h
    change ωL n₁.val m' = ωL n₂.val m' at h0
    rw [map_sub, LinearMap.sub_apply, h0, sub_self]
  have : FiniteDimensional L Q := inferInstance
  have hfin_dQ : Module.finrank L (Module.Dual L Q) = g := by
    rw [Subspace.dual_finrank_eq, hfinQ]
  let ηE : N.toSubmodule ≃ₗ[L] Module.Dual L Q := LinearEquiv.ofBijective η
    ⟨hη_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfinN.trans hfin_dQ.symm)).mp hη_inj⟩
  let Θ : N.toSubmodule ≃ₗ[L] A :=
    ηE.trans ((LinearEquiv.congrLeft L L ψE).symm.trans φA.symm)
  have hΘ_act (a : A) (n : N.toSubmodule) :
      Θ ⟨actA a n.val, hact_stab a n.property⟩ = a * Θ n := by
    apply φA.injective
    dsimp [Θ]
    rw [φA.apply_symm_apply]
    refine LinearMap.ext fun b ↦ ?_
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (ψE b)
    have hm_ab : Submodule.Quotient.mk (p := N.toSubmodule) (actA a m) = ψE (a * b) := by
      rw [hψE_mul, ← hm]; rfl
    change η ⟨actA a n.val, hact_stab a n.property⟩ (ψE b) = φA (a * Θ n) b
    rw [hφA, ← hm]
    have hrhs : φA (Θ n) (a * b) = η n (ψE (a * b)) := by
      dsimp [Θ]; rw [φA.apply_symm_apply]; rfl
    rw [hrhs, ← hm_ab]
    exact hω_adj a n.val m
  let S := equivariantMaps g N hstab
  have hS_act (f : S) (a : A) (n : N.toSubmodule) :
      f.val ⟨actA a n.val, hact_stab a n.property⟩ = actQ a (f.val n) := by
    obtain ⟨t, rfl⟩ := eA.surjective a
    induction t using TensorProduct.inductionOn with
    | tmul l a₀ =>
      have hl : eA (l ⊗ₜ[k] a₀) = l • eA (1 ⊗ₜ[k] a₀) := by
        rw [← map_smul]; congr 1; simp [TensorProduct.smul_tmul']
      have heq : (⟨actA (eA (l ⊗ₜ[k] a₀)) n.val, hact_stab _ n.property⟩ : N.toSubmodule) =
          l • ⟨(algActionEnd k A₀ a₀).baseChange L n.val, hstab a₀ n.property⟩ := by
        ext1; simp [hl, hact_tmul]
      rw [heq, map_smul, f.property a₀ n]
      induction f.val n using Quotient.inductionOn' with | h m =>
        change Submodule.Quotient.mk _ = actQ (eA (l ⊗ₜ[k] a₀)) (Submodule.Quotient.mk m)
        simp only [hl, map_smul, actQ]
        change _ = Submodule.Quotient.mk ((l • actA (eA (1 ⊗ₜ[k] a₀))) m)
        rw [LinearMap.smul_apply, hact_tmul]
    | add u v hu hv =>
      have heq : (⟨actA (eA (u + v)) n.val, hact_stab _ n.property⟩ : N.toSubmodule) =
          ⟨actA (eA u) n.val, hact_stab _ n.property⟩ +
          ⟨actA (eA v) n.val, hact_stab _ n.property⟩ := by
        ext1; simp
      rw [heq, map_add, hu, hv]
      induction f.val n using Quotient.inductionOn' with | h m =>
        change Submodule.Quotient.mk (actA (eA u) m) + Submodule.Quotient.mk (actA (eA v) m) =
          Submodule.Quotient.mk (actA (eA (u + v)) m)
        rw [map_add, map_add, LinearMap.add_apply]; rfl
  let evS : S →ₗ[L] A :=
    { toFun f := ψE.symm (f.val (Θ.symm 1))
      map_add' f h := by simp
      map_smul' c f := by simp }
  have hevS_inj : Function.Injective evS := by
    intro f₁ f₂ h
    ext1
    refine LinearMap.ext fun n ↦ ?_
    have h1 : f₁.val (Θ.symm 1) = f₂.val (Θ.symm 1) := ψE.symm.injective h
    have hn : n = ⟨actA (Θ n) (Θ.symm 1).val, hact_stab (Θ n) (Θ.symm 1).property⟩ := by
      apply Θ.injective
      rw [hΘ_act, Θ.apply_symm_apply, mul_one]
    rw [hn, hS_act f₁, hS_act f₂, h1]
  exact (LinearMap.finrank_le_finrank_of_injective hevS_inj).trans hfinA.le

end Lib.HilbertModularForms.Geometry.DelignePappas
