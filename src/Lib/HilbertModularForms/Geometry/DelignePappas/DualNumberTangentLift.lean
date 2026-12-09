module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Grassmannian
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Grassmannian.Basic

/-!
# Dual-Number Tangent Lifting Infrastructure for Grassmannians

Provides the standard projections/inclusions for `DualNumber L` and `TrivSqZeroExt L (L × L)`
tensored with a `k`-module `V₀`, the surjective lift lemma `grassmannian_surj_lift`, and the
flatness property `inrM_mem_of_dualNumber_lift` used to construct the Kodaira–Spencer tangent map
on the Deligne–Pappas local model.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace Lib.HilbertModularForms.Geometry.DelignePappas

lemma tsze_fst {R M : Type} [AddZeroClass R] [AddZeroClass M] (r : R) (m : M) :
    (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).fst = r := by
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

lemma tsze_snd {R M : Type} [AddZeroClass R] [AddZeroClass M] (r : R) (m : M) :
    (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).snd = m := by
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

def fstD (k L : Type) [CommRing k] [Field L] [Algebra k L] : DualNumber L →ₐ[k] L :=
  TrivSqZeroExt.fstHom k L L

def inlD (k L : Type) [CommRing k] [Field L] [Algebra k L] : L →ₐ[k] DualNumber L where
  toFun c := TrivSqZeroExt.inl c
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  commutes' r := by rw [IsScalarTower.algebraMap_apply k L (DualNumber L)]; rfl

def sndDL (k L : Type) [CommRing k] [Field L] [Algebra k L] : DualNumber L →ₗ[k] L where
  toFun d := d.snd
  map_add' _ _ := rfl
  map_smul' r d := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k L (DualNumber L)]
    change (TrivSqZeroExt.inl (algebraMap k L r) * d).snd = (RingHom.id k) r • d.snd
    simp [Algebra.smul_def, RingHom.id_apply]

def inrDL (k L : Type) [CommRing k] [Field L] [Algebra k L] : L →ₗ[k] DualNumber L where
  toFun c := TrivSqZeroExt.inr c
  map_add' _ _ := by ext <;> simp
  map_smul' r c := by
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k L (DualNumber L)]
    change TrivSqZeroExt.inr (algebraMap k L r * c) =
      TrivSqZeroExt.inl (algebraMap k L r) * TrivSqZeroExt.inr c
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, mul_zero]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, op_smul_eq_mul, smul_eq_mul]
      ring

def fstM (k L V₀ : Type) [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀] [Module k V₀] :
    (DualNumber L ⊗[k] V₀) →ₗ[k] (L ⊗[k] V₀) :=
  (fstD k L).toLinearMap.rTensor V₀

def sndM (k L V₀ : Type) [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀] [Module k V₀] :
    (DualNumber L ⊗[k] V₀) →ₗ[k] (L ⊗[k] V₀) :=
  (sndDL k L).rTensor V₀

def inlM (k L V₀ : Type) [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀] [Module k V₀] :
    (L ⊗[k] V₀) →ₗ[k] (DualNumber L ⊗[k] V₀) :=
  (inlD k L).toLinearMap.rTensor V₀

def inrM (k L V₀ : Type) [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀] [Module k V₀] :
    (L ⊗[k] V₀) →ₗ[k] (DualNumber L ⊗[k] V₀) :=
  (inrDL k L).rTensor V₀

lemma fstM_inlM {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (m : L ⊗[k] V₀) : fstM k L V₀ (inlM k L V₀ m) = m := by
  induction m using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hu hv => simp [map_add, hu, hv]

lemma eps_smul_inlM {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (m : L ⊗[k] V₀) :
    (DualNumber.eps : DualNumber L) • inlM k L V₀ m = inrM k L V₀ m := by
  induction m using TensorProduct.inductionOn with
  | tmul l v =>
    change (DualNumber.eps * TrivSqZeroExt.inl l) ⊗ₜ[k] v = TrivSqZeroExt.inr l ⊗ₜ[k] v
    congr 1; ext <;> simp
  | add _ _ hu hv => simp [smul_add, map_add, hu, hv]

lemma eps_smul_inrM {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (m : L ⊗[k] V₀) :
    (DualNumber.eps : DualNumber L) • inrM k L V₀ m = 0 := by
  induction m using TensorProduct.inductionOn with
  | tmul l v =>
    change (DualNumber.eps * TrivSqZeroExt.inr l) ⊗ₜ[k] v = 0
    have h0 : (DualNumber.eps : DualNumber L) * TrivSqZeroExt.inr l = 0 := by ext <;> simp
    rw [h0, TensorProduct.zero_tmul]
  | add _ _ hu hv => simp [smul_add, map_add, hu, hv]

lemma fstM_eps_smul {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (x : DualNumber L ⊗[k] V₀) :
    fstM k L V₀ ((DualNumber.eps : DualNumber L) • x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul d v => change fstD k L (DualNumber.eps * d) ⊗ₜ[k] v = 0; simp [fstD]
  | add _ _ hu hv => simp [smul_add, map_add, hu, hv]

lemma dualNumber_decomp {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (x : DualNumber L ⊗[k] V₀) :
    inlM k L V₀ (fstM k L V₀ x) + inrM k L V₀ (sndM k L V₀ x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul d v =>
    change TrivSqZeroExt.inl d.fst ⊗ₜ[k] v + TrivSqZeroExt.inr d.snd ⊗ₜ[k] v = d ⊗ₜ[k] v
    rw [← TensorProduct.add_tmul]; congr 1; ext <;> simp
  | add _ _ hu hv => simp only [map_add]; rw [add_add_add_comm, hu, hv]

lemma inlD_smul_inlM {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (c : L) (m : L ⊗[k] V₀) :
    inlD k L c • inlM k L V₀ m = inlM k L V₀ (c • m) := by
  induction m using TensorProduct.inductionOn with
  | tmul l v =>
    change (TrivSqZeroExt.inl c * TrivSqZeroExt.inl l) ⊗ₜ[k] v = TrivSqZeroExt.inl (c * l) ⊗ₜ[k] v
    congr 1; ext <;> simp
  | add _ _ hu hv => simp [smul_add, map_add, hu, hv]

lemma inlD_smul_inrM {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (c : L) (m : L ⊗[k] V₀) :
    inlD k L c • inrM k L V₀ m = inrM k L V₀ (c • m) := by
  induction m using TensorProduct.inductionOn with
  | tmul l v =>
    change (TrivSqZeroExt.inl c * TrivSqZeroExt.inr l) ⊗ₜ[k] v = TrivSqZeroExt.inr (c * l) ⊗ₜ[k] v
    congr 1; ext <;> simp; ring
  | add _ _ hu hv => simp [smul_add, map_add, hu, hv]

lemma baseChange_inlM {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (f : V₀ →ₗ[k] V₀) (m : L ⊗[k] V₀) :
    f.baseChange (DualNumber L) (inlM k L V₀ m) = inlM k L V₀ (f.baseChange L m) := by
  induction m using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hu hv => simp [map_add, hu, hv]

lemma baseChange_inrM {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (f : V₀ →ₗ[k] V₀) (m : L ⊗[k] V₀) :
    f.baseChange (DualNumber L) (inrM k L V₀ m) = inrM k L V₀ (f.baseChange L m) := by
  induction m using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ hu hv => simp [map_add, hu, hv]

lemma grassmannian_surj_lift {k L V₀ B : Type} [CommRing k] [Field L] [Algebra k L]
    [AddCommGroup V₀] [Module k V₀] [CommRing B] [Algebra k B] {g : ℕ}
    (π : B →ₐ[k] L) (hinl : L →+* B) (hπ_inl : ∀ c : L, π (hinl c) = c)
    (N : Module.Grassmannian L (L ⊗[k] V₀) g)
    (NB : Module.Grassmannian B (B ⊗[k] V₀) g) (hNB : Module.Grassmannian.map π NB = N) :
    ∀ n ∈ N.toSubmodule, ∃ x ∈ NB.toSubmodule, π.toLinearMap.rTensor V₀ x = n := by
  let πM : (B ⊗[k] V₀) →ₗ[k] (L ⊗[k] V₀) := π.toLinearMap.rTensor V₀
  have hspan := Module.Grassmannian.map_toSubmodule_eq_span π NB
  rw [hNB] at hspan
  have himg : (πM '' NB.toSubmodule) = N.toSubmodule := by
    have hle : (πM '' NB.toSubmodule) ⊆ N.toSubmodule := by
      rintro _ ⟨x, hx, rfl⟩
      rw [← hNB]; exact Module.Grassmannian.rTensor_mem_map π hx
    have hlin (c : L) (x : B ⊗[k] V₀) : πM (hinl c • x) = c • πM x := by
      induction x using TensorProduct.inductionOn with
      | tmul b w =>
        change π (hinl c * b) ⊗ₜ[k] w = c • (π b ⊗ₜ[k] w)
        rw [map_mul, hπ_inl, TensorProduct.smul_tmul', smul_eq_mul]
      | add _ _ hx' hy' => simp only [smul_add, map_add, hx', hy']
    refine Set.Subset.antisymm hle fun n hn ↦ ?_
    have hn' : n ∈ Submodule.span L (πM '' NB.toSubmodule) := hspan ▸ hn
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hn'
    · intro y hy; exact hy
    · exact ⟨0, NB.toSubmodule.zero_mem, map_zero _⟩
    · rintro _ _ _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
      exact ⟨x₁ + x₂, NB.toSubmodule.add_mem hx₁ hx₂, map_add _ _ _⟩
    · rintro c _ _ ⟨x, hx, rfl⟩
      exact ⟨hinl c • x, NB.toSubmodule.smul_mem (hinl c) hx, hlin c x⟩
  intro n hn
  rw [← SetLike.mem_coe, ← himg] at hn
  exact hn

lemma inrM_mem_of_dualNumber_lift {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L]
    [AddCommGroup V₀] [Module k V₀] {g : ℕ}
    (N : Module.Grassmannian L (L ⊗[k] V₀) g)
    (NB : Module.Grassmannian (DualNumber L) (DualNumber L ⊗[k] V₀) g)
    (hNB : Module.Grassmannian.map (fstD k L) NB = N) {y : L ⊗[k] V₀}
    (hy : inrM k L V₀ y ∈ NB.toSubmodule) : y ∈ N.toSubmodule := by
  let QD := (DualNumber L ⊗[k] V₀) ⧸ NB.toSubmodule
  have : Module.Projective (DualNumber L) QD := NB.projective_quotient
  let pQ : (QD →₀ DualNumber L) →ₗ[DualNumber L] QD := Finsupp.linearCombination (DualNumber L) id
  have hpQ : Function.Surjective pQ := Finsupp.linearCombination_id_surjective (DualNumber L) QD
  obtain ⟨sQ, hsQ⟩ := Module.projective_lifting_property pQ LinearMap.id hpQ
  let q : QD := Submodule.Quotient.mk (inlM k L V₀ y)
  have hq0 : (DualNumber.eps : DualNumber L) • q = 0 := by
    change Submodule.Quotient.mk ((DualNumber.eps : DualNumber L) • inlM k L V₀ y) = 0
    rw [eps_smul_inlM, Submodule.Quotient.mk_eq_zero]; exact hy
  have hs0 : (DualNumber.eps : DualNumber L) • sQ q = 0 := by rw [← map_smul, hq0, map_zero]
  let t : QD →₀ DualNumber L :=
    Finsupp.mapRange (fun d : DualNumber L ↦ TrivSqZeroExt.inl d.snd) (by simp) (sQ q)
  have hst : sQ q = (DualNumber.eps : DualNumber L) • t := by
    refine Finsupp.ext fun i ↦ ?_
    have hi := congrArg (fun f : QD →₀ DualNumber L ↦ f i) hs0
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hi
    have hfst0 : (sQ q i).fst = 0 := by simpa using congrArg TrivSqZeroExt.snd hi
    have ht : t i = TrivSqZeroExt.inl (sQ q i).snd := Finsupp.mapRange_apply
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have heps : (DualNumber.eps : DualNumber L) = TrivSqZeroExt.inr 1 := rfl
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_mul, hfst0, heps, TrivSqZeroExt.fst_inr, zero_mul]
    · rw [heps, TrivSqZeroExt.snd_mul, ht, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, op_smul_eq_mul, smul_eq_mul, one_mul,
        mul_zero, zero_add]
  have hq_eps : q = (DualNumber.eps : DualNumber L) • pQ t := by
    calc q = pQ (sQ q) := (LinearMap.congr_fun hsQ q).symm
      _ = pQ ((DualNumber.eps : DualNumber L) • t) := by rw [hst]
      _ = (DualNumber.eps : DualNumber L) • pQ t := map_smul _ _ _
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (pQ t)
  have hsub : inlM k L V₀ y - (DualNumber.eps : DualNumber L) • w ∈ NB.toSubmodule := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    change q - (DualNumber.eps : DualNumber L) • Submodule.Quotient.mk w = 0
    rw [hw, hq_eps, sub_self]
  have hmem := Module.Grassmannian.rTensor_mem_map (fstD k L) hsub
  rw [hNB] at hmem
  change fstM k L V₀ (inlM k L V₀ y - (DualNumber.eps : DualNumber L) • w) ∈ N.toSubmodule at hmem
  simpa [map_sub, fstM_inlM, fstM_eps_smul] using hmem

def algHomOfDer {k S L : Type} [CommRing k] [CommRing S] [Algebra k S] [Field L] [Algebra k L]
    [Algebra S L] [IsScalarTower k S L] (D : Derivation k S L) :
    S →ₐ[k] DualNumber L where
  toFun s := TrivSqZeroExt.inl (algebraMap S L s) + TrivSqZeroExt.inr (D s)
  map_one' := by simp [D.map_one_eq_zero]
  map_mul' a b := by
    ext
    · simp [map_mul]
    · have hl : D (a * b) = algebraMap S L a * D b + algebraMap S L b * D a := by
        rw [D.leibniz]; simp [Algebra.smul_def]
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, add_zero, zero_add, hl, op_smul_eq_mul, smul_eq_mul]
      ring
  map_zero' := by simp
  map_add' a b := by ext <;> simp [map_add]
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply k L (DualNumber L)]
    change TrivSqZeroExt.inl (algebraMap S L (algebraMap k S r)) +
        TrivSqZeroExt.inr (D (algebraMap k S r)) = TrivSqZeroExt.inl (algebraMap k L r)
    rw [← IsScalarTower.algebraMap_apply k S L, D.map_algebraMap, TrivSqZeroExt.inr_zero, add_zero]

def fstP (k L : Type) [CommRing k] [Field L] [Algebra k L] :
    TrivSqZeroExt L (L × L) →ₐ[k] L := TrivSqZeroExt.fstHom k L (L × L)

def inlP (k L : Type) [CommRing k] [Field L] [Algebra k L] :
    L →ₐ[k] TrivSqZeroExt L (L × L) where
  toFun c := TrivSqZeroExt.inl c
  map_one' := rfl
  map_mul' _ _ := by rw [TrivSqZeroExt.inl_mul]
  map_zero' := rfl
  map_add' _ _ := by rw [TrivSqZeroExt.inl_add]
  commutes' r := by rw [IsScalarTower.algebraMap_apply k L (TrivSqZeroExt L (L × L))]; rfl

def tszeMap (k : Type) {L M₁ M₂ : Type} [CommRing k] [Field L] [Algebra k L]
    [AddCommGroup M₁] [Module k M₁] [Module L M₁] [Module Lᵐᵒᵖ M₁]
    [IsScalarTower k L M₁] [IsCentralScalar L M₁]
    [AddCommGroup M₂] [Module k M₂] [Module L M₂] [Module Lᵐᵒᵖ M₂]
    [IsScalarTower k L M₂] [IsCentralScalar L M₂]
    (f : M₁ →ₗ[L] M₂) : TrivSqZeroExt L M₁ →ₐ[k] TrivSqZeroExt L M₂ where
  toFun p := TrivSqZeroExt.inl p.fst + TrivSqZeroExt.inr (f p.snd)
  map_one' := TrivSqZeroExt.ext (by rw [tsze_fst, TrivSqZeroExt.fst_one]; rfl)
    (by rw [tsze_snd, TrivSqZeroExt.snd_one, map_zero]; rfl)
  map_mul' a b := TrivSqZeroExt.ext
    (by rw [tsze_fst, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, tsze_fst, tsze_fst])
    (by rw [tsze_snd, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul,
          tsze_fst, tsze_fst, tsze_snd, tsze_snd, map_add, map_smul, op_smul_eq_smul,
          op_smul_eq_smul, map_smul])
  map_zero' := TrivSqZeroExt.ext (by rw [tsze_fst, TrivSqZeroExt.fst_zero]; rfl)
    (by rw [tsze_snd, TrivSqZeroExt.snd_zero, map_zero]; rfl)
  map_add' a b := TrivSqZeroExt.ext
    (by rw [tsze_fst, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, tsze_fst, tsze_fst])
    (by rw [tsze_snd, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, tsze_snd, tsze_snd, map_add])
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply k L (TrivSqZeroExt L M₁),
      IsScalarTower.algebraMap_apply k L (TrivSqZeroExt L M₂)]
    refine TrivSqZeroExt.ext
      (by rw [tsze_fst]; change (TrivSqZeroExt.inl (algebraMap k L r) : TrivSqZeroExt L M₁).fst = _; rw [TrivSqZeroExt.fst_inl]; rfl)
      (by rw [tsze_snd]; change f (TrivSqZeroExt.inl (algebraMap k L r) : TrivSqZeroExt L M₁).snd = _; rw [TrivSqZeroExt.snd_inl, map_zero]; rfl)

def proj₁D (k L : Type) [CommRing k] [Field L] [Algebra k L] :
    TrivSqZeroExt L (L × L) →ₐ[k] DualNumber L :=
  tszeMap k (LinearMap.fst L L L)

def proj₂D (k L : Type) [CommRing k] [Field L] [Algebra k L] :
    TrivSqZeroExt L (L × L) →ₐ[k] DualNumber L :=
  tszeMap k (LinearMap.snd L L L)

def projAddD (k L : Type) [CommRing k] [Field L] [Algebra k L] :
    TrivSqZeroExt L (L × L) →ₐ[k] DualNumber L :=
  tszeMap k (LinearMap.fst L L L + LinearMap.snd L L L)

def sndP₁L (k L : Type) [CommRing k] [Field L] [Algebra k L] :
    TrivSqZeroExt L (L × L) →ₗ[k] L where
  toFun p := p.snd.1
  map_add' a b := by rw [TrivSqZeroExt.snd_add, Prod.fst_add]
  map_smul' r p := by
    dsimp only [RingHom.id_apply]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k L (TrivSqZeroExt L (L × L))]
    change ((TrivSqZeroExt.inl (algebraMap k L r) : TrivSqZeroExt L (L × L)) * p).snd.1 = _
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
    simp [Algebra.smul_def]

def sndP₂L (k L : Type) [CommRing k] [Field L] [Algebra k L] :
    TrivSqZeroExt L (L × L) →ₗ[k] L where
  toFun p := p.snd.2
  map_add' a b := by rw [TrivSqZeroExt.snd_add, Prod.snd_add]
  map_smul' r p := by
    dsimp only [RingHom.id_apply]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k L (TrivSqZeroExt L (L × L))]
    change ((TrivSqZeroExt.inl (algebraMap k L r) : TrivSqZeroExt L (L × L)) * p).snd.2 = _
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
    simp [Algebra.smul_def]

def scaleD (k L : Type) [CommRing k] [Field L] [Algebra k L] (c : L) :
    DualNumber L →ₐ[k] DualNumber L :=
  tszeMap k (c • LinearMap.id (R := L) (M := L))

lemma proj_decomp {k L V₀ : Type} [CommRing k] [Field L] [Algebra k L] [AddCommGroup V₀]
    [Module k V₀] (z : TrivSqZeroExt L (L × L) ⊗[k] V₀) :
    (proj₁D k L).toLinearMap.rTensor V₀ z =
      inlM k L V₀ ((fstP k L).toLinearMap.rTensor V₀ z) +
        inrM k L V₀ ((sndP₁L k L).rTensor V₀ z) ∧
    (proj₂D k L).toLinearMap.rTensor V₀ z =
      inlM k L V₀ ((fstP k L).toLinearMap.rTensor V₀ z) +
        inrM k L V₀ ((sndP₂L k L).rTensor V₀ z) ∧
    (projAddD k L).toLinearMap.rTensor V₀ z =
      inlM k L V₀ ((fstP k L).toLinearMap.rTensor V₀ z) +
        inrM k L V₀ ((sndP₁L k L).rTensor V₀ z + (sndP₂L k L).rTensor V₀ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul d v =>
    refine ⟨?_, ?_, ?_⟩
    · change (TrivSqZeroExt.inl d.fst + TrivSqZeroExt.inr d.snd.1) ⊗ₜ[k] v =
        TrivSqZeroExt.inl d.fst ⊗ₜ[k] v + TrivSqZeroExt.inr d.snd.1 ⊗ₜ[k] v
      rw [← TensorProduct.add_tmul]
    · change (TrivSqZeroExt.inl d.fst + TrivSqZeroExt.inr d.snd.2) ⊗ₜ[k] v =
        TrivSqZeroExt.inl d.fst ⊗ₜ[k] v + TrivSqZeroExt.inr d.snd.2 ⊗ₜ[k] v
      rw [← TensorProduct.add_tmul]
    · change (TrivSqZeroExt.inl d.fst + TrivSqZeroExt.inr (d.snd.1 + d.snd.2)) ⊗ₜ[k] v =
        TrivSqZeroExt.inl d.fst ⊗ₜ[k] v +
          (TrivSqZeroExt.inr d.snd.1 ⊗ₜ[k] v + TrivSqZeroExt.inr d.snd.2 ⊗ₜ[k] v)
      rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, TrivSqZeroExt.inr_add]
  | add x y hx hy =>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [map_add, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2] <;> abel

end Lib.HilbertModularForms.Geometry.DelignePappas
