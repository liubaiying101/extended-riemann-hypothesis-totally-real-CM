module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper11
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper12
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section GenericBasisToolsCont

def tensorPowBBasis {R : Type} [CommRing R] {M : RationalGL2.BMod R}
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (bM : Module.Basis κ R M) : ∀ k : ℕ, Module.Basis (Fin k → κ) R (tensorPowB R M k)
  | 0 => Module.Basis.singleton (Fin 0 → κ) R
  | k + 1 => (bM.tensorProduct (tensorPowBBasis bM k)).reindex (Fin.consEquiv (fun _ ↦ κ))

lemma tensorPowBBasis_zero {R : Type} [CommRing R] {M : RationalGL2.BMod R}
    {κ : Type} [Fintype κ] [DecidableEq κ] (bM : Module.Basis κ R M) (f : Fin 0 → κ) :
    tensorPowBBasis bM 0 f = (1 : R) := by
  exact Module.Basis.singleton_apply (Fin 0 → κ) R f

lemma tensorPowBBasis_succ {R : Type} [CommRing R] {M : RationalGL2.BMod R}
    {κ : Type} [Fintype κ] [DecidableEq κ] (bM : Module.Basis κ R M) (k : ℕ) (f : Fin (k + 1) → κ) :
    tensorPowBBasis bM (k + 1) f =
      (bM (f 0) ⊗ₜ[R] tensorPowBBasis bM k (Fin.tail f) : tensorPowB R M (k + 1)) := by
  change ((bM.tensorProduct (tensorPowBBasis bM k)).reindex (Fin.consEquiv (fun _ ↦ κ))) f = _
  rw [Module.Basis.reindex_apply, Module.Basis.tensorProduct_apply]
  rfl

lemma coactB_tensorPowBBasis {R : Type} [CommRing R] {M : RationalGL2.BMod R}
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (bM : Module.Basis κ R M) (c : κ → κ → RationalGL2.OB R)
    (hc : ∀ a : κ, coactB M (bM a) = ∑ b : κ, bTmul (bM b) (c a b)) :
    ∀ (k : ℕ) (f : Fin k → κ),
      coactB (tensorPowB R M k) (tensorPowBBasis bM k f) =
        ∑ g : Fin k → κ, bTmul (tensorPowBBasis bM k g) (∏ i : Fin k, c (f i) (g i))
  | 0, f => by
    rw [tensorPowBBasis_zero]
    have htriv : coactB (RationalGL2.trivialB R) (1 : R) =
        bTmul (M := RationalGL2.trivialB R) (1 : R) (1 : RationalGL2.OB R) :=
      TauCeti.Comodule.trivial_coact_apply (1 : R)
    change coactB (RationalGL2.trivialB R) (1 : R) =
      ∑ g : Fin 0 → κ, bTmul (M := RationalGL2.trivialB R) (tensorPowBBasis bM 0 g)
        (∏ i : Fin 0, c (f i) (g i))
    rw [htriv, Finset.sum_eq_single f]
    · rw [tensorPowBBasis_zero, Fin.prod_univ_zero]
    · intro g _ hne; exact (hne (Subsingleton.elim g f)).elim
    · intro h; exact (h (Finset.mem_univ f)).elim
  | k + 1, f => by
    rw [tensorPowBBasis_succ]
    have hL : coactB (RationalGL2.tensorB R M (tensorPowB R M k))
        (bM (f 0) ⊗ₜ[R] tensorPowBBasis bM k (Fin.tail f)) =
        ∑ p : κ × (Fin k → κ),
          bTmul (M := RationalGL2.tensorB R M (tensorPowB R M k))
            (bM p.1 ⊗ₜ[R] tensorPowBBasis bM k p.2)
            (c (f 0) p.1 * ∏ i : Fin k, c (Fin.tail f i) (p.2 i)) := by
      rw [coactB_tensorB_tmul, hc (f 0), coactB_tensorPowBBasis bM c hc k (Fin.tail f)]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun g _ ↦
        tensorCombineB_tmul _ _ _ _
    refine hL.trans (Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ κ)) _ _ fun p ↦ ?_)
    have h0 : Fin.consEquiv (fun _ ↦ κ) p 0 = p.1 := rfl
    have ht : Fin.tail (Fin.consEquiv (fun _ ↦ κ) p) = p.2 := funext fun _ ↦ rfl
    rw [tensorPowBBasis_succ, h0, ht, Fin.prod_univ_succ]
    rfl

def tensorPowBAdIso : ∀ q : ℕ,
    tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) q ≅
      (RationalGL2.resB ℤ).obj (adTensorPow ℤ q)
  | 0 => (resBTrivialIso ℤ).symm
  | q + 1 =>
    (tensorBMapIso ℤ (Iso.refl _) (tensorPowBAdIso q)).trans
      (resBTensorIso ℤ (RationalGL2.adObj ℤ) (adTensorPow ℤ q)).symm

end GenericBasisToolsCont

section ExteriorDistinctBasis

def prodLexEquiv (R : Type) [CommRing R] (ι κ : Type) [Fintype ι] [Fintype κ] :
    (Lex (ι × κ) → R) ≃ₗ[R] (ι → κ → R) where
  toFun f i c := f (toLex (i, c))
  invFun g p := g (ofLex p).1 (ofLex p).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def prodLexBasis (R : Type) [CommRing R] (ι κ : Type) [Fintype ι] [Fintype κ] :
    Module.Basis (Lex (ι × κ)) R (ι → κ → R) :=
  (Pi.basisFun R (Lex (ι × κ))).map (prodLexEquiv R ι κ)

lemma prodLexBasis_apply (R : Type) [CommRing R] {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (i : ι) (c : κ) :
    prodLexBasis R ι κ (toLex (i, c)) = Pi.single i (Pi.single c (1 : R)) := by
  ext i' c'
  rw [prodLexBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (Pi.single (M := fun _ : Lex (ι × κ) ↦ R) (toLex (i, c)) (1 : R)) (toLex (i', c')) =
    (Pi.single (M := fun _ : ι ↦ κ → R) i (Pi.single c (1 : R))) i' c'
  by_cases hi : i' = i
  · subst hi; by_cases hc : c' = c <;> simp [hc]
  · simp [hi]

def distinctPairSet {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {k : ℕ}
    (p : Set.powersetCard ι k × (Fin k → κ)) : Set.powersetCard (Lex (ι × κ)) k :=
  let emb : Fin k ↪o Lex (ι × κ) :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ toLex (p.1.1.orderEmbOfFin p.1.2 i, p.2 i))
      (fun _ _ hab ↦ Prod.Lex.left _ _ ((p.1.1.orderEmbOfFin p.1.2).strictMono hab))
  Set.powersetCard.ofFinEmbEquiv emb

lemma distinctPairSet_injective {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {k : ℕ} :
    Function.Injective (distinctPairSet (ι := ι) (κ := κ) (k := k)) := by
  intro p q h
  have hemb : OrderEmbedding.ofStrictMono
      (fun i ↦ toLex (p.1.1.orderEmbOfFin p.1.2 i, p.2 i))
      (fun _ _ hab ↦ Prod.Lex.left _ _ ((p.1.1.orderEmbOfFin p.1.2).strictMono hab)) =
    OrderEmbedding.ofStrictMono
      (fun i ↦ toLex (q.1.1.orderEmbOfFin q.1.2 i, q.2 i))
      (fun _ _ hab ↦ Prod.Lex.left _ _ ((q.1.1.orderEmbOfFin q.1.2).strictMono hab)) :=
    Set.powersetCard.ofFinEmbEquiv.injective h
  have hpt : ∀ i : Fin k, p.1.1.orderEmbOfFin p.1.2 i = q.1.1.orderEmbOfFin q.1.2 i ∧
      p.2 i = q.2 i := fun i ↦ by
    have hi : toLex (p.1.1.orderEmbOfFin p.1.2 i, p.2 i) =
        toLex (q.1.1.orderEmbOfFin q.1.2 i, q.2 i) :=
      congrFun (congrArg DFunLike.coe hemb) i
    exact Prod.mk.inj (toLex.injective hi)
  refine Prod.ext (Subtype.ext ?_) (funext fun i ↦ (hpt i).2)
  ext x
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin p.1.1 p.1.2,
    ← Finset.mem_coe, ← Finset.range_orderEmbOfFin q.1.1 q.1.2]
  simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hpt i).1 ▸ hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hpt i).1.symm ▸ hi⟩⟩

lemma exteriorPower_prodLex_distinctPairSet (R : Type) [CommRing R]
    {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] {k : ℕ}
    (p : Set.powersetCard ι k × (Fin k → κ)) :
    (prodLexBasis R ι κ).exteriorPower k (distinctPairSet p) =
      exteriorPower.ιMulti R k
        (fun i ↦ Pi.single (p.1.1.orderEmbOfFin p.1.2 i) (Pi.single (p.2 i) (1 : R))) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  congr 1
  funext i
  simp only [Function.comp_apply, distinctPairSet, Equiv.symm_apply_apply]
  exact prodLexBasis_apply R _ _

def exteriorPowerDistinctBasis (R : Type) [CommRing R]
    (ι κ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (k : ℕ) :
    Module.Basis (Set.powersetCard ι k × (Fin k → κ)) R
      (Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι (κ → R) k) := by
  let v : Set.powersetCard ι k × (Fin k → κ) →
      Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι (κ → R) k := fun p ↦
    ⟨exteriorPower.ιMulti R k
      (fun i ↦ Pi.single (p.1.1.orderEmbOfFin p.1.2 i) (Pi.single (p.2 i) (1 : R))),
      Submodule.subset_span ⟨(p.1.1.orderEmbOfFin p.1.2).toEmbedding,
        fun i ↦ Pi.single (p.2 i) (1 : R), rfl⟩⟩
  have hli : LinearIndependent R v := by
    let _instLO : LinearOrder κ :=
      LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
    have hcomp : ((Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι (κ → R) k).subtype ∘ v) =
        ((prodLexBasis R ι κ).exteriorPower k) ∘ distinctPairSet := by
      funext p
      rw [Function.comp_apply, Function.comp_apply, exteriorPower_prodLex_distinctPairSet]
      change exteriorPower.ιMulti R k _ = exteriorPower.ιMulti R k _
      congr 1; funext i; ext j c
      by_cases hj : j = p.1.1.orderEmbOfFin p.1.2 i
      · subst hj; by_cases hc : c = p.2 i <;> simp [hc]
      · simp [hj]
    have hli' : LinearIndependent R
        ((Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι (κ → R) k).subtype ∘ v) := by
      rw [hcomp]
      exact ((prodLexBasis R ι κ).exteriorPower k).linearIndependent.comp _ distinctPairSet_injective
    exact LinearIndependent.of_comp _ hli'
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro ⟨x, hx⟩ _
    have hmem : x ∈ Submodule.span R
        ((Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι (κ → R) k).subtype '' Set.range v) := by
      refine Submodule.span_induction
        (p := fun x _ ↦ x ∈ Submodule.span R
          ((Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι (κ → R) k).subtype '' Set.range v))
        (fun y hy ↦ ?_) (Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 ↦ Submodule.smul_mem _ c h1) hx
      rcases hy with ⟨σ, w, rfl⟩
      let Ufin : Finset ι := Finset.univ.image σ
      have hUcard : Ufin.card = k := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_fin]
      let U : Set.powersetCard ι k := ⟨Ufin, hUcard⟩
      let eσ : Fin k ≃ Ufin :=
        Equiv.ofBijective (fun i ↦ ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_univ i)⟩)
          ⟨fun i j h ↦ σ.injective (congrArg Subtype.val h),
           fun ⟨y, hy⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hy; ⟨i, Subtype.ext hi⟩⟩
      let π : Equiv.Perm (Fin k) := (Ufin.orderIsoOfFin hUcard).toEquiv.trans eσ.symm
      have hπ : ∀ i : Fin k, σ (π i) = U.1.orderEmbOfFin U.2 i := fun i ↦ by
        have h1 : eσ (π i) = Ufin.orderIsoOfFin hUcard i := eσ.apply_symm_apply _
        exact congrArg Subtype.val h1
      have hperm : exteriorPower.ιMulti R k (fun p ↦ Pi.single (M := fun _ : ι ↦ κ → R) (σ p) (w p)) =
          (Equiv.Perm.sign π : ℤ) • exteriorPower.ιMulti R k
            (fun i ↦ Pi.single (M := fun _ : ι ↦ κ → R) (Ufin.orderEmbOfFin hUcard i) (w (π i))) := by
        have h1 := (exteriorPower.ιMulti R k).map_perm
          (fun p ↦ Pi.single (M := fun _ : ι ↦ κ → R) (σ p) (w p)) π
        have h2 : (fun p ↦ Pi.single (M := fun _ : ι ↦ κ → R) (σ p) (w p)) ∘ π =
            fun i ↦ Pi.single (M := fun _ : ι ↦ κ → R) (Ufin.orderEmbOfFin hUcard i) (w (π i)) := by
          funext i; rw [Function.comp_apply, hπ i]
        rw [h2, Units.smul_def] at h1
        have hsign : (Equiv.Perm.sign π : ℤ) • ((Equiv.Perm.sign π : ℤ) •
            exteriorPower.ιMulti R k (fun p ↦ Pi.single (M := fun _ : ι ↦ κ → R) (σ p) (w p))) =
            exteriorPower.ιMulti R k (fun p ↦ Pi.single (M := fun _ : ι ↦ κ → R) (σ p) (w p)) := by
          rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
        rw [← hsign, ← h1]
      rw [hperm]
      refine Submodule.smul_mem _ _ ?_
      have hw_sum : (fun i : Fin k ↦
            Pi.single (M := fun _ : ι ↦ κ → R) (Ufin.orderEmbOfFin hUcard i) (w (π i))) =
          fun i ↦ ∑ c : κ, w (π i) c •
            Pi.single (M := fun _ : ι ↦ κ → R) (Ufin.orderEmbOfFin hUcard i) (Pi.single c (1 : R)) := by
        funext i; ext j d
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hj : j = Ufin.orderEmbOfFin hUcard i
        · subst hj; simp [Pi.single_apply]
        · simp [hj]
      rw [hw_sum]
      change (exteriorPower.ιMulti R k).toMultilinearMap _ ∈ _
      rw [MultilinearMap.map_sum_finset]
      refine Submodule.sum_mem _ fun f _ ↦ ?_
      change exteriorPower.ιMulti R k _ ∈ _
      rw [(exteriorPower.ιMulti R k).map_smul_univ]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v (U, f), ⟨(U, f), rfl⟩, rfl⟩)
    rw [← Submodule.map_span] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hy_eq ▸ hy
  exact Module.Basis.mk hli hsp

lemma exteriorPowerDistinctBasis_apply (R : Type) [CommRing R]
    (ι κ : Type) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (k : ℕ)
    (p : Set.powersetCard ι k × (Fin k → κ)) :
    (exteriorPowerDistinctBasis R ι κ k p).1 =
      exteriorPower.ιMulti R k
        (fun i ↦ Pi.single (p.1.1.orderEmbOfFin p.1.2 i) (Pi.single (p.2 i) (1 : R))) := by
  simp [exteriorPowerDistinctBasis]

end ExteriorDistinctBasis

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
