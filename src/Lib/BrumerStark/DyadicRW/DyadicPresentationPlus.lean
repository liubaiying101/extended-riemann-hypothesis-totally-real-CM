module

public import Lib.BrumerStark.DyadicRW.ConeCompare
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.RitterWeiss.GlobalPlaceLattice
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `Y_{H, S_∞} ≃ (ℤ[G]^+)^{S_∞}` for CM `H / F` (DKSW Prop. 4.13(2), BS2 Prop. 2.6)

`infPlacesModule_equiv_pi_plus`: for CM `H` over totally real `F`, the permutation lattice on the
infinite places of `H` is `(ℤ[G] / (1 - c))^{S_∞}`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

section QuadraticPresentation

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

lemma dyp_cmConjAut_ne_one : cmConjAut F H ≠ 1 := by
  intro h
  obtain ⟨φ⟩ : Nonempty (H →+* ℂ) := inferInstance
  have hreal : (InfinitePlace.mk φ).IsReal := by
    rw [InfinitePlace.isReal_mk_iff]
    ext x
    have h1 := NumberField.IsCMField.complexEmbedding_complexConj H φ x
    change φ (cmConjAut F H x) = (starRingEnd ℂ) (φ x) at h1
    rw [h, AlgEquiv.one_apply] at h1
    exact h1.symm
  exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex _)) hreal

private lemma smul_infPlace_eq_self_iff (w : InfinitePlace H) (g : GalG F H) :
    g • w = w ↔ g = 1 ∨ g = cmConjAut F H := by
  constructor
  · intro h
    have hmk : InfinitePlace.mk (w.embedding.comp g⁻¹.toRingHom) = InfinitePlace.mk w.embedding := by
      ext x
      change ‖w.embedding (g⁻¹ x)‖ = ‖w.embedding x‖
      rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      change w (g.symm x) = w x
      rw [← InfinitePlace.smul_apply, h]
    rcases InfinitePlace.mk_eq_iff.mp hmk with h1 | h1
    · exact Or.inl <| inv_eq_one.mp <| AlgEquiv.ext fun x ↦
        w.embedding.injective (RingHom.congr_fun h1 x)
    · right
      have hg : g⁻¹ = cmConjAut F H := AlgEquiv.ext fun x ↦ w.embedding.injective <| by
        have h1x : (starRingEnd ℂ) (w.embedding (g⁻¹ x)) = w.embedding x := RingHom.congr_fun h1 x
        have h2x := congrArg (starRingEnd ℂ) h1x
        rw [RingHomCompTriple.comp_apply, RingHom.id_apply] at h2x
        exact h2x.trans (NumberField.IsCMField.complexEmbedding_complexConj H w.embedding x).symm
      rw [inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F H)] at hg
      exact hg
  · rintro (rfl | rfl)
    · exact one_smul _ _
    · ext x
      change w ((cmConjAut F H).symm x) = w x
      have hinv : (cmConjAut F H).symm = cmConjAut F H :=
        inv_eq_of_mul_eq_one_right (cmConjAut_mul_self F H)
      rw [hinv, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, cmConjAut_apply]
      change ‖w.embedding (NumberField.IsCMField.complexConj H x)‖ = ‖w.embedding x‖
      rw [NumberField.IsCMField.complexEmbedding_complexConj, Complex.norm_conj]

private lemma single_smul_asModule_basis {G X : Type*} [Group G] [MulAction G X] (g : G) (p : X) :
    let e := (Representation.ofMulAction ℤ G X).asModuleEquiv
    MonoidAlgebra.single g (1 : ℤ) • e.symm (MonoidAlgebra.single p (1 : ℤ)) =
      e.symm (MonoidAlgebra.single (g • p) (1 : ℤ)) := by
  intro e
  apply e.injective
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
    LinearMap.smul_apply, one_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    Representation.ofMulAction_single]

/-- For a CM extension `H / F` of a totally real field `F`, the infinite-place permutation lattice
`Y_{H, S_∞}` is isomorphic as a `ℤ[G]`-module to `∏_{v ∈ S_∞(F)} ℤ[G] / (1 - c)`. -/
theorem infPlacesModule_equiv_pi_plus :
    Nonempty
      (infPlacesModule F H ≃ₗ[MonoidAlgebra ℤ (GalG F H)]
        (InfinitePlace F →
          MonoidAlgebra ℤ (GalG F H) ⧸
            Ideal.span {MonoidAlgebra.single (1 : GalG F H) (1 : ℤ) -
              MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)})) := by
  classical
  let G := GalG F H; let R := MonoidAlgebra ℤ G; let c := cmConjAut F H
  let I : Ideal R := Ideal.span {MonoidAlgebra.single (1 : G) (1 : ℤ) - MonoidAlgebra.single c (1 : ℤ)}
  let eRep := (Representation.ofMulAction ℤ G (PlacesAbove F H Finset.univ ∅)).asModuleEquiv
  let cEquiv : MonoidAlgebra ℤ (PlacesAbove F H Finset.univ ∅) ≃ₗ[ℤ]
      (PlacesAbove F H Finset.univ ∅ →₀ ℤ) := MonoidAlgebra.coeffLinearEquiv ℤ
  let b (p : PlacesAbove F H Finset.univ ∅) : infPlacesModule F H :=
    eRep.symm (MonoidAlgebra.single p 1)
  have hsmul (g : G) (p : PlacesAbove F H Finset.univ ∅) :
      MonoidAlgebra.single g (1 : ℤ) • b p = b (g • p) := single_smul_asModule_basis g p
  have hI_single (g₁ g₂ : G) (w : InfinitePlace H) (h : g₁ • w = g₂ • w) :
      Ideal.Quotient.mk I (MonoidAlgebra.single g₁ 1) =
        Ideal.Quotient.mk I (MonoidAlgebra.single g₂ 1) := by
    have hstab : (g₂⁻¹ * g₁) • w = w := by rw [mul_smul, h, inv_smul_smul]
    rcases (smul_infPlace_eq_self_iff F H w (g₂⁻¹ * g₁)).mp hstab with h1 | hc
    · rw [eq_of_inv_mul_eq_one h1]
    · have hg : g₁ = g₂ * c := by rw [← show g₂⁻¹ * g₁ = c from hc, mul_inv_cancel_left]
      have hmkc : Ideal.Quotient.mk I (MonoidAlgebra.single c (1 : ℤ)) = 1 := by
        have h1 : (1 : R ⧸ I) = Ideal.Quotient.mk I 1 := rfl
        rw [← sub_eq_zero, h1, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
          ← neg_mem_iff, neg_sub, MonoidAlgebra.one_def]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [hg, show (1 : ℤ) = 1 * 1 from rfl, ← MonoidAlgebra.single_mul_single, map_mul, hmkc,
        mul_one]
      rfl
  let wInf (v : InfinitePlace F) : InfPlaceOver F H v :=
    ⟨(NumberField.InfinitePlace.comap_surjective (K := H) v).choose,
      (NumberField.InfinitePlace.comap_surjective (K := H) v).choose_spec⟩
  let gOf (w : InfinitePlace H) : G :=
    (MulAction.exists_smul_eq G (wInf (w.comap (algebraMap F H))) ⟨w, rfl⟩).choose
  have hgOf (w : InfinitePlace H) : gOf w • (wInf (w.comap (algebraMap F H))).1 = w :=
    congrArg Subtype.val
      (MulAction.exists_smul_eq G (wInf (w.comap (algebraMap F H))) ⟨w, rfl⟩).choose_spec
  have hp_empty (w : HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
      ((∅ : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F)))) : False := by
    have h := w.2; rw [HeightOneSpectrum.mem_primesAbove_iff] at h; simp at h
  let fPlace (p : PlacesAbove F H Finset.univ ∅) : InfinitePlace F → R ⧸ I :=
    match p with
    | .inl w => Pi.single (w.1.comap (algebraMap F H))
        (Ideal.Quotient.mk I (MonoidAlgebra.single (gOf w.1) 1))
    | .inr w => False.elim (hp_empty w)
  let toFunAdd (x : infPlacesModule F H) : InfinitePlace F → R ⧸ I :=
    Finsupp.sum (cEquiv (eRep x)) fun p a ↦ a • fPlace p
  have htoFun_add (x y : infPlacesModule F H) : toFunAdd (x + y) = toFunAdd x + toFunAdd y := by
    dsimp [toFunAdd]
    rw [eRep.map_add, cEquiv.map_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)]
  have htoFun_neg (u : infPlacesModule F H) : toFunAdd (-u) = -toFunAdd u :=
    eq_neg_of_add_eq_zero_left (by rw [← htoFun_add, neg_add_cancel]; simp [toFunAdd])
  have htoFun_zsmul (k : ℤ) (m : infPlacesModule F H) : toFunAdd (k • m) = k • toFunAdd m := by
    induction k using Int.induction_on with
    | zero => simp [toFunAdd]
    | succ n hn => rw [add_zsmul, one_zsmul, htoFun_add, hn, add_zsmul, one_zsmul]
    | pred n hn => rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, htoFun_add, htoFun_neg, hn,
        add_zsmul, neg_one_zsmul]
  have htoFun_b (p : PlacesAbove F H Finset.univ ∅) : toFunAdd (b p) = fPlace p := by
    dsimp [toFunAdd, b]
    rw [eRep.apply_symm_apply]
    change Finsupp.sum (Finsupp.single p (1 : ℤ)) (fun p a ↦ a • fPlace p) = fPlace p
    rw [Finsupp.sum_single_index (zero_zsmul _), one_zsmul]
  have htoFun_single (g : G) (p : PlacesAbove F H Finset.univ ∅) :
      toFunAdd (MonoidAlgebra.single g (1 : ℤ) • b p) =
        MonoidAlgebra.single g (1 : ℤ) • toFunAdd (b p) := by
    rw [hsmul, htoFun_b, htoFun_b]
    rcases p with w | w
    · dsimp [fPlace]
      have hcom : (g • w).1.comap (algebraMap F H) = w.1.comap (algebraMap F H) := by
        ext y; change (g • w.1) (algebraMap F H y) = w.1 (algebraMap F H y)
        rw [InfinitePlace.smul_apply, AlgEquiv.commutes]
      have hact : gOf (g • w).1 • (wInf (w.1.comap (algebraMap F H))).1 =
          (g * gOf w.1) • (wInf (w.1.comap (algebraMap F H))).1 := by
        rw [mul_smul, hgOf w.1]; have := hgOf (g • w).1; rwa [hcom] at this
      have hpi : MonoidAlgebra.single g (1 : ℤ) •
          Pi.single (M := fun _ : InfinitePlace F ↦ R ⧸ I) (w.1.comap (algebraMap F H))
            (Ideal.Quotient.mk I (MonoidAlgebra.single (gOf w.1) 1)) =
          Pi.single (M := fun _ : InfinitePlace F ↦ R ⧸ I) (w.1.comap (algebraMap F H))
            (Ideal.Quotient.mk I (MonoidAlgebra.single (g * gOf w.1) 1)) := by
        ext v; by_cases hv : v = w.1.comap (algebraMap F H)
        · subst hv; simp only [Pi.smul_apply, Pi.single_eq_same]
          rw [Algebra.smul_def, ← Ideal.Quotient.algebraMap_eq, ← map_mul,
            MonoidAlgebra.single_mul_single, mul_one]
        · simp [hv]
      rw [hcom, hpi]
      exact congrArg (Pi.single (M := fun _ : InfinitePlace F ↦ R ⧸ I) (w.1.comap (algebraMap F H)))
        (hI_single (gOf (g • w).1) (g * gOf w.1) _ hact)
    · exact False.elim (hp_empty w)
  have htoFun_smul (r : R) (x : infPlacesModule F H) : toFunAdd (r • x) = r • toFunAdd x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp [toFunAdd]
    | add a b ha hb => simp only [add_smul, htoFun_add, ha, hb]
    | single g c0 =>
      have hr : MonoidAlgebra.single g c0 = c0 • MonoidAlgebra.single g (1 : ℤ) := by ext; simp
      rw [hr, smul_assoc, smul_assoc, htoFun_zsmul]
      change _ = c0 • (MonoidAlgebra.single g (1 : ℤ) • toFunAdd x)
      congr 1
      rw [← eRep.symm_apply_apply x]
      generalize eRep x = y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp [toFunAdd]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, smul_add, htoFun_add, hy₁, hy₂]
      | single p d =>
        have hy : eRep.symm (MonoidAlgebra.single p d) = d • b p := by
          apply eRep.injective
          change MonoidAlgebra.single p d = (eRep.toAddMonoidHom) (d • b p)
          rw [map_zsmul]
          change MonoidAlgebra.single p d = d • eRep (eRep.symm (MonoidAlgebra.single p 1))
          rw [eRep.apply_symm_apply]; ext q; simp
        rw [hy, smul_comm (MonoidAlgebra.single g (1 : ℤ)) d (b p), htoFun_zsmul,
          htoFun_zsmul, smul_comm (MonoidAlgebra.single g (1 : ℤ)) d (toFunAdd (b p)),
          htoFun_single]
  let toFun : infPlacesModule F H →ₗ[R] (InfinitePlace F → R ⧸ I) :=
    { toFun := toFunAdd
      map_add' := htoFun_add
      map_smul' := htoFun_smul }
  let e_v (v : InfinitePlace F) : infPlacesModule F H :=
    b (.inl ⟨(wInf v).1, Finset.mem_univ _⟩)
  have hI_v (v : InfinitePlace F) :
      I ≤ LinearMap.ker (LinearMap.toSpanSingleton R (infPlacesModule F H) (e_v v)) := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      sub_smul, ← MonoidAlgebra.one_def, one_smul]
    have hc : (MonoidAlgebra.single c (1 : ℤ)) • e_v v = e_v v := by
      dsimp only [e_v]; rw [hsmul]
      change b (.inl (c • ⟨(wInf v).1, Finset.mem_univ _⟩)) = b (.inl ⟨(wInf v).1, Finset.mem_univ _⟩)
      congr 2; apply Subtype.ext
      exact (smul_infPlace_eq_self_iff F H (wInf v).1 c).mpr (Or.inr rfl)
    rw [hc, sub_self]
  let comp_v (v : InfinitePlace F) : (R ⧸ I) →ₗ[R] infPlacesModule F H :=
    Submodule.liftQ I (LinearMap.toSpanSingleton R (infPlacesModule F H) (e_v v)) (hI_v v)
  let invFun : (InfinitePlace F → R ⧸ I) →ₗ[R] infPlacesModule F H :=
    ∑ v : InfinitePlace F, comp_v v ∘ₗ LinearMap.proj v
  have hinv_single (v : InfinitePlace F) (q : R ⧸ I) : invFun (Pi.single v q) = comp_v v q := by
    simp only [invFun, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.coe_proj, Function.eval]
    rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by rw [Pi.single_eq_of_ne hv', map_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm), Pi.single_eq_same]
  refine ⟨LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun x ↦ ?_)⟩
  · have hy : y = ∑ v : InfinitePlace F, Pi.single v (y v) := by
      ext v'; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I (y v)
    rw [← hr]
    have hsm : Pi.single (M := fun _ : InfinitePlace F ↦ R ⧸ I) v (Submodule.Quotient.mk r) =
        r • Pi.single (M := fun _ : InfinitePlace F ↦ R ⧸ I) v (1 : R ⧸ I) := by
      ext v'; by_cases hv' : v' = v
      · subst hv'; simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      · simp [hv']
    rw [LinearMap.comp_apply, LinearMap.id_apply, hsm, invFun.map_smul, toFun.map_smul]; congr 1
    rw [hinv_single]
    have h1 : comp_v v (1 : R ⧸ I) = e_v v := by
      change Submodule.liftQ I _ (hI_v v) (Submodule.Quotient.mk (1 : R)) = e_v v
      rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
    rw [h1]
    change toFunAdd (b (.inl ⟨(wInf v).1, Finset.mem_univ _⟩)) =
      Pi.single (M := fun _ : InfinitePlace F ↦ R ⧸ I) v 1
    rw [htoFun_b]; dsimp [fPlace]; rw [(wInf v).2]
    have hact : gOf (wInf v).1 • (wInf v).1 = (1 : G) • (wInf v).1 := by
      rw [one_smul]
      have h0 := hgOf (wInf v).1
      rwa [(wInf v).2] at h0
    exact congrArg (Pi.single (M := fun _ : InfinitePlace F ↦ R ⧸ I) v)
      (hI_single (gOf (wInf v).1) 1 (wInf v).1 hact)
  · rw [← eRep.symm_apply_apply x]
    generalize eRep x = y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | single p d =>
      have hyd : eRep.symm (MonoidAlgebra.single p d) = d • b p := by
        apply eRep.injective
        change MonoidAlgebra.single p d = (eRep.toAddMonoidHom) (d • b p)
        rw [map_zsmul]
        change MonoidAlgebra.single p d = d • eRep (eRep.symm (MonoidAlgebra.single p 1))
        rw [eRep.apply_symm_apply]; ext q; simp
      rw [hyd]
      change invFun (toFunAdd (d • b p)) = d • b p
      rw [htoFun_zsmul]
      change (invFun.toAddMonoidHom) (d • toFunAdd (b p)) = d • b p
      rw [map_zsmul]; congr 1; rw [htoFun_b]
      rcases p with w | w
      · dsimp [fPlace]
        rw [hinv_single]
        change Submodule.liftQ I (LinearMap.toSpanSingleton R _ _) (hI_v _)
          (Submodule.Quotient.mk (MonoidAlgebra.single (gOf w.1) (1 : ℤ))) = b (.inl w)
        rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, hsmul]
        change b (.inl ⟨gOf w.1 • (wInf _).1, _⟩) = b (.inl w)
        congr 2; exact Subtype.ext (hgOf w.1)
      · exact False.elim (hp_empty w)

end QuadraticPresentation

end Lib.BrumerStark.DyadicRW
