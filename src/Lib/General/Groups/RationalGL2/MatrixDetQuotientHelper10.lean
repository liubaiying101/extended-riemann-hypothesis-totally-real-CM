module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper1
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper9
import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper3
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Helper part 10 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

/-- Every intermediate determinant quotient `Q_{m, d}` has a good filtration over any field `k`. -/
theorem hasGoodFiltration_matrixCoordQuotDet (r m d : ℕ) :
    HasGoodFiltration k (matrixCoordQuotDetDegObj k r m d) := by
  induction r generalizing m d with
  | zero =>
    let _ := (detPrefixDegSubcomodule k 0 m d).instComoduleQuotient
    cases d with
    | zero =>
      let f0 : trivialGL2 k →ₗ[k] matrixCoordDegObj k 0 0 :=
        { toFun := fun c ↦
            let c' : k := c
            ⟨(algebraMap k (matrixCoordRing k 0) c' : matrixCoordExtObj k k 0),
              (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (by
                rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.isHomogeneous_C _ _)⟩
          map_add' := fun a b ↦ Subtype.ext (map_add (algebraMap k (matrixCoordRing k 0)) (a : k) (b : k))
          map_smul' := fun r a ↦ Subtype.ext (by
            let a' : k := a
            change algebraMap k (matrixCoordRing k 0) (r * a') = r • algebraMap k (matrixCoordRing k 0) a'
            rw [map_mul, Algebra.smul_def]) }
      let φ : trivialGL2 k ⟶ matrixCoordQuotDetDegObj k 0 m 0 :=
        { toLinearMap := (detPrefixDegSubcomodule k 0 m 0).mkQ.toLinearMap.comp f0
          map_coact := LinearMap.ext fun c ↦ by
            let c' : k := c
            let sub0 : matrixCoordDegObj k 0 0 →ₗ[k] matrixCoordExtObj k k 0 :=
              SMulMemClass.subtype (matrixCoordDegSubcomodule k k 0 0)
            have hf0 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k 0 0) (f0 c) =
                f0.rTensor (OGL2 k) (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) c) := by
              apply Module.Flat.rTensor_preserves_injective_linearMap sub0 Subtype.val_injective
              have hsub0 : sub0.rTensor (OGL2 k)
                  (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k 0 0) (f0 c)) =
                  matrixCoordCoactAlgHom k k 0 (algebraMap k (matrixCoordRing k 0) c') := by
                erw [TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
              rw [hsub0, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
                Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', LinearMap.rTensor_def]
              have htriv : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) c =
                  (c : trivialGL2 k) ⊗ₜ[k] (1 : OGL2 k) := by
                erw [TauCeti.Comodule.trivial_coact_apply]
              have hmap : TensorProduct.map sub0 (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)
                  (f0.rTensor (OGL2 k) ((c : trivialGL2 k) ⊗ₜ[k] (1 : OGL2 k))) =
                  ((sub0 (f0 c) : matrixCoordRing k 0) ⊗ₜ[k] (1 : OGL2 k)) := by
                have h1 : f0.rTensor (OGL2 k) ((c : trivialGL2 k) ⊗ₜ[k] (1 : OGL2 k)) =
                    (f0 c) ⊗ₜ[k] (1 : OGL2 k) := by
                  rw [LinearMap.rTensor_tmul]
                have h2 : TensorProduct.map sub0 (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)
                    ((f0 c) ⊗ₜ[k] (1 : OGL2 k)) =
                    ((sub0 (f0 c) : matrixCoordRing k 0) ⊗ₜ[k] (1 : OGL2 k)) := by
                  rw [TensorProduct.map_tmul, LinearMap.id_apply]
                rw [h1]; exact h2
              have hLHS : c' • ((1 : matrixCoordRing k 0) ⊗ₜ[k] (1 : OGL2 k)) =
                  (c' • (1 : matrixCoordRing k 0)) ⊗ₜ[k] (1 : OGL2 k) :=
                TensorProduct.smul_tmul' c' 1 1
              have hval0 : c' • (1 : matrixCoordRing k 0) = (sub0 (f0 c) : matrixCoordRing k 0) :=
                (Algebra.algebraMap_eq_smul_one c').symm
              erw [htriv, hmap, hLHS, hval0]
              rfl
            change ((detPrefixDegSubcomodule k 0 m 0).mkQ.toLinearMap.comp f0).rTensor (OGL2 k)
                (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) c) =
              TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordQuotDetDegObj k 0 m 0)
                ((detPrefixDegSubcomodule k 0 m 0).mkQ (f0 c))
            rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← hf0]
            erw [← (detPrefixDegSubcomodule k 0 m 0).mkQ.map_coact_apply]
            rfl }
      have hbij : Function.Bijective φ := by
        refine ⟨fun a b hab ↦ ?_, fun z ↦ ?_⟩
        · let d' : k := a - b
          have hab' : (detPrefixDegSubcomodule k 0 m 0).mkQ (f0 a) =
              (detPrefixDegSubcomodule k 0 m 0).mkQ (f0 b) := hab
          change (Submodule.Quotient.mk (f0 a) : _ ⧸ (detPrefixDegSubcomodule k 0 m 0).toSubmodule) =
            Submodule.Quotient.mk (f0 b) at hab'
          rw [Submodule.Quotient.eq] at hab'
          have hab_sub : f0 (a - b) ∈ detPrefixDegSubcomodule k 0 m 0 := by
            rw [map_sub]; exact hab'
          have hab'' : algebraMap k (matrixCoordRing k 0) d' ∈ detPrefixIdeal k 0 m :=
            (mem_detPrefixDegSubcomodule_iff k 0 m 0 (f0 (a - b))).mp hab_sub
          rw [detPrefixIdeal] at hab''
          have h0 : {p : matrixCoordRing k 0 | ∃ i : Fin 0, i.1 < m ∧ p = matDet k i} = ∅ := by
            ext q; simp
          rw [h0, Ideal.span_empty, Ideal.mem_bot] at hab''
          have heval := congrArg MvPolynomial.constantCoeff hab''
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C, map_zero] at heval
          exact sub_eq_zero.mp (show a - b = 0 from heval)
        · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          let p0 : matrixCoordRing k 0 := p.1
          have hp0 : p0 = MvPolynomial.C (p0.coeff 0) := by
            ext s
            have hs0 : s = 0 := by ext ⟨i, _, _⟩; exact Fin.elim0 i
            subst hs0; simp
          refine ⟨(p0.coeff 0 : trivialGL2 k), ?_⟩
          have hfp : f0 (p0.coeff 0) = p := by
            apply Subtype.ext
            have h1 : (f0 (p0.coeff 0)).1 = algebraMap k (matrixCoordRing k 0) (p0.coeff 0) := rfl
            rw [h1, MvPolynomial.algebraMap_eq, ← hp0]
          change (detPrefixDegSubcomodule k 0 m 0).mkQ (f0 (p0.coeff 0)) = Submodule.Quotient.mk p
          rw [hfp]; rfl
      obtain ⟨e_triv⟩ := nabla_zero_iso_trivial k
      exact HasGoodFiltration.nabla 0 0 le_rfl
        ((isoOfBijectiveHom k φ hbij).symm ≪≫ e_triv.symm)
    | succ d' =>
      have hzero : ∀ p : matrixCoordDegObj k 0 (d' + 1), p = 0 := fun p ↦ Subtype.ext (by
        let p0 : matrixCoordRing k 0 := p.1
        change p0 = 0
        ext s
        have hs0 : s = 0 := by ext ⟨i, _, _⟩; exact Fin.elim0 i
        subst hs0
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_contra hc
        have hdeg := (MvPolynomial.mem_homogeneousSubmodule (d' + 1) p0).mp p.2 hc
        simp [Finsupp.weight_apply] at hdeg)
      have hq0 : ∀ z : matrixCoordQuotDetDegObj k 0 m (d' + 1), z = 0 := fun z ↦ by
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [hzero p]; rfl
      exact HasGoodFiltration.zero
        ⟨fun X ↦ ⟨{ default := 0, uniq := fun f ↦ by ext x; simp [hq0 x] }⟩,
         fun X ↦ ⟨{ default := 0, uniq := fun f ↦ by ext x; rw [hq0 (f x)]; rfl }⟩⟩
  | succ r ih =>
    exact hasGoodFiltration_matrixCoordQuotDet_succ k r m d ih

theorem ker_segreMultiAlgHom_eq_detIdeal (r : ℕ) :
    RingHom.ker (segreMultiAlgHom k r).toRingHom = detPrefixIdeal k r r :=
  ker_segreMultiAlgHom_eq_detIdeal_aux k r

/-- `GL₂`-invariant elements of `k[M₂ʳ]` map under `segreMultiAlgHom` to `GL₂(k)`-invariants in
`k[Vʳ × (V∨)ʳ]`. -/
theorem gl2ActVecCovec_segreMultiAlgHom (r : ℕ) {f : matrixCoordRing k r}
    (hf : (f : matrixCoordObj k r) ∈
      TauCeti.Comodule.fixedSubcomodule k (OGL2 k) (matrixCoordObj k r))
    (g : Matrix.GeneralLinearGroup (Fin 2) k) :
    gl2ActVecCovec k g (segreMultiAlgHom k r f) = segreMultiAlgHom k r f := by
  let ev : OGL2 k →ₐ[k] k := (TauCeti.GeneralLinear.generalLinearToPoint (R := k) 2 g).ofConv
  let actM : matrixCoordRing k r →ₐ[k] matrixCoordRing k r :=
    (Algebra.TensorProduct.lift (AlgHom.id k (matrixCoordRing k r))
      ((Algebra.ofId k (matrixCoordRing k r)).comp ev)
      (fun _ _ ↦ Commute.all _ _)).comp (matrixCoordCoactAlgHom k k r)
  have hact_f : actM f = f := by
    have hco : matrixCoordCoactAlgHom k k r f = f ⊗ₜ[k] (1 : OGL2 k) :=
      (TauCeti.Comodule.mem_fixedSubcomodule (M := matrixCoordObj k r)).mp hf
    dsimp only [actM]
    rw [AlgHom.comp_apply, hco]
    erw [Algebra.TensorProduct.lift_tmul]
    rw [AlgHom.id_apply, map_one, mul_one]
  have hcomm : (gl2ActVecCovec k g).comp (segreMultiAlgHom k r) =
      (segreMultiAlgHom k r).comp actM := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, a, b⟩
    have hev₁ (p : Fin 2) : ev (matEntry k p a) = g.1 p a := by
      rw [matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
      exact TauCeti.GeneralLinear.generalLinearToPoint_apply (R := k) 2 g p a
    have hev₂ (q : Fin 2) : ev (HopfAlgebra.antipode k (matEntry k b q)) = (g⁻¹).1 b q := by
      have h := TauCeti.GeneralLinear.coe_inv_pointsMulEquiv_apply (R := k) (n := 2)
        (TauCeti.GeneralLinear.generalLinearToPoint (R := k) 2 g) b q
      rw [TauCeti.GeneralLinear.pointsMulEquiv_apply,
        TauCeti.GeneralLinear.pointToGeneralLinear_generalLinearToPoint] at h
      rw [matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
      exact h.symm
    rw [AlgHom.comp_apply, AlgHom.comp_apply, segreMultiAlgHom, MvPolynomial.aeval_X,
      map_mul, gl2ActVecCovec, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    dsimp only [actM]
    rw [AlgHom.comp_apply, matrixCoordCoactAlgHom_X]
    simp_rw [map_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    erw [Algebra.TensorProduct.lift_tmul]
    rw [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
    simp_rw [map_mul, AlgHom.commutes]
    rw [hev₁, hev₂, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    ring
  calc
    gl2ActVecCovec k g (segreMultiAlgHom k r f)
        = ((gl2ActVecCovec k g).comp (segreMultiAlgHom k r)) f := rfl
    _ = ((segreMultiAlgHom k r).comp actM) f := AlgHom.congr_fun hcomm f
    _ = segreMultiAlgHom k r f := by rw [AlgHom.comp_apply, hact_f]

noncomputable def innerPairings {r : ℕ} : Fin r → List (Fin r) → List (Fin r × Fin r)
  | _, [] => []
  | i, j :: t => (j, i) :: innerPairings j t

noncomputable def wordCycleEdges {r : ℕ} (i : Fin r) (t : List (Fin r)) : List (Fin r × Fin r) :=
  (i, (i :: t).getLast (List.cons_ne_nil i t)) :: innerPairings i t

lemma wordCycleEdges_length {r : ℕ} (i : Fin r) (t : List (Fin r)) :
    (wordCycleEdges i t).length = (i :: t).length := by
  dsimp [wordCycleEdges]
  induction t generalizing i with
  | nil => simp [innerPairings]
  | cons j t ih => simp [innerPairings, ih]

lemma segre_prod_coordMat {r : ℕ} (i : Fin r) (t : List (Fin r)) :
    ∃ last : Fin r, last = (i :: t).getLast (List.cons_ne_nil i t) ∧
      ∀ a b : Fin 2,
        (((i :: t).map fun j ↦ (coordMat k j).map (segreMultiAlgHom k r)).prod) a b =
          MvPolynomial.X (Sum.inl (i, a)) *
            ((innerPairings i t).map fun e ↦ vecCovecPairing k e.1 e.2).prod *
            MvPolynomial.X (Sum.inr (last, b)) := by
  induction t generalizing i with
  | nil =>
    refine ⟨i, rfl, fun a b ↦ ?_⟩
    simp [coordMat, segreMultiAlgHom, innerPairings]
  | cons j t ih =>
    obtain ⟨last, hlast, hrec⟩ := ih j
    refine ⟨last, by simpa using hlast, fun a b ↦ ?_⟩
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 := hrec 0 b
    have h1 := hrec 1 b
    simp only [List.map_cons, List.prod_cons] at h0 h1 ⊢
    rw [h0, h1]
    simp only [Matrix.map_apply, coordMat, Matrix.of_apply, segreMultiAlgHom, MvPolynomial.aeval_X,
      innerPairings, List.map_cons, List.prod_cons, vecCovecPairing]
    ring

lemma segreMultiAlgHom_matTrWord {r : ℕ} (i : Fin r) (t : List (Fin r)) :
    segreMultiAlgHom k r (matTrWord k (i :: t)) =
      ((wordCycleEdges i t).map fun e ↦ vecCovecPairing k e.1 e.2).prod := by
  obtain ⟨last, hlast, hmat⟩ := segre_prod_coordMat k i t
  have htr : segreMultiAlgHom k r (matTrWord k (i :: t)) =
      Matrix.trace (((i :: t).map fun j ↦ (coordMat k j).map (segreMultiAlgHom k r)).prod) := by
    have hmap : ((i :: t).map (coordMat k)).prod.map (segreMultiAlgHom k r) =
        ((i :: t).map fun j ↦ (coordMat k j).map (segreMultiAlgHom k r)).prod := by
      have hring : ((i :: t).map (coordMat k)).prod.map (segreMultiAlgHom k r).toRingHom =
          ((i :: t).map fun j ↦ (coordMat k j).map (segreMultiAlgHom k r).toRingHom).prod := by
        rw [← RingHom.mapMatrix_apply, map_list_prod]
        simp [List.map_map, Function.comp_def]
      exact hring
    rw [matTrWord, Matrix.trace, Matrix.trace, map_sum]
    simp only [Matrix.diag_apply]
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (vecCovecRing k r) ↦ M 0 0) hmap
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (vecCovecRing k r) ↦ M 1 1) hmap
    simp only [Matrix.map_apply] at h0 h1
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  rw [htr, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply]
  rw [hmat 0 0, hmat 1 1, wordCycleEdges, List.map_cons, List.prod_cons, vecCovecPairing, ← hlast]
  ring

lemma matTrWord_isHomogeneous {r : ℕ} (w : List (Fin r)) (hw : w ≠ []) :
    (matTrWord k w).IsHomogeneous w.length := by
  have hmat : ∀ (l : List (Fin r)) (hl : l ≠ []) (a b : Fin 2),
      ((l.map (coordMat k)).prod a b).IsHomogeneous l.length := by
    intro l
    induction l with
    | nil => intro hl; exact absurd rfl hl
    | cons i t ih =>
      intro _ a b
      cases t with
      | nil =>
        simpa [coordMat] using MvPolynomial.isHomogeneous_X k (i, a, b)
      | cons j t' =>
        rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
        have h0 := ih (List.cons_ne_nil j t') 0 b
        have h1 := ih (List.cons_ne_nil j t') 1 b
        have hL0 := (MvPolynomial.isHomogeneous_X k (i, a, (0 : Fin 2))).mul h0
        have hL1 := (MvPolynomial.isHomogeneous_X k (i, a, (1 : Fin 2))).mul h1
        rw [show 1 + (j :: t').length = (i :: j :: t').length by simp; omega] at hL0 hL1
        exact hL0.add hL1
  rw [matTrWord, Matrix.trace, Fin.sum_univ_two]
  exact (hmat w hw 0 0).add (hmat w hw 1 1)

def pathEdges {r : ℕ} : Fin r → List (Fin r) → List (Fin r × Fin r)
  | _, [] => []
  | a, b :: t => (a, b) :: pathEdges b t

lemma multiset_coe_cons {α : Type*} (x : α) (l : List α) :
    ((x :: l : List α) : Multiset α) = {x} + ↑l :=
  (Multiset.singleton_add x ↑l).symm

lemma pathEdges_append_cons {r : ℕ} (a x : Fin r) (pre suf : List (Fin r)) :
    (pathEdges a (pre ++ x :: suf) : Multiset (Fin r × Fin r)) =
      ↑(pathEdges a pre) + {(pre.getLastD a, x)} + ↑(pathEdges x suf) := by
  induction pre generalizing a with
  | nil =>
    rw [List.nil_append, pathEdges, pathEdges]
    rw [multiset_coe_cons]
    simp
  | cons y pre' ih =>
    simp only [List.cons_append, pathEdges, List.getLastD_cons]
    rw [multiset_coe_cons, ih y, multiset_coe_cons]
    abel

lemma pathEdges_append_singleton {r : ℕ} (a x : Fin r) (l : List (Fin r)) :
    (pathEdges a (l ++ [x]) : Multiset (Fin r × Fin r)) =
      ↑(pathEdges a l) + {(l.getLastD a, x)} := by
  simpa [pathEdges] using pathEdges_append_cons a x l []

lemma innerPairings_append_singleton {r : ℕ} (a x : Fin r) (u : List (Fin r)) :
    innerPairings a (u ++ [x]) =
      innerPairings a u ++ [(x, (a :: u).getLast (List.cons_ne_nil a u))] := by
  induction u generalizing a with
  | nil => simp [innerPairings]
  | cons y u ih =>
    simp only [List.cons_append, innerPairings, ih y]
    rfl

lemma wordCycleEdges_reverse {r : ℕ} (a : Fin r) (l : List (Fin r)) :
    (wordCycleEdges a l.reverse : Multiset (Fin r × Fin r)) =
      ↑(pathEdges a l) + {(l.getLastD a, a)} := by
  have hgen : ∀ (b : Fin r) (u : List (Fin r)),
      (innerPairings a u.reverse : Multiset (Fin r × Fin r)) + {(b, u.headD a)} =
        ↑(pathEdges b u) + {(u.getLastD b, a)} := by
    intro b u
    induction u generalizing b with
    | nil => simp [innerPairings, pathEdges]
    | cons c t ih =>
      rw [List.reverse_cons, innerPairings_append_singleton]
      have hlast : (a :: t.reverse).getLast (List.cons_ne_nil a t.reverse) = t.headD a := by
        cases t with
        | nil => simp
        | cons d t' => simp
      rw [hlast]
      simp only [List.headD_cons, List.getLastD_cons, pathEdges]
      rw [multiset_coe_cons]
      have hih := ih c
      calc
        ↑(innerPairings a t.reverse) + ↑[(c, t.headD a)] + ({(b, c)} : Multiset _)
            = ↑(innerPairings a t.reverse) + ({(c, t.headD a)} : Multiset _) + {(b, c)} := rfl
        _ = ↑(pathEdges c t) + {(t.getLastD c, a)} + {(b, c)} := by rw [hih]
        _ = {(b, c)} + ↑(pathEdges c t) + {(t.getLastD c, a)} := by abel
  cases l with
  | nil => simp [wordCycleEdges, innerPairings, pathEdges]
  | cons b t =>
    have hlast : (a :: (b :: t).reverse).getLast (List.cons_ne_nil a (b :: t).reverse) = b := by
      rw [List.reverse_cons]
      simp
    rw [wordCycleEdges, hlast, multiset_coe_cons, add_comm]
    change (innerPairings a (b :: t).reverse : Multiset (Fin r × Fin r)) +
        {(a, (b :: t).headD a)} =
      ↑(pathEdges a (b :: t)) + {((b :: t).getLastD a, a)}
    exact hgen a (b :: t)

end

end MatrixDetQuotientHelper

end RationalGL2
