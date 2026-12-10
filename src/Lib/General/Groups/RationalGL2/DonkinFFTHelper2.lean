module

public import Lib.General.Groups.RationalGL2.DonkinFFTHelper1
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 2 for `DonkinFFT`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace DonkinFFTHelper

universe u

lemma kernel_gl2Fixed_matrixCoordQuotDet (k : Type u) [Field k] (r m d' : ℕ) (hm : m ≤ r)
    (h : gl2Fixed k (matrixCoordDegObj k r (d' + 2)))
    (hker : (Submodule.Quotient.mk h.1 : matrixCoordQuotDetDegObj k r m (d' + 2)) = 0) :
    ∃ q : Fin m → gl2Fixed k (matrixCoordDegObj k r d'),
      degToPoly h.1 =
        ∑ j : Fin m, degToPoly (q j).1 * matDet k ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
  induction m generalizing h with
  | zero =>
    have hmem : h.1 ∈ detPrefixDegSubcomodule k r 0 (d' + 2) := (Submodule.Quotient.mk_eq_zero _).mp hker
    rw [detPrefixDegSubcomodule_zero_eq_bot] at hmem
    exact ⟨Fin.elim0, by simp [show degToPoly h.1 = 0 from congrArg Subtype.val hmem]⟩
  | succ m ih =>
    let _ := (detPrefixDegSubcomodule k r m (d' + 2)).instComoduleQuotient
    let _ := (detPrefixDegSubcomodule k r m d').instComoduleQuotient
    obtain ⟨f, hcomp, hS, hf⟩ := exists_shortExact_matrixCoordQuotDet k r m d' hm
    let S := ShortComplex.mk f (matrixCoordQuotDetStepProj k r m (d' + 2)) hcomp
    let qHom : matrixCoordDegObj k r (d' + 2) ⟶ matrixCoordQuotDetDegObj k r m (d' + 2) :=
      TauCeti.ComoduleCat.ofHom k (OGL2 k) (detPrefixDegSubcomodule k r m (d' + 2)).mkQ
    let xm : matrixCoordQuotDetDegObj k r m (d' + 2) := qHom h.1
    have hxm_fix : xm ∈ gl2Fixed k (matrixCoordQuotDetDegObj k r m (d' + 2)) := by
      have hmem := (qHom.fixedMap h).2; rwa [TauCeti.Comodule.Hom.fixedMap_apply] at hmem
    have hxm_ker : matrixCoordQuotDetStepProj k r m (d' + 2) xm = 0 := by
      change matrixCoordQuotDetStepProj k r m (d' + 2) (Submodule.Quotient.mk h.1) = 0
      rw [stepProj_mk]; exact hker
    obtain ⟨u, hu⟩ := (S.comoduleCat_exact_iff_function_exact.mp hS.exact xm).mp hxm_ker
    obtain ⟨p, hp⟩ := lift_gl2Fixed_matrixCoordQuotDet k r m d' (Nat.le_of_lt hm)
      ⟨u, (TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective f
        hS.comoduleCat_injective_f u).mp (hu.symm ▸ hxm_fix)⟩
    have hfp : Submodule.Quotient.mk (mulMatDetDegHom k ⟨m, hm⟩ d' p.1) = xm := by
      rw [← hf p.1, hp, hu]
    let h'val : matrixCoordDegObj k r (d' + 2) := h.1 - mulMatDetDegHom k ⟨m, hm⟩ d' p.1
    have hp_det_fix : mulMatDetDegHom k ⟨m, hm⟩ d' p.1 ∈
        gl2Fixed k (matrixCoordDegObj k r (d' + 2)) := by
      have hmem := ((mulMatDetDegHom k ⟨m, hm⟩ d').fixedMap p).2
      rwa [TauCeti.Comodule.Hom.fixedMap_apply] at hmem
    have h'_fix : h'val ∈ gl2Fixed k (matrixCoordDegObj k r (d' + 2)) :=
      (TauCeti.Comodule.mem_fixedSubcomodule).mpr (by
        rw [map_sub, (TauCeti.Comodule.mem_fixedSubcomodule).mp h.2,
          (TauCeti.Comodule.mem_fixedSubcomodule).mp hp_det_fix, TensorProduct.sub_tmul])
    have h'_ker : (Submodule.Quotient.mk h'val : matrixCoordQuotDetDegObj k r m (d' + 2)) = 0 := by
      change (detPrefixDegSubcomodule k r m (d' + 2)).mkQ h'val = 0
      rw [map_sub, sub_eq_zero]; exact hfp.symm
    obtain ⟨q, hq⟩ := ih (Nat.le_of_lt hm) ⟨h'val, h'_fix⟩ h'_ker
    have hsum : degToPoly h.1 = degToPoly h'val + degToPoly p.1 * matDet k ⟨m, hm⟩ := by
      have hsum_deg : h'val + mulMatDetDegHom k ⟨m, hm⟩ d' p.1 = h.1 :=
        sub_add_cancel h.1 (mulMatDetDegHom k ⟨m, hm⟩ d' p.1)
      have h2 : degToPoly (mulMatDetDegHom k ⟨m, hm⟩ d' p.1) =
          degToPoly p.1 * matDet k ⟨m, hm⟩ := by
        dsimp only [mulMatDetDegHom, degToPoly]; rfl
      have hcoe : degToPoly (h'val + mulMatDetDegHom k ⟨m, hm⟩ d' p.1) =
          degToPoly h'val + degToPoly (mulMatDetDegHom k ⟨m, hm⟩ d' p.1) := by
        change ((h'val + mulMatDetDegHom k ⟨m, hm⟩ d' p.1 : matrixCoordDegObj k r (d' + 2)).1 :
            matrixCoordRing k r) = _
        erw [Submodule.coe_add]
        rfl
      have ha : degToPoly h'val + degToPoly (mulMatDetDegHom k ⟨m, hm⟩ d' p.1) = degToPoly h.1 :=
        hcoe.symm.trans (congrArg degToPoly hsum_deg)
      rw [← ha, h2]
    refine ⟨Fin.snoc q p, ?_⟩
    rw [hsum, hq, Fin.sum_univ_castSucc]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.snoc_castSucc])
      (by simp [Fin.snoc_last])

/-- **Donkin 1992 FFT over any infinite field `k`** (arbitrary characteristic, incl. `char k = 2`):
`H⁰(GL₂_k, k[M₂ʳ]) = traceDetSubalgebra k r`. -/
theorem gl2Invariants_matrixCoordRing_field_eq_traceDet (k : Type u) [Field k] [Infinite k]
    (r : ℕ) (f : matrixCoordRing k r) :
    (f : matrixCoordObj k r) ∈ gl2Fixed k (matrixCoordObj k r) ↔ f ∈ traceDetSubalgebra k r := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ traceDetSubalgebra_le_fixed k k r hf⟩
  have hhom : ∀ d : ℕ, ∀ g : matrixCoordRing k r, g.IsHomogeneous d →
      (g : matrixCoordObj k r) ∈ gl2Fixed k (matrixCoordObj k r) → g ∈ traceDetSubalgebra k r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg_deg hg_fix
      have hact := gl2ActVecCovec_segreMultiAlgHom k r hg_fix
      have hpair := gl2_fft_vecCovec k r hact
      obtain ⟨g₀, hg₀_deg, hg₀_mem, hg₀_eq⟩ := segreMultiAlgHom_mem_pairing_lift k r d hg_deg hpair
      have hg₀_fix : (g₀ : matrixCoordObj k r) ∈ gl2Fixed k (matrixCoordObj k r) :=
        traceDetSubalgebra_le_fixed k k r hg₀_mem
      let h := g - g₀
      have hh_deg : h.IsHomogeneous d := hg_deg.sub hg₀_deg
      have hh_fix : (h : matrixCoordObj k r) ∈ gl2Fixed k (matrixCoordObj k r) := by
        rw [mem_gl2Fixed_matrixCoordExtObj_iff] at hg_fix hg₀_fix ⊢
        rw [map_sub, hg_fix, hg₀_fix]
        exact (TensorProduct.sub_tmul (g : matrixCoordObj k r) (g₀ : matrixCoordObj k r) 1).symm
      have hh_ker : h ∈ RingHom.ker (segreMultiAlgHom k r).toRingHom := by
        rw [RingHom.mem_ker]; change segreMultiAlgHom k r (g - g₀) = 0
        rw [map_sub, hg₀_eq, sub_self]
      rw [ker_segreMultiAlgHom_eq_detIdeal] at hh_ker
      let hDeg : matrixCoordDegObj k r d := ⟨h, hh_deg⟩
      let inclDeg := TauCeti.Subcomodule.subtype (matrixCoordDegSubcomodule k k r d)
      have hDeg_fix : hDeg ∈ gl2Fixed k (matrixCoordDegObj k r d) :=
        (TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective inclDeg (fun a b hab ↦ by
          dsimp only [inclDeg] at hab
          rw [TauCeti.Subcomodule.subtype_apply, TauCeti.Subcomodule.subtype_apply] at hab
          exact Subtype.ext hab) hDeg).mp (by
            erw [TauCeti.Subcomodule.subtype_apply]
            exact hh_fix)
      have hmem_sub : hDeg ∈ detPrefixDegSubcomodule k r r d :=
        (mem_detPrefixDegSubcomodule_iff k r r d hDeg).mpr hh_ker
      have hh_mem : h ∈ traceDetSubalgebra k r := by
        cases d with
        | zero =>
          have h0 : h = 0 := congrArg Subtype.val (show hDeg = 0 from hmem_sub)
          rw [h0]; exact (traceDetSubalgebra k r).zero_mem
        | succ d₁ =>
          cases d₁ with
          | zero =>
            have h0 : h = 0 := congrArg Subtype.val (show hDeg = 0 from hmem_sub)
            rw [h0]; exact (traceDetSubalgebra k r).zero_mem
          | succ d' =>
            have hker_q : (Submodule.Quotient.mk hDeg : matrixCoordQuotDetDegObj k r r (d' + 2)) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr hmem_sub
            obtain ⟨q, hq⟩ := kernel_gl2Fixed_matrixCoordQuotDet k r r d' le_rfl ⟨hDeg, hDeg_fix⟩ hker_q
            change h = _ at hq
            rw [hq]
            refine (traceDetSubalgebra k r).sum_mem fun j _ ↦
              (traceDetSubalgebra k r).mul_mem ?_ (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
            let inclDeg' := TauCeti.Subcomodule.subtype (matrixCoordDegSubcomodule k k r d')
            have hqj_fix : (degToPoly (q j).1 : matrixCoordObj k r) ∈ gl2Fixed k (matrixCoordObj k r) := by
              have hmem := (inclDeg'.fixedMap (q j)).2
              erw [TauCeti.Comodule.Hom.fixedMap_apply, TauCeti.Subcomodule.subtype_apply] at hmem
              exact hmem
            exact ih d' (by omega) (degToPoly (q j).1) ((q j).1.2) hqj_fix
      have hg_eq : g = g₀ + h := by ring
      rw [hg_eq]
      exact (traceDetSubalgebra k r).add_mem hg₀_mem hh_mem
  rw [← MvPolynomial.sum_homogeneousComponent f]
  refine (traceDetSubalgebra k r).sum_mem fun d _ ↦
    hhom d (MvPolynomial.homogeneousComponent d f)
      (MvPolynomial.homogeneousComponent_isHomogeneous d f)
      (homogeneousComponent_mem_gl2Fixed k k hf d)

lemma matTrWord_isHomogeneous (R : Type u) [CommRing R] {r : ℕ} (w : List (Fin r)) :
    (matTrWord R w).IsHomogeneous w.length := by
  have hprod : ∀ l : List (Fin r), ∀ a b : Fin 2,
      ((l.map (coordMat R)).prod a b).IsHomogeneous l.length := by
    intro l
    induction l with
    | nil =>
      intro a b
      simp only [List.map_nil, List.prod_nil, List.length_nil, Matrix.one_apply]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ 0
    | cons i t ih =>
      intro a b
      simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_apply, Fin.sum_univ_two]
      have h0 := (MvPolynomial.isHomogeneous_X R (i, a, 0)).mul (ih 0 b)
      have h1 := (MvPolynomial.isHomogeneous_X R (i, a, 1)).mul (ih 1 b)
      rw [add_comm 1 t.length] at h0 h1
      exact h0.add h1
  simpa [matTrWord, Matrix.trace_fin_two] using (hprod w 0 0).add (hprod w 1 1)

lemma homogeneousComponent_mem_traceDetSubalgebra {r : ℕ} {q : matrixCoordRing ℤ r}
    (hq : q ∈ traceDetSubalgebra ℤ r) (d : ℕ) :
    MvPolynomial.homogeneousComponent d q ∈ traceDetSubalgebra ℤ r := by
  let G : Subalgebra ℤ (matrixCoordRing ℤ r) :=
    { carrier := { x | ∀ n, MvPolynomial.homogeneousComponent n x ∈ traceDetSubalgebra ℤ r }
      mul_mem' := fun {a b} ha hb n ↦ by
        have hab : a * b = ∑ e ∈ Finset.range (a.totalDegree + 1),
            ∑ f ∈ Finset.range (b.totalDegree + 1),
              MvPolynomial.homogeneousComponent e a * MvPolynomial.homogeneousComponent f b := by
          have ha' := (MvPolynomial.sum_homogeneousComponent a).symm
          have hb' := (MvPolynomial.sum_homogeneousComponent b).symm
          conv_lhs => rw [ha', hb', Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ Finset.mul_sum _ _ _
        rw [hab, map_sum]
        refine (traceDetSubalgebra ℤ r).sum_mem fun e _ ↦ ?_
        rw [map_sum]
        refine (traceDetSubalgebra ℤ r).sum_mem fun f _ ↦ ?_
        have hdeg : MvPolynomial.homogeneousComponent e a * MvPolynomial.homogeneousComponent f b ∈
            MvPolynomial.homogeneousSubmodule (Fin r × Fin 2 × Fin 2) ℤ (e + f) :=
          (MvPolynomial.homogeneousComponent_isHomogeneous e a).mul
            (MvPolynomial.homogeneousComponent_isHomogeneous f b)
        rw [MvPolynomial.homogeneousComponent_of_mem hdeg]
        split_ifs
        · exact (traceDetSubalgebra ℤ r).mul_mem (ha e) (hb f)
        · exact (traceDetSubalgebra ℤ r).zero_mem
      one_mem' := fun n ↦ by
        rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one _ ℤ)]
        split_ifs
        · exact (traceDetSubalgebra ℤ r).one_mem
        · exact (traceDetSubalgebra ℤ r).zero_mem
      add_mem' := fun {a b} ha hb n ↦ by
        rw [map_add]; exact (traceDetSubalgebra ℤ r).add_mem (ha n) (hb n)
      zero_mem' := fun n ↦ by rw [map_zero]; exact (traceDetSubalgebra ℤ r).zero_mem
      algebraMap_mem' := fun z n ↦ by
        rw [MvPolynomial.algebraMap_eq,
          MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ z)]
        split_ifs
        · exact (traceDetSubalgebra ℤ r).algebraMap_mem z
        · exact (traceDetSubalgebra ℤ r).zero_mem }
  refine (Algebra.adjoin_le (A := matrixCoordRing ℤ r) (S := G) ?_) hq d
  rintro x (⟨i, rfl⟩ | ⟨w, rfl⟩) n
  · rw [MvPolynomial.homogeneousComponent_of_mem (matDet_isHomogeneous ℤ i)]
    split_ifs
    · exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
    · exact (traceDetSubalgebra ℤ r).zero_mem
  · rw [MvPolynomial.homogeneousComponent_of_mem (matTrWord_isHomogeneous ℤ w)]
    split_ifs
    · exact Algebra.subset_adjoin (Or.inr ⟨w, rfl⟩)
    · exact (traceDetSubalgebra ℤ r).zero_mem

noncomputable def matrixCoordRingBaseChangeEquiv (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (r : ℕ) :
    (S ⊗[R] matrixCoordRing R r) ≃ₐ[S] matrixCoordRing S r :=
  let fwd : (S ⊗[R] matrixCoordRing R r) →ₐ[S] matrixCoordRing S r :=
    Algebra.TensorProduct.lift (Algebra.ofId S _)
      ((MvPolynomial.mapAlgHom (Algebra.ofId R S)).restrictScalars R) (fun _ _ ↦ Commute.all _ _)
  let bwd : matrixCoordRing S r →ₐ[S] (S ⊗[R] matrixCoordRing R r) :=
    MvPolynomial.aeval fun x ↦ 1 ⊗ₜ[R] MvPolynomial.X x
  have hfwd : ∀ (s : S) (p : matrixCoordRing R r),
      fwd (s ⊗ₜ[R] p) = MvPolynomial.C s * MvPolynomial.map (algebraMap R S) p := fun s p ↦ by
    dsimp [fwd]
  AlgEquiv.ofAlgHom fwd bwd
    (MvPolynomial.algHom_ext fun x ↦ by
      change fwd (bwd (MvPolynomial.X x)) = MvPolynomial.X x
      simp [bwd, hfwd])
    (Algebra.TensorProduct.ext
      (AlgHom.ext fun s ↦ by
        change bwd (fwd (s ⊗ₜ[R] 1)) = s ⊗ₜ[R] 1
        rw [hfwd]; simp [bwd, Algebra.TensorProduct.algebraMap_apply])
      (MvPolynomial.algHom_ext fun x ↦ by
        change bwd (fwd (1 ⊗ₜ[R] MvPolynomial.X x)) = 1 ⊗ₜ[R] MvPolynomial.X x
        rw [hfwd]; simp [bwd]))

lemma matrixCoordRingBaseChangeEquiv_tmul (R S : Type) [CommRing R] [CommRing S]
    [Algebra R S] (r : ℕ) (s : S) (p : matrixCoordRing R r) :
    matrixCoordRingBaseChangeEquiv R S r (s ⊗ₜ[R] p) =
      MvPolynomial.C s * MvPolynomial.map (algebraMap R S) p := by
  dsimp [matrixCoordRingBaseChangeEquiv]
  erw [AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul]
  rfl

lemma degObj_mem_gl2Fixed_iff (R : Type u) [CommRing R] {r d : ℕ}
    (p : matrixCoordDegObj R r d) :
    p ∈ gl2Fixed R (matrixCoordDegObj R r d) ↔
      (p.1 : matrixCoordObj R r) ∈ gl2Fixed R (matrixCoordObj R r) := by
  let incl := TauCeti.Subcomodule.subtype (matrixCoordDegSubcomodule R R r d)
  have hiff := TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective incl (fun a b hab ↦ by
    dsimp only [incl] at hab
    rw [TauCeti.Subcomodule.subtype_apply, TauCeti.Subcomodule.subtype_apply] at hab
    exact Subtype.ext hab) p
  dsimp only [incl] at hiff
  erw [TauCeti.Subcomodule.subtype_apply] at hiff
  exact hiff.symm

lemma gl2BaseChange_coact_tmul {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (V : GL2Mod R) (c : S) (p : V) :
    TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := gl2BaseChange S V) (c ⊗ₜ[R] p) =
      (TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) S).hom.hom.toLinearMap)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R S V (OGL2 R))
          (c ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) p)) := by
  let _ : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] V) :=
    TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := V) S
  have h1 : TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := gl2BaseChange S V) (c ⊗ₜ[R] p) =
      (TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) S).hom.hom.toLinearMap)
        (TauCeti.Comodule.coact (R := S) (C := S ⊗[R] OGL2 R) (M := S ⊗[R] V) (c ⊗ₜ[R] p)) := by
    change TauCeti.Comodule.corestrictCoact (M := S ⊗[R] V)
        (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom (c ⊗ₜ[R] p) = _
    rw [TauCeti.Comodule.corestrictCoact_apply]
  rw [h1, TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul]

end DonkinFFTHelper

end RationalGL2
