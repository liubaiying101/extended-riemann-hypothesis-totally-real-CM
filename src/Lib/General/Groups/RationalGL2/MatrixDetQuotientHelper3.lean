module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.GL2Monoidal
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper1
public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper2
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Helper part 3 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma reduce_detPrefixIdeal {r : ℕ} (f : matrixCoordRing k r) :
    ∃ f' : matrixCoordRing k r,
      (∀ s ∈ f'.support, ∀ i : Fin r, s (i, 0, 0) = 0 ∨ s (i, 1, 1) = 0) ∧
      f - f' ∈ detPrefixIdeal k r r := by
  have hmon : ∀ (n : ℕ) (s : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (c : k),
      (∑ i : Fin r, s (i, 0, 0)) ≤ n →
      ∃ f' : matrixCoordRing k r,
        (∀ t ∈ f'.support, ∀ i : Fin r, t (i, 0, 0) = 0 ∨ t (i, 1, 1) = 0) ∧
        MvPolynomial.monomial s c - f' ∈ detPrefixIdeal k r r := by
    intro n
    induction n with
    | zero =>
      intro s c hn
      refine ⟨MvPolynomial.monomial s c, fun t ht i ↦ ?_, by simp⟩
      have hts : t = s := Finset.mem_singleton.mp (Finset.mem_of_subset MvPolynomial.support_monomial_subset ht)
      subst hts
      left
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hn)
    | succ n ih =>
      intro s c hn
      by_cases hred : ∀ i : Fin r, s (i, 0, 0) = 0 ∨ s (i, 1, 1) = 0
      · exact ⟨MvPolynomial.monomial s c, fun t ht i ↦
          (Finset.mem_singleton.mp (Finset.mem_of_subset MvPolynomial.support_monomial_subset ht)) ▸ hred i, by simp⟩
      · push Not at hred
        obtain ⟨i, hi0, hi1⟩ := hred
        let s₀ := s - Finsupp.single (i, 0, 0) 1 - Finsupp.single (i, 1, 1) 1
        let s' := s₀ + Finsupp.single (i, 0, 1) 1 + Finsupp.single (i, 1, 0) 1
        have hstep : MvPolynomial.monomial s c - MvPolynomial.monomial s' c ∈ detPrefixIdeal k r r := by
          have hs_eq : s = s₀ + (Finsupp.single (i, 0, 0) 1 + Finsupp.single (i, 1, 1) 1) := by
            ext v
            rcases eq_or_ne v (i, 0, 0) with rfl | h0
            · simp [s₀]; omega
            · rcases eq_or_ne v (i, 1, 1) with rfl | h1
              · simp [s₀]; omega
              · simp [s₀, h0, h1]
          have hs'_eq : s' = s₀ + (Finsupp.single (i, 0, 1) 1 + Finsupp.single (i, 1, 0) 1) := by
            simp [s', add_assoc]
          have hmul : MvPolynomial.monomial s c - MvPolynomial.monomial s' c =
              MvPolynomial.monomial s₀ c * matDet k i := by
            rw [matDet, coordMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.of_apply,
              Matrix.of_apply, Matrix.of_apply, mul_sub, MvPolynomial.X, MvPolynomial.X,
              MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial]
            simp only [mul_one, ← hs_eq, ← hs'_eq]
          rw [hmul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, i.2, rfl⟩)
        have hn' : (∑ j : Fin r, s' (j, 0, 0)) ≤ n := by
          have hsum_eq : (∑ j : Fin r, s' (j, 0, 0)) + 1 = ∑ j : Fin r, s (j, 0, 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (Finset.univ) (fun j ↦ s (j, 0, 0)) (Finset.mem_univ i)]
            have hi' : s' (i, 0, 0) + 1 = s (i, 0, 0) := by
              simp [s', s₀]; omega
            have hrest : ∀ j ∈ Finset.univ.erase i, s' (j, 0, 0) = s (j, 0, 0) := fun j hj ↦ by
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              simp [s', s₀, hne]
            rw [Finset.sum_congr rfl hrest]
            omega
          omega
        obtain ⟨f', hf'_supp, hf'_mem⟩ := ih s' c hn'
        refine ⟨f', hf'_supp, ?_⟩
        simpa [sub_add_sub_cancel] using Ideal.add_mem _ hstep hf'_mem
  rw [f.as_sum]
  induction f.support using Finset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    obtain ⟨f₁, hf₁, hm₁⟩ := hmon (∑ i : Fin r, s (i, 0, 0)) s (f.coeff s) le_rfl
    obtain ⟨f₂, hf₂, hm₂⟩ := ih
    refine ⟨f₁ + f₂, fun t ht i ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with ht₁ | ht₂
      · exact hf₁ t ht₁ i
      · exact hf₂ t ht₂ i
    · simpa [add_sub_add_comm] using Ideal.add_mem _ hm₁ hm₂

lemma ker_segreMultiAlgHom_eq_detIdeal_aux (r : ℕ) :
    RingHom.ker (segreMultiAlgHom k r).toRingHom = detPrefixIdeal k r r := by
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨f', hf'_red, hf'_mem⟩ := reduce_detPrefixIdeal k f
    have hf'0 : segreMultiAlgHom k r f' = 0 := by
      have hdiff : segreMultiAlgHom k r (f - f') = 0 := by
        have hsub : detPrefixIdeal k r r ≤ RingHom.ker (segreMultiAlgHom k r).toRingHom :=
          Ideal.span_le.mpr (by
            rintro _ ⟨i, _, rfl⟩
            simp [RingHom.mem_ker, matDet, coordMat, Matrix.det_fin_two, segreMultiAlgHom]
            ring)
        exact hsub hf'_mem
      rw [map_sub, show segreMultiAlgHom k r f = 0 from hf, zero_sub, neg_eq_zero] at hdiff
      exact hdiff
    have hf'_zero : f' = 0 := by
      ext s
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hcs
      have hs : s ∈ f'.support := MvPolynomial.mem_support_iff.mpr hcs
      have hc := congrArg (fun p : vecCovecRing k r ↦ p.coeff (segreExp s)) hf'0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      have heq : (segreMultiAlgHom k r f').coeff (segreExp s) = f'.coeff s := by
        conv_lhs => rw [f'.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single s]
        · simp [segreMultiAlgHom_monomial]
        · intro t ht hts
          rw [segreMultiAlgHom_monomial, MvPolynomial.coeff_monomial]
          split_ifs with hst
          · exfalso; apply hts
            ext ⟨i, a, b⟩
            have ha0 := congrArg (fun e ↦ e (Sum.inl (i, 0))) hst
            have ha1 := congrArg (fun e ↦ e (Sum.inl (i, 1))) hst
            have hb0 := congrArg (fun e ↦ e (Sum.inr (i, 0))) hst
            have hb1 := congrArg (fun e ↦ e (Sum.inr (i, 1))) hst
            simp only [segreExp_apply_inl, segreExp_apply_inr] at ha0 ha1 hb0 hb1
            have hrs := hf'_red s hs i
            have hrt := hf'_red t ht i
            fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> omega
          · rfl
        · intro hs'; exact absurd hs hs'
      exact hcs (heq ▸ hc)
    rw [hf'_zero, sub_zero] at hf'_mem
    exact hf'_mem
  · rintro _ ⟨i, _, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      matDet, coordMat, Matrix.det_fin_two, Matrix.of_apply, map_sub, map_mul,
      segreMultiAlgHom, MvPolynomial.aeval_X]
    ring

lemma hom_add_apply {A B : GL2Mod k} (f g : A ⟶ B) (x : A) :
    (f + g) x = f x + g x := rfl

lemma hom_sum_apply {A B : GL2Mod k} {α : Type*} (s : Finset α)
    (f : α → (A ⟶ B)) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hom_add_apply, ih]

lemma hasGoodFiltration_of_biproduct :
    ∀ (n : ℕ) {V : GL2Mod k} (F : Fin n → GL2Mod k)
      (_hF : ∀ i : Fin n, HasGoodFiltration k (F i))
      (ι : ∀ i : Fin n, F i ⟶ V) (π : ∀ i : Fin n, V ⟶ F i)
      (_hii : ∀ i : Fin n, ι i ≫ π i = 𝟙 (F i))
      (_hij : ∀ i j : Fin n, i ≠ j → ι i ≫ π j = 0)
      (_hsum : (∑ i : Fin n, π i ≫ ι i) = 𝟙 V),
      HasGoodFiltration k V := by
  intro n
  induction n with
  | zero =>
    intro V F _ ι π _ _ hsum
    have hid : 𝟙 V = 0 := by simpa using hsum.symm
    exact HasGoodFiltration.zero
      ⟨fun X ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.id_comp f, hid, Limits.zero_comp] }⟩,
       fun X ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.comp_id f, hid, Limits.comp_zero] }⟩⟩
  | succ n ih =>
    intro V F hF ι π hii hij hsum
    let K := TauCeti.Comodule.Hom.range (ι 0)
    let _ := K.instComoduleQuotient
    let Q : GL2Mod k := TauCeti.ComoduleCat.of k (OGL2 k) (V ⧸ K.toSubmodule)
    let q : V ⟶ Q := TauCeti.ComoduleCat.ofHom k (OGL2 k) K.mkQ
    have hq_mk (y : V) : q y = Submodule.Quotient.mk y := rfl
    have hcomp_zero : ι 0 ≫ q = 0 := by
      ext x
      change Submodule.Quotient.mk (ι 0 x) = (0 : V ⧸ K.toSubmodule)
      rw [Submodule.Quotient.mk_eq_zero]
      change ι 0 x ∈ K.toSubmodule
      rw [TauCeti.Comodule.Hom.range_toSubmodule]
      exact ⟨x, rfl⟩
    let S := ShortComplex.mk (ι 0) q hcomp_zero
    have hS : S.ShortExact := by
      refine TauCeti.ComoduleCat.shortComplex_shortExact S ?_ ?_ ?_
      · intro y
        refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · change Submodule.Quotient.mk y = (0 : V ⧸ K.toSubmodule) at hy
          rw [Submodule.Quotient.mk_eq_zero] at hy
          change y ∈ K.toSubmodule at hy
          rw [TauCeti.Comodule.Hom.range_toSubmodule] at hy
          exact hy
        · rw [← hx]
          exact congrArg (fun (φ : F 0 ⟶ Q) ↦ φ x) hcomp_zero
      · intro x₁ x₂ hx
        have h1 : (ι 0 ≫ π 0) x₁ = (ι 0 ≫ π 0) x₂ := congrArg (fun y ↦ π 0 y) hx
        have h1' : (ι 0 ≫ π 0) x₁ = (ι 0 ≫ π 0) x₂ := h1
        rw [hii 0] at h1'
        exact h1'
      · intro z
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        exact ⟨y, rfl⟩
    let ι' (j : Fin n) : F j.succ ⟶ Q := ι j.succ ≫ q
    let π' (j : Fin n) : Q ⟶ F j.succ :=
      TauCeti.ComoduleCat.ofHom k (OGL2 k)
        (K.liftQ (π j.succ) fun v hv ↦ by
          change v ∈ K.toSubmodule at hv
          rw [TauCeti.Comodule.Hom.range_toSubmodule] at hv
          obtain ⟨x, rfl⟩ := hv
          exact congrArg (fun (φ : F 0 ⟶ F j.succ) ↦ φ x) (hij 0 j.succ (Fin.succ_ne_zero j).symm))
    have hQ : HasGoodFiltration k Q := by
      refine ih (fun j ↦ F j.succ) (fun j ↦ hF j.succ) ι' π' ?_ ?_ ?_
      · intro j
        ext x
        have hlift : π' j (Submodule.Quotient.mk (ι j.succ x)) = π j.succ (ι j.succ x) :=
          TauCeti.Subcomodule.liftQ_apply K _ _ _
        change π' j (q (ι j.succ x)) = x
        rw [hq_mk, hlift]
        exact congrArg (fun (φ : F j.succ ⟶ F j.succ) ↦ φ x) (hii j.succ)
      · intro i j hne
        ext x
        have hlift : π' j (Submodule.Quotient.mk (ι i.succ x)) = π j.succ (ι i.succ x) :=
          TauCeti.Subcomodule.liftQ_apply K _ _ _
        change π' j (q (ι i.succ x)) = 0
        rw [hq_mk, hlift]
        exact congrArg (fun (φ : F i.succ ⟶ F j.succ) ↦ φ x)
          (hij i.succ j.succ (fun h ↦ hne (Fin.succ_inj.mp h)))
      · ext z
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [hom_sum_apply]
        have hlift (j : Fin n) : (π' j ≫ ι' j) (Submodule.Quotient.mk y) = q (ι j.succ (π j.succ y)) := by
          have h1 : π' j (Submodule.Quotient.mk y) = π j.succ y :=
            TauCeti.Subcomodule.liftQ_apply K _ _ y
          change q (ι j.succ (π' j (Submodule.Quotient.mk y))) = _
          rw [h1]
        simp_rw [hlift]
        have hsum_y : ι 0 (π 0 y) + ∑ j : Fin n, ι j.succ (π j.succ y) = y := by
          have hy := congrArg (fun (φ : V ⟶ V) ↦ φ y) hsum
          rw [hom_sum_apply, Fin.sum_univ_succ] at hy
          exact hy
        have hq0 : q (ι 0 (π 0 y)) = 0 := congrArg (fun (φ : F 0 ⟶ Q) ↦ φ (π 0 y)) hcomp_zero
        calc
          ∑ j : Fin n, q (ι j.succ (π j.succ y))
              = q (ι 0 (π 0 y)) + ∑ j : Fin n, q (ι j.succ (π j.succ y)) := by rw [hq0, zero_add]
          _ = q (ι 0 (π 0 y) + ∑ j : Fin n, ι j.succ (π j.succ y)) := by rw [← map_sum, ← map_add]
          _ = q y := by rw [hsum_y]
          _ = (𝟙 Q) (Submodule.Quotient.mk y) := rfl
    exact HasGoodFiltration.ext hS (hF 0) hQ (Iso.refl V)

noncomputable def detPowZeroIso : detPowModule k 0 ≅ trivialGL2 k :=
  let φ : detPowModule k 0 ⟶ trivialGL2 k :=
    { toLinearMap := LinearMap.id
      map_coact := LinearMap.ext fun c ↦ by
        change (LinearMap.id.rTensor (OGL2 k))
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := detPowModule k 0) c) =
          TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) c
        rw [LinearMap.rTensor_id_apply]
        erw [TauCeti.Comodule.groupLike_coact_apply] }
  isoOfBijectiveHom k φ ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩

noncomputable def symPowStdZeroIso : symPowStd k 0 ≅ trivialGL2 k := by
  let _ := stdComodule k
  let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
  let iS0 : symPowStd k 0 →ₗ[k] SymmetricAlgebra k (Std k) :=
    SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) 0)
  let fLin : trivialGL2 k →ₗ[k] symPowStd k 0 :=
    { toFun := fun c ↦
        let c' : k := c
        ⟨c' • (1 : SymmetricAlgebra k (Std k)),
          TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr
            (Submodule.smul_mem _ c' (SetLike.one_mem_graded _))⟩
      map_add' := fun a b ↦ Subtype.ext (by
        let a' : k := a; let b' : k := b
        exact add_smul a' b' (1 : SymmetricAlgebra k (Std k)))
      map_smul' := fun r a ↦ Subtype.ext (by
        let r' : k := r; let a' : k := a
        exact smul_assoc r' a' (1 : SymmetricAlgebra k (Std k))) }
  let φ : trivialGL2 k ⟶ symPowStd k 0 :=
    { toLinearMap := fLin
      map_coact := LinearMap.ext fun c ↦ by
        apply Module.Flat.rTensor_preserves_injective_linearMap iS0 Subtype.val_injective
        have hlhs : (TensorProduct.map iS0 (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            ((fLin.rTensor (OGL2 k)) (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) c)) =
            (iS0 (fLin c)) ⊗ₜ[k] (1 : OGL2 k) := by
          rw [LinearMap.rTensor_def]
          erw [TauCeti.Comodule.trivial_coact_apply]
        let fc : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) 0 := fLin c
        have hrhs : iS0.rTensor (OGL2 k) (TauCeti.Comodule.coact (R := k) (C := OGL2 k) fc) =
            TauCeti.Comodule.coact (R := k) (C := OGL2 k) (iS0 fc) := by
          erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]
          rfl
        erw [LinearMap.comp_apply, LinearMap.comp_apply]
        rw [LinearMap.rTensor_def] at hlhs hrhs ⊢
        change (TensorProduct.map iS0 LinearMap.id)
            ((TensorProduct.map fLin LinearMap.id)
              (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) c)) =
          (TensorProduct.map iS0 LinearMap.id) (TauCeti.Comodule.coact (R := k) (C := OGL2 k) fc)
        rw [hlhs, hrhs]
        let c' : k := c
        have hfc : iS0 fc = c' • (1 : SymmetricAlgebra k (Std k)) := rfl
        rw [hfc, map_smul]
        erw [TauCeti.Comodule.symmetricAlgebra_coact]
        rw [AlgHom.toLinearMap_apply, map_one, Algebra.TensorProduct.one_def, ← TensorProduct.smul_tmul'] }
  refine (isoOfBijectiveHom k φ ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩).symm
  · let a' : k := a
    let b' : k := b
    let eS := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin 2))
    have ha_val : iS0 (φ a) = a' • (1 : SymmetricAlgebra k (Std k)) := rfl
    have hb_val : iS0 (φ b) = b' • (1 : SymmetricAlgebra k (Std k)) := rfl
    have h1 : eS (a' • (1 : SymmetricAlgebra k (Std k))) =
        eS (b' • (1 : SymmetricAlgebra k (Std k))) := by
      rw [← ha_val, ← hb_val, hab]
    have h' : (MvPolynomial.C a' : MvPolynomial (Fin 2) k) = MvPolynomial.C b' := by
      simpa [eS, Algebra.smul_def, MvPolynomial.algebraMap_eq] using h1
    have ha := congrArg MvPolynomial.constantCoeff h'
    rw [MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C] at ha
    exact ha
  · let y0 : SymmetricAlgebra k (Std k) := iS0 y
    have hy0_mem : y0 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Std k) 0 := by
      rw [← TauCeti.Comodule.mem_symmetricPowerSubcomodule (H := OGL2 k)]
      exact Subtype.prop y
    let eS := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin 2))
    have hy : eS y0 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k 0 := by
      rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial k (Std k) (Pi.basisFun k (Fin 2)) 0]
      exact ⟨y0, hy0_mem, rfl⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at hy
    have hpoly : eS y0 = MvPolynomial.C ((eS y0).coeff 0) := by
      ext s
      by_cases hs : s = 0
      · subst hs; simp
      · have hnot : s ∉ (eS y0).support := by
          intro hmem
          have hdeg := hy (MvPolynomial.mem_support_iff.mp hmem)
          apply hs
          ext i
          have hle : s i ≤ ∑ j : Fin 2, s j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hsum0 : ∑ j : Fin 2, s j = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          omega
        simp [MvPolynomial.notMem_support_iff.mp hnot, Ne.symm hs]
    refine ⟨((eS y0).coeff 0 : trivialGL2 k), Subtype.ext (eS.injective ?_)⟩
    have hcoe : iS0 (φ ((eS y0).coeff 0)) =
        ((eS y0).coeff 0) • (1 : SymmetricAlgebra k (Std k)) := rfl
    change eS (iS0 (φ ((eS y0).coeff 0))) = eS y0
    rw [hcoe, map_smul, map_one, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq, ← hpoly]

lemma hasGoodFiltration_symPowStd (d : ℕ) : HasGoodFiltration k (symPowStd k d) := by
  obtain ⟨e1⟩ := nablaWeight_iso_symPow_det k d 0
  let e : symPowStd k d ≅ nablaWeight k 0 (0 + (d : ℤ)) :=
    (tensorRidIso k (symPowStd k d)).symm ≪≫
      tensorMapIso k (Iso.refl _) (detPowZeroIso k).symm ≪≫ e1.symm
  exact HasGoodFiltration.nabla 0 (0 + (d : ℤ)) (by omega) e

end

end MatrixDetQuotientHelper

end RationalGL2
