module

public import Lib.General.Algebra.Determinantal.EagonNorthcottComplex
public import Mathlib.RingTheory.Ideal.Height
import Lib.General.Algebra.Determinantal.DeterminantalCM
import Lib.General.Algebra.Determinantal.UniversalAcyclicityDepth
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Generic `2 × m` Eagon–Northcott Acyclicity over Fields

Helper module proving `height_detIdeal2_field_aux` (`ht(I₂) = m - 1`) and
`genericEagonNorthcottComplex_exactAt_field_aux` over any field `F`.
-/

@[expose] public section

open CategoryTheory

namespace Lib.General.Algebra.Determinantal

universe u

section GenericFieldAcyclicity

private lemma mvPolynomial_X_isWeaklyRegular (F : Type u) [Field F] :
    ∀ r : ℕ, RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin r) F)
      (List.ofFn (MvPolynomial.X (R := F) (σ := Fin r)))
  | 0 => by simp [RingTheory.Sequence.IsWeaklyRegular.nil]
  | r + 1 => by
    open scoped Pointwise in
    rw [List.ofFn_succ, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨fun a b h => mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) h, ?_⟩
    let P := MvPolynomial (Fin (r + 1)) F; let Q := MvPolynomial (Fin r) F
    let fwd : P →+* Q := MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X); let x0 : P := MvPolynomial.X 0
    have hker : ∀ x ∈ (x0 • (⊤ : Submodule P P)).toAddSubgroup, fwd x = 0 := fun x hx => by
      rcases (Submodule.mem_smul_pointwise_iff_exists x x0 (⊤ : Submodule P P)).1 hx with ⟨q, -, rfl⟩
      rw [smul_eq_mul, map_mul, MvPolynomial.eval₂Hom_X', Fin.cases_zero, zero_mul]
    let f : QuotSMulTop x0 P →+ Q := QuotientAddGroup.lift _ fwd.toAddMonoidHom hker
    let g : Q →+ QuotSMulTop x0 P := (QuotientAddGroup.mk' _).comp (MvPolynomial.rename Fin.succ).toRingHom.toAddMonoidHom
    have hdiff : ∀ p : P, MvPolynomial.rename Fin.succ (fwd p) - p ∈ Ideal.span {x0} := fun p => by
      induction p using MvPolynomial.induction_on with
      | C _ => dsimp [fwd]; rw [MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C, sub_self]; exact zero_mem _
      | add _ _ ha hb => simpa [map_add, sub_add_sub_comm] using Ideal.add_mem _ ha hb
      | mul_X p i hp => cases i using Fin.cases with
        | zero => dsimp [fwd]; rw [map_mul, MvPolynomial.eval₂Hom_X', Fin.cases_zero, mul_zero, map_zero, zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton]; exact dvd_mul_left x0 p
        | succ _ => dsimp [fwd] at *; rw [map_mul, MvPolynomial.eval₂Hom_X', Fin.cases_succ, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact Ideal.mul_mem_right _ _ hp
    have hfg : Function.LeftInverse g f := fun x => by
      induction x using QuotientAddGroup.induction_on with | H p =>
        change QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (fwd p)) = QuotientAddGroup.mk p
        rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub]
        rcases Ideal.mem_span_singleton.1 ((Ideal.span {x0}).neg_mem (hdiff p)) with ⟨q, hq⟩
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨q, trivial, hq.symm⟩
    have hfmk : ∀ p : P, f (QuotientAddGroup.mk p) = fwd p := fun _ => rfl
    have hgf : Function.RightInverse g f := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => change f (QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (MvPolynomial.C c))) = _; rw [hfmk, MvPolynomial.rename_C]; exact MvPolynomial.eval₂Hom_C _ _ c
      | add _ _ ha hb => simp [map_add, ha, hb]
      | mul_X q i hq =>
        have hmul : g (q * MvPolynomial.X i) = QuotientAddGroup.mk (MvPolynomial.rename Fin.succ q * MvPolynomial.X i.succ) := by
          rw [show g (q * MvPolynomial.X i) = QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (q * MvPolynomial.X i)) from rfl, map_mul, MvPolynomial.rename_X]
        change f (g (q * MvPolynomial.X i)) = q * MvPolynomial.X i
        rw [hmul, hfmk, map_mul, show fwd (MvPolynomial.rename Fin.succ q) = q from hq, show fwd (MvPolynomial.X i.succ) = MvPolynomial.X i from by dsimp [fwd]; rw [MvPolynomial.eval₂Hom_X', Fin.cases_succ]]
    let e : QuotSMulTop x0 P ≃+ Q := { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf, map_add' := f.map_add' }
    refine (e.symm.isWeaklyRegular_congr ?_).mp (mvPolynomial_X_isWeaklyRegular F r)
    rw [List.forall₂_iff_get]; refine ⟨by simp, fun i h1 _ q => ?_⟩; simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hi : i < r := by simpa using h1
    exact (show (MvPolynomial.X (Fin.succ ⟨i, hi⟩) : P) • g q = g ((MvPolynomial.X ⟨i, hi⟩ : Q) • q) by
      change QuotientAddGroup.mk (MvPolynomial.X _ * MvPolynomial.rename Fin.succ q) = QuotientAddGroup.mk (MvPolynomial.rename Fin.succ (MvPolynomial.X _ * q)); simp [map_mul]).symm

theorem height_detIdeal2_field_aux (F : Type u) [Field F] (m : ℕ) (hm : 1 ≤ m) :
    (detIdeal2 F m).height = ((m - 1 : ℕ) : ℕ∞) := by
  let 𝔪 : Ideal (TwoByMMatrixPoly F m) := RingHom.ker (MvPolynomial.eval (0 : Fin 2 × Fin m → F))
  have h𝔪_max : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c => ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  have h𝔪_prime : 𝔪.IsPrime := h𝔪_max.isPrime
  have h𝔪_eq : 𝔪 = Ideal.span (Set.range (MvPolynomial.X (R := F) (σ := Fin 2 × Fin m))) := by
    refine le_antisymm (fun p hp => ?_) (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [𝔪]))
    have hsub : ∀ q : TwoByMMatrixPoly F m, q - MvPolynomial.C (MvPolynomial.eval 0 q) ∈ Ideal.span (Set.range (MvPolynomial.X (R := F) (σ := Fin 2 × Fin m))) := fun q => by
      induction q using MvPolynomial.induction_on with
      | C _ => simp
      | add a b ha hb => rw [map_add, map_add, show a + b - (MvPolynomial.C (MvPolynomial.eval 0 a) + MvPolynomial.C (MvPolynomial.eval 0 b)) = (a - MvPolynomial.C (MvPolynomial.eval 0 a)) + (b - MvPolynomial.C (MvPolynomial.eval 0 b)) by ring]; exact Ideal.add_mem _ ha hb
      | mul_X a i _ => rw [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have h0 : MvPolynomial.eval 0 p = 0 := hp
    have hp' := hsub p; rwa [h0, map_zero, sub_zero] at hp'
  have hdet_le : detIdeal2 F m ≤ 𝔪 := by rw [detIdeal2_eq_span_pairs F m, Ideal.span_le]; rintro _ ⟨i, j, _, rfl⟩; simp [𝔪]
  let A := Localization.AtPrime 𝔪
  have hCM : Module.IsCohenMacaulay A A := MvPolynomial.isCohenMacaulay_localization_atPrime (fun _ _ => (TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero (R := F)).isCohenMacaulay_localization _) 𝔪
  have h𝔪_ht : 𝔪.height = (2 * m : ℕ) := by
    refine le_antisymm ((Ideal.height_le_spanFinrank 𝔪 h𝔪_max.ne_top).trans (by exact_mod_cast (by rw [h𝔪_eq, ← Set.image_univ]; exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_univ.image _)).trans ((Set.ncard_image_le Set.finite_univ).trans (by simp)) : 𝔪.spanFinrank ≤ 2 * m))) ?_
    let e : Fin (Fintype.card (Fin 2 × Fin m)) ≃ Fin 2 × Fin m := (Fintype.equivFin (Fin 2 × Fin m)).symm
    let re : MvPolynomial (Fin (Fintype.card (Fin 2 × Fin m))) F ≃+* TwoByMMatrixPoly F m := (MvPolynomial.renameEquiv F e).toRingEquiv
    have hw : RingTheory.Sequence.IsWeaklyRegular (TwoByMMatrixPoly F m) (List.ofFn fun i => (MvPolynomial.X (e i) : TwoByMMatrixPoly F m)) := by
      rw [show List.ofFn (fun i => (MvPolynomial.X (e i) : TwoByMMatrixPoly F m)) = (List.ofFn (MvPolynomial.X (R := F) (σ := Fin (Fintype.card (Fin 2 × Fin m))))).map re by rw [List.map_ofFn]; congr 1; funext i; exact (MvPolynomial.rename_X e i).symm]
      refine (re.toAddEquiv.isWeaklyRegular_congr ?_).mp (mvPolynomial_X_isWeaklyRegular F (Fintype.card (Fin 2 × Fin m)))
      rw [List.forall₂_map_right_iff, List.forall₂_iff_get]; refine ⟨by simp, fun i _ _ x => by simp only [List.get_eq_getElem]; exact map_mul re _ x⟩
    have hdepth_le : ((2 * m : ℕ) : ℕ∞) ≤ 𝔪.depth (ModuleCat.of _ (TwoByMMatrixPoly F m)) := by
      rw [Ideal.depth_eq_sSup_length_isWeaklyRegular]
      exact le_sSup ⟨_, hw, fun r hr => by rw [List.mem_ofFn] at hr; rcases hr with ⟨i, rfl⟩; simp [𝔪], by simp⟩
    exact hdepth_le.trans (Ideal.depth_le_height 𝔪 _ 𝔪 le_rfl (by rw [Module.annihilator_eq_bot.2 inferInstance]; exact bot_le))
  let B := DeterminantalQuot F m
  have : IsDomain B := determinantalQuot_isDomain F m
  have hp : (detIdeal2 F m).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp this
  let 𝔫 : Ideal B := 𝔪.map (Ideal.Quotient.mk (detIdeal2 F m))
  have h𝔫_comap : 𝔫.comap (Ideal.Quotient.mk (detIdeal2 F m)) = 𝔪 := by rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, show Ideal.comap (Ideal.Quotient.mk (detIdeal2 F m)) ⊥ = detIdeal2 F m by ext; exact Ideal.Quotient.eq_zero_iff_mem, sup_eq_left.mpr hdet_le]
  have h𝔫_max : 𝔫.IsMaximal := by
    let ev : B →+* F := Ideal.Quotient.lift (detIdeal2 F m) (MvPolynomial.eval 0) (fun a ha => RingHom.mem_ker.mp (hdet_le ha))
    have hker : RingHom.ker ev = 𝔫 := by ext x; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; dsimp only [ev]; rw [RingHom.mem_ker, Ideal.Quotient.lift_mk]; change p ∈ 𝔪 ↔ Ideal.Quotient.mk (detIdeal2 F m) p ∈ 𝔫; rw [← h𝔫_comap, Ideal.mem_comap]
    exact hker ▸ RingHom.ker_isMaximal_of_surjective ev fun c => ⟨Ideal.Quotient.mk _ (MvPolynomial.C c), by dsimp only [ev]; rw [Ideal.Quotient.lift_mk, MvPolynomial.eval_C]⟩
  have h𝔫_prime : 𝔫.IsPrime := h𝔫_max.isPrime
  let q := (detIdeal2 F m).map (algebraMap (TwoByMMatrixPoly F m) A)
  have hdisj : Disjoint (𝔪.primeCompl : Set (TwoByMMatrixPoly F m)) (detIdeal2 F m) := Set.disjoint_left.mpr fun _ hx h => hx (hdet_le h)
  have hq_prime : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint 𝔪.primeCompl A _ hp hdisj
  let Bn := Localization.AtPrime 𝔫
  let toBn : A →+* Bn := IsLocalization.lift (M := 𝔪.primeCompl) (g := (algebraMap B Bn).comp (Ideal.Quotient.mk (detIdeal2 F m))) fun x => IsLocalization.map_units (M := 𝔫.primeCompl) Bn ⟨Ideal.Quotient.mk (detIdeal2 F m) x.1, by change Ideal.Quotient.mk (detIdeal2 F m) x.1 ∉ 𝔫; rw [← Ideal.mem_comap, h𝔫_comap]; exact x.2⟩
  let fwd : (A ⧸ q) →+* Bn := Ideal.Quotient.lift q toBn fun a ha => RingHom.mem_ker.mp ((Ideal.map_le_iff_le_comap (I := detIdeal2 F m)).mpr (fun x hx => by simp only [Ideal.mem_comap, RingHom.mem_ker, toBn, IsLocalization.lift_eq, RingHom.comp_apply]; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]) ha)
  let bwd0 : B →+* (A ⧸ q) := Ideal.Quotient.lift (detIdeal2 F m) ((Ideal.Quotient.mk q).comp (algebraMap (TwoByMMatrixPoly F m) A)) fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let bwd : Bn →+* (A ⧸ q) := IsLocalization.lift (M := 𝔫.primeCompl) (g := bwd0) fun y => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.1
    have hx𝔪 : x ∈ 𝔪.primeCompl := by
      have hy := y.2; rw [← hx] at hy; change Ideal.Quotient.mk (detIdeal2 F m) x ∉ 𝔫 at hy
      rw [← Ideal.mem_comap, h𝔫_comap] at hy; exact hy
    rw [← hx]; exact (IsLocalization.map_units A ⟨x, hx𝔪⟩).map (Ideal.Quotient.mk q)
  have hfwd_mk : ∀ a, fwd (Ideal.Quotient.mk q a) = toBn a := fun _ => rfl
  have htoBn_mk : ∀ x, toBn (algebraMap (TwoByMMatrixPoly F m) A x) = algebraMap B Bn (Ideal.Quotient.mk (detIdeal2 F m) x) := fun x => IsLocalization.lift_eq _ x
  have hbwd_mk : ∀ b, bwd (algebraMap B Bn b) = bwd0 b := fun b => IsLocalization.lift_eq _ b
  have hbwd0_mk : ∀ x, bwd0 (Ideal.Quotient.mk (detIdeal2 F m) x) = Ideal.Quotient.mk q (algebraMap (TwoByMMatrixPoly F m) A x) := fun _ => rfl
  have hfb : fwd.comp bwd = RingHom.id Bn := by
    apply IsLocalization.ringHom_ext 𝔫.primeCompl; apply Ideal.Quotient.ringHom_ext; refine RingHom.ext fun x => ?_
    change fwd (bwd (algebraMap B Bn (Ideal.Quotient.mk (detIdeal2 F m) x))) = _
    rw [hbwd_mk, hbwd0_mk, hfwd_mk, htoBn_mk]; rfl
  have hbf : bwd.comp fwd = RingHom.id (A ⧸ q) := by
    apply Ideal.Quotient.ringHom_ext; apply IsLocalization.ringHom_ext 𝔪.primeCompl; refine RingHom.ext fun x => ?_
    change bwd (fwd (Ideal.Quotient.mk q (algebraMap (TwoByMMatrixPoly F m) A x))) = _
    rw [hfwd_mk, htoBn_mk, hbwd_mk, hbwd0_mk]; rfl
  let eAqBn : (A ⧸ q) ≃+* Bn :=
    { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul, map_add' := fwd.map_add,
      left_inv := RingHom.congr_fun hbf, right_inv := RingHom.congr_fun hfb }
  have hdim_Aq : ringKrullDim (A ⧸ q) = (m + 1 : ℕ) := by
    rw [ringKrullDim_eq_of_ringEquiv eAqBn, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔫 Bn]
    refine le_antisymm (ringKrullDim_determinantalQuot F m hm ▸ Ideal.height_le_ringKrullDim_of_ne_top h𝔫_max.ne_top) (WithBot.coe_le_coe.mpr ?_)
    have hdepth_le : ((m + 1 : ℕ) : ℕ∞) ≤ 𝔫.depth (ModuleCat.of B B) := by
      rw [Ideal.depth_eq_sSup_length_isWeaklyRegular]
      refine le_sSup ⟨_, (segreTheta_isRegular F m hm).toIsWeaklyRegular, fun r hr => ?_, by simp⟩
      rw [List.mem_ofFn] at hr; rcases hr with ⟨i, rfl⟩
      dsimp [segreTheta]; split_ifs <;> [exact Ideal.mem_map_of_mem _ (by simp [𝔪]); exact Ideal.sub_mem _ (Ideal.mem_map_of_mem _ (by simp [𝔪])) (Ideal.mem_map_of_mem _ (by simp [𝔪])); exact Ideal.mem_map_of_mem _ (by simp [𝔪])]
    exact hdepth_le.trans (Ideal.depth_le_height 𝔫 _ 𝔫 le_rfl (by rw [Module.annihilator_eq_bot.2 inferInstance]; exact bot_le))
  have hadd := hCM.height_add_ringKrullDim_quotient q
  rw [IsLocalization.height_map_of_disjoint 𝔪.primeCompl (detIdeal2 F m) hdisj, hdim_Aq, IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 A, h𝔪_ht] at hadd
  have hadd' : (detIdeal2 F m).height + (m + 1 : ℕ) = (2 * m : ℕ) := by exact_mod_cast hadd
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hp.ne_top)
  rw [← hk] at hadd' ⊢; norm_cast at hadd' ⊢; omega

theorem genericEagonNorthcottComplex_exactAt_field_aux (F : Type u) [Field F] (m q : ℕ) :
    (eagonNorthcottComplex (genericTwoByMLin F m)).ExactAt (q + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hsub : Subsingleton ((eagonNorthcottComplex (genericTwoByMLin F 0)).X (q + 1)) :=
      eagonNorthcottComplex_X_subsingleton _ (by omega) (by omega)
    have : Subsingleton ((eagonNorthcottComplex (genericTwoByMLin F 0)).homology (q + 1)) :=
      ⟨fun x y => by
        obtain ⟨x', rfl⟩ := (eagonNorthcottComplex (genericTwoByMLin F 0)).moduleCat_homologyπ_surjective (q + 1) x
        obtain ⟨y', rfl⟩ := (eagonNorthcottComplex (genericTwoByMLin F 0)).moduleCat_homologyπ_surjective (q + 1) y
        exact congrArg ((eagonNorthcottComplex (genericTwoByMLin F 0)).homologyπ (q + 1)).hom
          ((eagonNorthcottComplex (genericTwoByMLin F 0)).moduleCat_iCycles_injective (q + 1)
            (Subsingleton.elim _ _))⟩
    exact ModuleCat.isZero_of_subsingleton _
  · have : TauCeti.Ring.IsCohenMacaulay (TwoByMMatrixPoly F m) :=
      ⟨fun _ _ => MvPolynomial.isCohenMacaulay_localization_atPrime
        (fun _ _ => (TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero (R := F)).isCohenMacaulay_localization _) _⟩
    refine eagonNorthcottComplex_exactAt_of_depth_ge_aux (genericTwoByMLin F m) ?_ q
    rw [minorsIdeal2_genericTwoByMLin, ← height_detIdeal2_field_aux F m hm]
    exact height_le_depth_of_isCohenMacaulay_aux (detIdeal2 F m)

theorem exact_genericEN_field (F : Type) [Field F] (m q : ℕ) :
    Function.Exact ((eagonNorthcottComplex (genericTwoByMLin F m)).d (q + 1 + 1) (q + 1)).hom
      ((eagonNorthcottComplex (genericTwoByMLin F m)).d (q + 1) q).hom := by
  let Ep := eagonNorthcottComplex (genericTwoByMLin F m)
  have h1 : Ep.ExactAt (q + 1) := genericEagonNorthcottComplex_exactAt_field_aux F m q
  have h2 := (HomologicalComplex.exactAt_iff' Ep (q + 1 + 1) (q + 1) q (by simp) (by simp)).1 h1
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h2

end GenericFieldAcyclicity

end Lib.General.Algebra.Determinantal
