module

public import Lib.BrumerStark.DyadicRW.ConeExactIncl

/-!
# Injectivity of `coneIncl` (DKSW Lemma 4.5, BS2 Lemma 2.1(2))
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section ExactSequence

open scoped Pointwise

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

/-- `coneIncl` is injective (DKSW Lemma 4.5, BS2 Lemma 2.1(2)). -/
theorem coneIncl_injective (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T)
    (C : DyadicPlaceChoice F H) :
    Function.Injective (coneIncl F H S T C) := by
  classical
  rw [injective_iff_map_eq_zero]; intro r hr
  obtain ⟨c, rfl⟩ := ideleClassToRayClassSLinear_surjective F H S T r
  rw [cex_coneIncl_apply_ideleClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hr
  have hspan : ∀ z ∈ coneRelSubmodule F H S T C,
      ∃ (j : (smoothSIdelesRep F H S T).ρ.asModule)
        (y : ∀ v : S, Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal)) →
          (letI := (C.wFin v.1).2; (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).V)),
        z = ideleClassToConeKer F H S (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) j) +
          ∑ v : S, ∑ q, MonoidAlgebra.single q.out (1 : ℤ) • localRelElem F H S C v (y v q) := by
    intro z hz; induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, rfl⟩ | ⟨v, x₀, rfl⟩
      · exact ⟨j, 0, by simp [cex_localRelElem_zero]⟩
      · let y₀ (v' : S) (q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v'.1).1.asIdeal))) :
            (letI := (C.wFin v'.1).2; (localSplittingModule (F := F) (H := H) v'.1 (C.wFin v'.1).1).V) :=
          if hq : q = Quotient.mk _ 1 then
            letI := (C.wFin v'.1).2
            (localSplittingModule (F := F) (H := H) v'.1 (C.wFin v'.1).1).ρ
              (HeightOneSpectrum.decompositionHom v'.1 (C.wFin v'.1).1
                ⟨q.out⁻¹, by simpa using QuotientGroup.leftRel_apply.mp (Quotient.exact ((Quotient.out_eq q).trans hq))⟩)
              (if hv : v' = v then hv ▸ x₀ else 0)
          else 0
        refine ⟨0, y₀, ?_⟩
        simp only [map_zero, zero_add]
        rw [Finset.sum_eq_single v (fun v' _ hv' ↦ Finset.sum_eq_zero fun q _ ↦ by simp [y₀, hv', cex_localRelElem_zero])
          (fun hv ↦ absurd (Finset.mem_univ v) hv)]
        rw [Finset.sum_eq_single (Quotient.mk _ 1) (fun q _ hq ↦ by simp [y₀, hq, cex_localRelElem_zero])
          (fun hq ↦ absurd (Finset.mem_univ _) hq)]
        simp only [y₀, ↓reduceDIte, cex_localRelElem_smul_decomp, ← smul_assoc, smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel]
        rw [← MonoidAlgebra.one_def, one_smul]
    | zero => exact ⟨0, 0, by simp [cex_localRelElem_zero]⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨j₁, y₁, rfl⟩ := h₁; obtain ⟨j₂, y₂, rfl⟩ := h₂
      refine ⟨j₁ + j₂, fun v q ↦ y₁ v q + y₂ v q, ?_⟩
      simp only [map_add, cex_localRelElem_add, smul_add, Finset.sum_add_distrib]; abel
    | smul s z _ hz =>
      induction s using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp [cex_localRelElem_zero]⟩
      | add a b ha hb =>
        obtain ⟨j₁, y₁, h₁⟩ := ha; obtain ⟨j₂, y₂, h₂⟩ := hb
        refine ⟨j₁ + j₂, fun v q ↦ y₁ v q + y₂ v q, ?_⟩
        rw [add_smul, h₁, h₂]; simp only [map_add, cex_localRelElem_add, smul_add, Finset.sum_add_distrib]; abel
      | single g k =>
        obtain ⟨j, y, rfl⟩ := hz
        let σ (v : S) : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal)) ≃
            Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal)) :=
          { toFun := Quotient.map' (g * ·) fun a b hab ↦ by rw [QuotientGroup.leftRel_apply] at hab ⊢; simpa [mul_assoc] using hab
            invFun := Quotient.map' (g⁻¹ * ·) fun a b hab ↦ by rw [QuotientGroup.leftRel_apply] at hab ⊢; simpa [mul_assoc] using hab
            left_inv := fun q ↦ by induction q using Quotient.inductionOn' with | _ a => simp
            right_inv := fun q ↦ by induction q using Quotient.inductionOn' with | _ a => simp }
        let d (v : S) (q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal))) :
            MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal :=
          ⟨(σ v q).out⁻¹ * (g * q.out), QuotientGroup.leftRel_apply.mp (Quotient.exact ((Quotient.out_eq (σ v q)).trans (congrArg (σ v) (Quotient.out_eq q).symm)))⟩
        refine ⟨MonoidAlgebra.single g k • j, fun v q' ↦
          letI := (C.wFin v.1).2; k • (localSplittingModule (F := F) (H := H) v.1 (C.wFin v.1).1).ρ
            (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1 (d v ((σ v).symm q'))) (y v ((σ v).symm q')), ?_⟩
        rw [smul_add, ← map_smul, ← map_smul, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.smul_sum, Fintype.sum_equiv (σ v) _ _ fun q ↦ ?_]
        simp only [Equiv.symm_apply_apply, cex_localRelElem_zsmul, cex_localRelElem_smul_decomp]
        rw [smul_comm (MonoidAlgebra.single ((σ v) q).out (1 : ℤ)) k]
        rw [← smul_assoc (MonoidAlgebra.single g k), ← smul_assoc (MonoidAlgebra.single ((σ v) q).out (1 : ℤ)), ← smul_assoc k]
        congr 1
        simp only [smul_eq_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single', mul_one]
        rw [show (σ v q).out * (d v q : GalG F H) = g * q.out by dsimp [d]; simp]
  obtain ⟨j, y, hx⟩ := hspan _ hr
  have hzero (v : S) : ∑ q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal)),
      MonoidAlgebra.single q.out (1 : ℤ) * splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom (y v q))) = 0 := by
    have h2 := congrArg (fun z : coneKer F H S ↦ z.1.2 v) hx
    have hterm (v' : S) (q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v'.1).1.asIdeal))) :
        (MonoidAlgebra.single q.out (1 : ℤ) • localRelElem F H S C v' (y v' q)).1.2 v =
          if v' = v then -(MonoidAlgebra.single q.out (1 : ℤ) * splittingToGroupRing F H ((globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v'.1).hom (y v' q)))) else 0 := by
      rw [Submodule.coe_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      dsimp only [localRelElem, Submodule.coe_mk]
      rw [Pi.neg_apply, Pi.single_apply]
      by_cases hvv' : v' = v
      · simp [hvv']
      · simp [hvv', Ne.symm hvv']
    simp only [ideleClassToConeKer, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      Submodule.coe_add, Prod.snd_add, zero_add, Submodule.coe_sum, Prod.snd_sum, Finset.sum_apply, hterm] at h2
    rw [Finset.sum_eq_single v (fun v' _ hv' ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hv']) (fun hv ↦ absurd (Finset.mem_univ v) hv)] at h2
    simp only [↓reduceIte, Finset.sum_neg_distrib] at h2
    exact neg_eq_zero.mp (by simpa using h2.symm)
  have hlift (v : S) (q : Quotient (QuotientGroup.leftRel (MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal))) :
      ∃ jvq : (smoothSIdelesRep F H S T).ρ.asModule,
        (MonoidAlgebra.single q.out (1 : ℤ)) • (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C.ψ v.1).hom (y v q)) =
          repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H))
            (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) jvq) := by
    have hlo := (C.wFin v.1).2
    let D := MulAction.stabilizer (GalG F H) (C.wFin v.1).1.asIdeal
    let e := MulEquiv.ofBijective (HeightOneSpectrum.decompositionHom v.1 (C.wFin v.1).1)
      ⟨HeightOneSpectrum.decompositionHom_injective v.1 (C.wFin v.1).1, HeightOneSpectrum.decompositionHom_surjective v.1 (C.wFin v.1).1⟩
    let b := fun q' : Quotient (QuotientGroup.leftRel D) ↦ MonoidAlgebra.mapDomain e.symm.toMonoidHom ((Rep.augmentationι ℤ _).hom ((Rep.splittingModuleProj _ _).hom (y v q')))
    have hsum : ∑ q' : Quotient (QuotientGroup.leftRel D), MonoidAlgebra.mapDomain (fun d : D ↦ q'.out * d.1) (b q') = 0 := by
      convert hzero v using 2; rw [cex_splittingToGroupRing_psi, cex_single_one_mul_mapDomain]
    have hcoeff : ∀ d₀ : D, (b q).coeff d₀ = 0 := fun d₀ ↦ by
      have hc := congrArg (fun f : MonoidAlgebra ℤ (GalG F H) ↦ f.coeff (q.out * d₀.1)) hsum
      rw [cex_monoidAlgebra_coeff_sum, MonoidAlgebra.coeff_zero] at hc
      change ∑ i, (MonoidAlgebra.mapDomain (fun d : D ↦ i.out * d.1) (b i)).coeff (q.out * d₀.1) = 0 at hc
      rw [Finset.sum_eq_single q (fun q' _ hq' ↦ by
        rw [cex_coeff_mapDomain_]
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨d', hd'⟩ ↦ by
          dsimp only at hd'
          have hq'q : q'.out⁻¹ * q.out = (d' * d₀⁻¹).1 := by
            rw [inv_mul_eq_iff_eq_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, hd', mul_assoc, mul_inv_cancel, mul_one]
          exact hq' ((Quotient.out_eq q').symm.trans ((Quotient.sound (QuotientGroup.leftRel_apply.mpr (hq'q ▸ (d' * d₀⁻¹).2))).trans (Quotient.out_eq q))))
        (fun h ↦ absurd (Finset.mem_univ q) h)] at hc
      have hmd : ∀ z : MonoidAlgebra ℤ D,
          (MonoidAlgebra.mapDomain (fun d : D ↦ q.out * d.1) z).coeff (q.out * d₀.1) = z.coeff d₀ := fun z ↦ by
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
        | single d c =>
          simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply]
          have heq : (q.out * d.1 = q.out * d₀.1) ↔ d = d₀ :=
            ⟨fun h ↦ Subtype.ext (mul_left_cancel h), fun h ↦ congrArg (fun d : D ↦ q.out * d.1) h⟩
          simp [heq]
      exact (hmd (b q)).symm.trans hc
    have hproj0 : (Rep.splittingModuleProj (localUnitsRep (F := F) (H := H) v.1 (C.wFin v.1).1) (localFundamentalClass (F := F) (H := H) v.1 (C.wFin v.1).1)).hom (y v q) = 0 := by
      apply TauCeti.AugmentationIdeal.augmentationι_injective ℤ _
      have hb0 : MonoidAlgebra.mapDomain e.symm.toMonoidHom ((Rep.augmentationι ℤ _).hom ((Rep.splittingModuleProj _ _).hom (y v q))) =
          MonoidAlgebra.mapDomain e.symm.toMonoidHom ((Rep.augmentationι ℤ _).hom 0) := by
        rw [map_zero, MonoidAlgebra.mapDomain_zero]; ext d₀; exact hcoeff d₀
      exact MonoidAlgebra.mapDomain_injective (show Function.Injective e.symm.toMonoidHom from e.symm.injective) hb0
    have hses := Rep.splittingModuleSES_shortExact (localUnitsRep (F := F) (H := H) v.1 (C.wFin v.1).1) (localFundamentalClass (F := F) (H := H) v.1 (C.wFin v.1).1)
    rw [Rep.splittingModuleSES_def] at hses
    obtain ⟨u, hu⟩ := ((Rep.exact_iff_function_exact _).1 hses.exact (y v q)).1 hproj0
    let u₁ : Additive ((C.wFin v.1).1.adicCompletion H)ˣ := u
    let xid : smoothSIdeles F H S T := ⟨q.out • IdeleGroup.ofAdicCompletion (𝓞 H) H (C.wFin v.1).1 u₁.toMul,
      smul_mem_smoothSIdeles S T q.out (cex_ofAdicCompletion_mem_smoothSIdeles F H S T hST C v u₁.toMul)⟩
    let xid₀ : (smoothSIdelesRep F H S T).V := Additive.ofMul xid
    refine ⟨(smoothSIdelesRep F H S T).ρ.asModuleEquiv.symm xid₀, ?_⟩
    apply (globalSplittingModule F H).ρ.asModuleEquiv.injective
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one,
      LinearEquiv.apply_symm_apply, ← hu]
    have hψi := ConcreteCategory.congr_hom (C.ψ_incl v.1) u
    have hψi' : (C.ψ v.1).hom ((Rep.splittingModuleIncl (localUnitsRep v.1 (C.wFin v.1).1) (localFundamentalClass v.1 (C.wFin v.1).1)).hom u) =
        (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom ((localUnitsToIdeleClass v.1 (C.wFin v.1).1).hom u) := hψi
    rw [hψi', ← Rep.hom_comm_apply (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)) q.out _]
    have hx0 : (smoothSIdelesRep F H S T).ρ.asModuleEquiv ((smoothSIdelesRep F H S T).ρ.asModuleEquiv.symm xid₀) = xid₀ :=
      (smoothSIdelesRep F H S T).ρ.asModuleEquiv.apply_symm_apply xid₀
    rw [repHomAsLinear_apply, repHomAsLinear_apply, hx0]
    erw [cex_smoothSIdelesToIdeleClass_hom_apply_]
    congr 1; apply Additive.toMul.injective
    have hloc : (localUnitsToIdeleClass v.1 (C.wFin v.1).1).hom u =
        Additive.ofMul ((IdeleGroup.ofAdicCompletion (𝓞 H) H (C.wFin v.1).1 u₁.toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H) := by
      have h1 : (localUnitsToIdeleClass v.1 (C.wFin v.1).1).hom u =
          (idelesToIdeleClass F H).hom ((localUnitsToIdeles v.1 (C.wFin v.1).1).hom u) := rfl
      rw [h1]; erw [idelesToIdeleClass_hom_apply]; rfl
    have hact : ((ideleClassRep F H).ρ q.out)
          (Additive.ofMul ((IdeleGroup.ofAdicCompletion (𝓞 H) H (C.wFin v.1).1 u₁.toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H)) =
        Additive.ofMul (q.out • ((IdeleGroup.ofAdicCompletion (𝓞 H) H (C.wFin v.1).1 u₁.toMul : IdeleGroup (𝓞 H) H) : IdeleClassGroup (𝓞 H) H)) :=
      Rep.ofMulDistribMulAction_ρ_apply_apply q.out _
    rw [hloc]; erw [hact]
  choose jvq hjvq using hlift
  have h1 := congrArg (fun z : coneKer F H S ↦ z.1.1) hx
  have hinj := Rep.splittingModuleIncl_injective (ideleClassRep F H) (globalFundamentalClass F H)
  let jtot : (smoothSIdelesRep F H S T).ρ.asModule := j + ∑ v : S, ∑ q, jvq v q
  have hce : c = repHomAsLinear (smoothSIdelesToIdeleClass F H S T) jtot := by
    apply (ideleClassRep F H).ρ.asModuleEquiv.injective; apply hinj
    have hL : (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)).hom ((ideleClassRep F H).ρ.asModuleEquiv c) =
        (globalSplittingModule F H).ρ.asModuleEquiv (ideleClassToConeKer F H S c).1.1 := by
      change _ = (globalSplittingModule F H).ρ.asModuleEquiv (repHomAsLinear _ c); rw [repHomAsLinear_apply]
    rw [hL, h1, Submodule.coe_add, Prod.fst_add, Submodule.coe_sum, Prod.fst_sum, map_add, map_sum]
    simp only [jtot, map_add, map_sum, repHomAsLinear_apply]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ by
      rw [Submodule.coe_sum, Prod.fst_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact (congrArg (globalSplittingModule F H).ρ.asModuleEquiv (hjvq v q)).trans (by rw [repHomAsLinear_apply, repHomAsLinear_apply])
  rw [hce]
  apply (rayClassSRep F H S T).asModuleEquiv.injective; rw [map_zero, cex_ideleClassToRayClassSLinear_apply, repHomAsLinear_apply]
  let xtot : smoothSIdeles F H S T := Additive.toMul ((smoothSIdelesRep F H S T).ρ.asModuleEquiv jtot)
  have hmem := cex_rayClassQuotient_smoothSIdeles_mem F H S T xtot
  have hsm : Additive.toMul ((smoothSIdelesToIdeleClass F H S T).hom ((smoothSIdelesRep F H S T).ρ.asModuleEquiv jtot)) = (xtot.1 : IdeleClassGroup (𝓞 H) H) := by
    erw [cex_smoothSIdelesToIdeleClass_hom_apply_]; rfl
  erw [hsm]; exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr hmem)

end ExactSequence

end Lib.BrumerStark.DyadicRW
