module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ComplexMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SheetLinEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitCoreEquiv
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Diamond Equivariance `hdia₁_glob` (`GlobalEval/DiamondEquiv`)

Proves `hdia₁_glob_trueSetup`, establishing unconditional diamond equivariance (`hdia₁_glob`
of `GlobalComplexHodgeEvalData`) for `mkTrueSetup P p 𝔫` and all primes `p` (incl. `p = 2`).
Uses `classCrossMat_totPos_decomp` (`CrossTotPos`) and `automorphyFactor_one_scalar_totPos`
(`OrbitCoreEquiv`) to guarantee exact `+1` weight-1 automorphy factor sign across `OrbitQ 𝔫`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section DiamondEquivariance

variable {F : Type} [Field F] [NumberField F]

/-- Injectivity of `q ↦ orbitClass 𝔫 c₀ q` on `OrbitQ 𝔫 = NarrowRayClassGroup 𝔫 ⧸ diamondStab 𝔫`. -/
lemma orbitClass_injective (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    Function.Injective (orbitClass 𝔫 c₀) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂' q₁ q₂ (fun x₁ x₂ hx ↦ ?_) h
  change sqClass 𝔫 x₁ * c₀ = sqClass 𝔫 x₂ * c₀ at hx
  have hsq : sqClass 𝔫 x₁ = sqClass 𝔫 x₂ := mul_right_cancel hx
  rw [QuotientGroup.eq]
  change x₁⁻¹ * x₂ ∈ (sqClass 𝔫).ker
  rw [MonoidHom.mem_ker, map_mul, map_inv, hsq, inv_mul_cancel]

/-- For `c' = orbitClass 𝔫 (orbitBaseClass 𝔫 o) q'`, the canonical orbit decomposition recovers
`(o, q')` identically. -/
lemma orbitIdx_orbitQ_orbitClass_eq (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q' : OrbitQ 𝔫) :
    let c' := orbitClass 𝔫 (orbitBaseClass 𝔫 o) q'
    orbitIdxOfClass 𝔫 c' = o ∧ orbitQOfClass 𝔫 c' = q' := by
  intro c'
  have ho : orbitIdxOfClass 𝔫 c' = o := by
    change orbitIdxOfClass 𝔫 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) q') = o
    refine Quotient.inductionOn' q' fun x' ↦ ?_
    have hmem : (orbitBaseClass 𝔫 o)⁻¹ * orbitClass 𝔫 (orbitBaseClass 𝔫 o) (QuotientGroup.mk x') ∈
        (sqClass 𝔫).range := by
      refine ⟨x', ?_⟩
      rw [orbitClass_mk, mul_comm (sqClass 𝔫 x'), inv_mul_cancel_left]
    have heq : (QuotientGroup.mk (orbitBaseClass 𝔫 o) : OrbitIndex 𝔫) =
        QuotientGroup.mk (orbitClass 𝔫 (orbitBaseClass 𝔫 o) (QuotientGroup.mk x')) :=
      QuotientGroup.eq.mpr hmem
    exact heq.symm.trans (Quotient.out_eq o)
  refine ⟨ho, ?_⟩
  apply orbitClass_injective 𝔫 (orbitBaseClass 𝔫 o)
  have h := orbitClass_orbitIdx_orbitQ 𝔫 c'
  rwa [ho] at h

variable [NumberField.IsTotallyReal F] (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Unconditional diamond equivariance (`hdia₁_glob` of `GlobalComplexHodgeEvalData`) for
`mkTrueSetup P p 𝔫`, valid for all primes `p` (incl. `p = 2`). -/
theorem hdia₁_glob_trueSetup (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : NarrowClassGroup F) :
    ∃ (c' : NarrowClassGroup F) (γ : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      γ ∈ GL2Plus F ∧ u ∈ K1 𝔫 ∧
      componentRep P c * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ * componentRep P c' * u ∧
      ∀ τ : HilbertHalfSpace F,
        ∃ (g : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
          (_hg : (trueGlobalCoverμ (mkTrueSetup P p 𝔫).G 𝔫).eDia (QuotientGroup.mk g) =
            rayClassMk (narrowRayModulus 𝔫) 𝔞)
          (hη : ((fam_trueSetup P p 𝔫 c).D.η τ ≫ (fam_trueSetup P p 𝔫 c).U.ι ≫
                q_glob_trueSetup P p 𝔫 c) ≫
              (restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
                (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫) g⁻¹).asIso.hom =
            (fam_trueSetup P p 𝔫 c').D.η (γ⁻¹ • τ) ≫ (fam_trueSetup P p 𝔫 c').U.ι ≫
              q_glob_trueSetup P p 𝔫 c'),
          (InvertibleSheaf.pullbackComp ((fam_trueSetup P p 𝔫 c).D.η τ ≫
                (fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)
              (restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
                (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫) g⁻¹).asIso.hom).inv.app
              (trueCoverGluedHodgeSheaf P p 𝔫) ≫
            (InvertibleSheaf.pullback ((fam_trueSetup P p 𝔫 c).D.η τ ≫
                (fam_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)).map
              (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g) ≫
            (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c)
              (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) τ).hom =
          eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (trueCoverGluedHodgeSheaf P p 𝔫)) hη) ≫
            (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (fam_trueSetup P p 𝔫 c')
              (q_glob_trueSetup P p 𝔫 c') (eω_glob_trueSetup P p 𝔫 c') (γ⁻¹ • τ)).hom ≫
            ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (automorphyFactor 1 γ⁻¹ τ))) := by
  let U := mkTrueSetup P p 𝔫
  let o := orbitIdxOfClass 𝔫 c; let q := orbitQOfClass 𝔫 c; let c₀ := orbitBaseClass 𝔫 o
  let d : NarrowRayClassGroup 𝔫 := rayClassMk (narrowRayModulus 𝔫) 𝔞
  let q' : OrbitQ 𝔫 := d • q
  let c' : NarrowClassGroup F := orbitClass 𝔫 c₀ q'
  obtain ⟨ho_c', hq_c'⟩ := orbitIdx_orbitQ_orbitClass_eq 𝔫 o q'
  let r_q := orbitRep P 𝔫 c₀ q; let r_q' := orbitRep P 𝔫 c₀ q'
  have hr_q_plus : r_q ∈ GL2Plus F := (orbitRep_spec P 𝔫 c₀ q).1
  have hr_q'_plus : r_q' ∈ GL2Plus F := (orbitRep_spec P 𝔫 c₀ q').1
  let 𝔞_q := (orbitRep_spec P 𝔫 c₀ q).2.choose
  let u_q := (orbitRep_spec P 𝔫 c₀ q).2.choose_spec.choose
  have hu_q : u_q ∈ K1 𝔫 := (orbitRep_spec P 𝔫 c₀ q).2.choose_spec.choose_spec.1
  have hq_mk : QuotientGroup.mk (s := diamondStab 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞_q) = q :=
    (orbitRep_spec P 𝔫 c₀ q).2.choose_spec.choose_spec.2.1
  have heq_q : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_q) =
      diagEmb r_q⁻¹ * componentRep P c * u_q := by
    have h : componentRep P c = componentRep P (orbitClass 𝔫 c₀ q) :=
      congrArg (componentRep P) (orbitClass_orbitIdx_orbitQ 𝔫 c).symm
    rw [h]
    exact (orbitRep_spec P 𝔫 c₀ q).2.choose_spec.choose_spec.2.2
  let 𝔞_q' := (orbitRep_spec P 𝔫 c₀ q').2.choose
  let u_q' := (orbitRep_spec P 𝔫 c₀ q').2.choose_spec.choose
  have hu_q' : u_q' ∈ K1 𝔫 := (orbitRep_spec P 𝔫 c₀ q').2.choose_spec.choose_spec.1
  have hq'_mk : QuotientGroup.mk (s := diamondStab 𝔫) (rayClassMk (narrowRayModulus 𝔫) 𝔞_q') = q' :=
    (orbitRep_spec P 𝔫 c₀ q').2.choose_spec.choose_spec.2.1
  have heq_q' : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_q') =
      diagEmb r_q'⁻¹ * componentRep P c' * u_q' :=
    (orbitRep_spec P 𝔫 c₀ q').2.choose_spec.choose_spec.2.2
  let δ_ray : NarrowRayClassGroup 𝔫 :=
    (rayClassMk (narrowRayModulus 𝔫) 𝔞_q')⁻¹ * d * rayClassMk (narrowRayModulus 𝔫) 𝔞_q
  have hδ : δ_ray ∈ diamondStab 𝔫 := by
    dsimp only [δ_ray]
    rw [mul_assoc, ← QuotientGroup.eq, hq'_mk]
    dsimp only [q']
    rw [← hq_mk]
    rfl
  obtain ⟨γ_d, hγ_d_proj⟩ := diamondOrbitProj_surjective P 𝔫 c₀ ⟨δ_ray, hδ⟩
  let 𝔞_δ := diamondOrbitIdeal P 𝔫 c₀ γ_d
  have h𝔞_δ_ray : rayClassMk (narrowRayModulus 𝔫) 𝔞_δ = δ_ray := congrArg Subtype.val hγ_d_proj
  obtain ⟨u_δ, hu_δ, heq_δ⟩ := Classical.choose_spec γ_d.2.2
  have heq_δ' : componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_δ) =
      diagEmb (γ_d : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u_δ := heq_δ
  have hray_eq : 𝔞 * 𝔞_q * (𝔞_q' * 𝔞_δ)⁻¹ ∈ ray (narrowRayModulus 𝔫) := by
    rw [← rayClassMk_eq_one_iff, map_mul, map_mul, map_inv, map_mul, h𝔞_δ_ray]
    change d * rayClassMk (narrowRayModulus 𝔫) 𝔞_q *
      (rayClassMk (narrowRayModulus 𝔫) 𝔞_q' *
        ((rayClassMk (narrowRayModulus 𝔫) 𝔞_q')⁻¹ * d * rayClassMk (narrowRayModulus 𝔫) 𝔞_q))⁻¹ = 1
    group
  obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hray_eq
  let a : congruenceSubgroup (narrowRayModulus 𝔫) := ⟨x⁻¹, inv_mem (mem_congruenceSubgroup.mpr hx)⟩
  have ha_pos : NumberField.IsTotallyPositive ((a : Fˣ) : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w _
    exact (isCongrOne_iff.mp (mem_congruenceSubgroup.mp a.2)).2 ⟨w, IsTotallyReal.isReal w⟩
      (by simp [narrowRayModulus, mem_narrowModulus_infinitePart])
  have ha_id : rayHom (narrowRayModulus 𝔫) a⁻¹ = 𝔞 * 𝔞_q * (𝔞_q' * 𝔞_δ)⁻¹ := by
    apply Subtype.ext; apply Units.ext; simpa [a] using hxI
  let a_ad : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (a : Fˣ)
  let u_s : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := scalarGL (a_ad * primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹))
  have hu_s : u_s ∈ K1 𝔫 := scalarGL_unitEmbedding_mul_primeToIdele_mem_K1 𝔫 a
  let err : 𝔸ᶠ[𝓞 F, F]ˣ :=
    primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹) *
      (primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 𝔞_q * (primeToIdele 𝔫 𝔞_q')⁻¹ * (primeToIdele 𝔫 𝔞_δ)⁻¹)⁻¹
  have herr_K1 : scalarGL err⁻¹ ∈ K1 𝔫 := by
    refine scalarGL_mem_K1_of_idele_one 𝔫 ?_ fun v hv ↦ ?_
    · simp only [err, map_inv, map_mul, toFractionalIdeal_primeToIdele, ha_id, Subgroup.coe_mul,
        Subgroup.coe_inv]
      rw [inv_eq_one]
      conv_lhs => arg 1; arg 2; rw [mul_inv_rev, mul_comm]
      conv_lhs => arg 1; rw [← mul_assoc]
      rw [mul_inv_cancel]
    · simp only [err, coe_units_inv_apply, Units.val_mul, FiniteAdeleRing.mul_apply,
        primeToIdele_apply_eq_one 𝔫 _ hv, inv_one, mul_one]
  let s_gl : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)
  have hdiag_s : diagEmb s_gl⁻¹ = scalarGL a_ad⁻¹ := by
    rw [map_inv, map_inv]; congr 1; apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [s_gl, diagEmb, scalarGL, a_ad, unitEmbedding, Matrix.GeneralLinearGroup.scalar]
  let γ : GL (Fin 2) F := r_q * s_gl⁻¹ * (γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹
  have hγ_plus : γ ∈ GL2Plus F :=
    mul_mem (mul_mem (mul_mem hr_q_plus (inv_mem (scalarGLF_mem_GL2Plus (a : Fˣ)))) (inv_mem γ_d.2.1))
      (inv_mem hr_q'_plus)
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := u_q' * u_δ * u_s * scalarGL err⁻¹ * u_q⁻¹
  have hu : u ∈ K1 𝔫 :=
    mul_mem (mul_mem (mul_mem (mul_mem hu_q' hu_δ) hu_s) herr_K1) (inv_mem hu_q)
  have h_adel : componentRep P c * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ * componentRep P c' * u := by
    have hprod : scalarGL (primeToIdele 𝔫 𝔞_q) * scalarGL (primeToIdele 𝔫 𝔞) =
        scalarGL (primeToIdele 𝔫 𝔞_δ) * scalarGL (primeToIdele 𝔫 𝔞_q') *
          scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) * scalarGL err⁻¹ := by
      simp only [← map_mul]; congr 1; dsimp only [err]; rw [mul_inv_rev, inv_inv]; symm
      rw [← mul_assoc _ _ (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹))⁻¹,
        mul_right_comm (primeToIdele 𝔫 𝔞_δ * primeToIdele 𝔫 𝔞_q') (primeToIdele 𝔫 _),
        mul_assoc (primeToIdele 𝔫 𝔞_δ * primeToIdele 𝔫 𝔞_q' * _), mul_inv_cancel, mul_one,
        ← mul_assoc (primeToIdele 𝔫 𝔞_δ * primeToIdele 𝔫 𝔞_q'),
        mul_comm (primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 𝔞_q) (primeToIdele 𝔫 𝔞_q')⁻¹,
        ← mul_assoc (primeToIdele 𝔫 𝔞_δ * primeToIdele 𝔫 𝔞_q'),
        mul_assoc (primeToIdele 𝔫 𝔞_δ) (primeToIdele 𝔫 𝔞_q'), mul_inv_cancel, mul_one,
        mul_comm (primeToIdele 𝔫 𝔞_δ) (primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 𝔞_q),
        mul_assoc (primeToIdele 𝔫 𝔞 * primeToIdele 𝔫 𝔞_q), mul_inv_cancel, mul_one, mul_comm]
    have hc_eq : componentRep P c = diagEmb r_q * componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_q) * u_q⁻¹ := by
      have h1 := congrArg (fun z ↦ diagEmb r_q * z * u_q⁻¹) heq_q
      have hR : diagEmb r_q * (diagEmb r_q⁻¹ * componentRep P c * u_q) * u_q⁻¹ = componentRep P c := by
        simp only [← mul_assoc]; rw [← map_mul diagEmb, mul_inv_cancel, map_one, one_mul, mul_assoc,
          mul_inv_cancel, mul_one]
      exact hR.symm.trans (h1.symm.trans (by simp only [mul_assoc]))
    have hstep1 : componentRep P c * scalarGL (primeToIdele 𝔫 𝔞) =
        diagEmb r_q * (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_δ)) *
          scalarGL (primeToIdele 𝔫 𝔞_q') *
          scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) * scalarGL err⁻¹ * u_q⁻¹ := by
      rw [hc_eq]
      calc diagEmb r_q * componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_q) * u_q⁻¹ *
            scalarGL (primeToIdele 𝔫 𝔞)
          = diagEmb r_q * componentRep P c₀ * (scalarGL (primeToIdele 𝔫 𝔞_q) *
              scalarGL (primeToIdele 𝔫 𝔞)) * u_q⁻¹ := by
            rw [mul_assoc _ u_q⁻¹, scalarGL_comm _ u_q⁻¹]; simp only [mul_assoc]
        _ = _ := by rw [hprod]; simp only [mul_assoc]
    have hstep2 : diagEmb r_q * (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_δ)) *
          scalarGL (primeToIdele 𝔫 𝔞_q') =
        diagEmb (r_q * (γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹) * componentRep P c' * u_q' * u_δ := by
      rw [heq_δ']
      calc diagEmb r_q * (diagEmb (γ_d : GL (Fin 2) F)⁻¹ * componentRep P c₀ * u_δ) *
            scalarGL (primeToIdele 𝔫 𝔞_q')
          = diagEmb r_q * diagEmb (γ_d : GL (Fin 2) F)⁻¹ *
              (componentRep P c₀ * scalarGL (primeToIdele 𝔫 𝔞_q')) * u_δ := by
            simp only [mul_assoc]; rw [scalarGL_comm (primeToIdele 𝔫 𝔞_q') u_δ]
        _ = diagEmb r_q * diagEmb (γ_d : GL (Fin 2) F)⁻¹ *
              (diagEmb r_q'⁻¹ * componentRep P c' * u_q') * u_δ := by rw [heq_q']
        _ = _ := by simp only [map_mul, mul_assoc]
    have hsc_u : scalarGL (primeToIdele 𝔫 (rayHom (narrowRayModulus 𝔫) a⁻¹)) =
        scalarGL a_ad⁻¹ * u_s := by dsimp only [u_s]; rw [← map_mul, inv_mul_cancel_left]
    rw [hstep1, hstep2, hsc_u]
    calc diagEmb (r_q * (γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹) * componentRep P c' * u_q' * u_δ *
          (scalarGL a_ad⁻¹ * u_s) * scalarGL err⁻¹ * u_q⁻¹
        = (diagEmb (r_q * (γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹) * scalarGL a_ad⁻¹) *
            componentRep P c' * (u_q' * u_δ * u_s * scalarGL err⁻¹ * u_q⁻¹) := by
          simp only [mul_assoc]
          rw [← mul_assoc u_δ (scalarGL a_ad⁻¹), scalarGL_comm a_ad⁻¹ u_δ, mul_assoc,
            ← mul_assoc u_q' (scalarGL a_ad⁻¹), scalarGL_comm a_ad⁻¹ u_q', mul_assoc,
            ← mul_assoc (componentRep P c') (scalarGL a_ad⁻¹),
            scalarGL_comm a_ad⁻¹ (componentRep P c'), mul_assoc]
      _ = diagEmb γ * componentRep P c' * u := by
          congr 2; rw [← hdiag_s, ← map_mul]; congr 1
          dsimp only [γ]
          have hcm := gl2_scalar_comm (a : Fˣ)⁻¹ ((γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹)
          rw [map_inv] at hcm
          calc r_q * (γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹ * s_gl⁻¹
              = r_q * (((γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹) * s_gl⁻¹) := by simp only [mul_assoc]
            _ = r_q * (s_gl⁻¹ * ((γ_d : GL (Fin 2) F)⁻¹ * r_q'⁻¹)) := by rw [hcm]
            _ = _ := by simp only [mul_assoc]
  refine ⟨c', γ, u, hγ_plus, hu, h_adel, fun τ ↦ ?_⟩
  let h_target : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk (s := orbitCore U.G 𝔫 c₀) γ_d
  have hcoc : orbitG0Proj U.G 𝔫 c₀ ((orbitCosetAlignElem U.G 𝔫 o (d • q))⁻¹ *
        h_target * orbitCosetAlignElem U.G 𝔫 o q) = schreierCocycle (diamondStab 𝔫) d q := by
    apply Subtype.ext
    have h1 : (orbitG0Proj U.G 𝔫 c₀ (orbitCosetAlignElem U.G 𝔫 o q) : NarrowRayClassGroup 𝔫) =
        (rayClassMk (narrowRayModulus 𝔫) 𝔞_q)⁻¹ * cosetSec (diamondStab 𝔫) q :=
      congrArg Subtype.val ((orbitG0Proj_surjective U.G 𝔫 c₀ _).choose_spec)
    have h2 : (orbitG0Proj U.G 𝔫 c₀ (orbitCosetAlignElem U.G 𝔫 o (d • q)) : NarrowRayClassGroup 𝔫) =
        (rayClassMk (narrowRayModulus 𝔫) 𝔞_q')⁻¹ * cosetSec (diamondStab 𝔫) (d • q) :=
      congrArg Subtype.val ((orbitG0Proj_surjective U.G 𝔫 c₀ _).choose_spec)
    have ht : (orbitG0Proj U.G 𝔫 c₀ h_target : NarrowRayClassGroup 𝔫) = δ_ray :=
      congrArg Subtype.val hγ_d_proj
    simp only [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, h1, h2, ht]
    dsimp only [δ_ray, schreierCocycle]; group
  obtain ⟨g, hg_dia, hq_act, hg_el⟩ :=
    exists_trueCoverGroup_eq_yTrueActElem_general P p 𝔫 o q d h_target hcoc
  have hq'_eq : trueCoverActQ P p 𝔫 o g⁻¹ q = orbitQOfClass 𝔫 c' := hq_act.trans hq_c'.symm
  let h_orb : OrbitG0 U.G 𝔫 c₀ := (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹
  have h_orb_eq : h_orb = h_target⁻¹ := by dsimp only [h_orb]; rw [hg_el]
  let g_d1 := orbDiaSub U c₀ 1
  let γ_d' : diamondOrbitSubgroup P 𝔫 c₀ := g_d1⁻¹ * γ_d * g_d1
  let α₀ : diamondOrbitSubgroup P 𝔫 c₀ := orbDiaSub U c₀ h_orb * γ_d'⁻¹
  have hα₀ : α₀ ∈ orbitCore U.G 𝔫 c₀ := by
    have hgd1 : (QuotientGroup.mk g_d1 : OrbitG0 U.G 𝔫 c₀) = 1 := by
      simpa only [inv_one] using orbDiaSub_mk U c₀ 1
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, orbDiaSub_mk U c₀ h_orb,
      QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hgd1, h_orb_eq]
    dsimp only [h_target]; group
  have horb_mat : orbDiaMat U c₀ h_orb = (α₀ : GL (Fin 2) F) * (γ_d' : GL (Fin 2) F) := by
    change (orbDiaSub U c₀ h_orb : GL (Fin 2) F) =
      ((orbDiaSub U c₀ h_orb : GL (Fin 2) F) * (γ_d' : GL (Fin 2) F)⁻¹) * (γ_d' : GL (Fin 2) F)
    rw [inv_mul_cancel_right]
  let γ_c := classCrossMat P p 𝔫 c; let γ_c' := classCrossMat P p 𝔫 c'
  obtain ⟨lam_c, hlam_c_pos, hγ_c_eq⟩ := classCrossMat_totPos_decomp P p 𝔫 c
  obtain ⟨lam_c', hlam_c'_pos, hγ_c'_raw⟩ := classCrossMat_totPos_decomp P p 𝔫 c'
  have hγ_c'_eq : γ_c' = Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c' * r_q' * (g_d1 : GL (Fin 2) F) := by
    dsimp only [γ_c', r_q', g_d1]
    change classCrossMat P p 𝔫 c' = _ * _ * orbDiaMat U c₀ 1
    have hrep : orbitRep P 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c')) (orbitQOfClass 𝔫 c') =
        orbitRep P 𝔫 (orbitBaseClass 𝔫 o) q' := by rw [ho_c', hq_c']
    have h_orb1 : ∀ {o₁ o₂ : OrbitIndex 𝔫}, o₁ = o₂ →
        orbDiaMat U (orbitBaseClass 𝔫 o₁) 1 = orbDiaMat U (orbitBaseClass 𝔫 o₂) 1 := by
      rintro _ _ rfl; rfl
    rw [hrep, h_orb1 ho_c'] at hγ_c'_raw
    exact hγ_c'_raw
  let μ : Fˣ := lam_c'⁻¹ * (a : Fˣ) * lam_c
  have hμ_inv_pos : NumberField.IsTotallyPositive ((μ⁻¹ : Fˣ) : F) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have h1 := NumberField.isTotallyPositive_iff.mp hlam_c'_pos w hw
    have h2 := NumberField.isTotallyPositive_iff.mp ha_pos w hw
    have h3 := NumberField.isTotallyPositive_iff.mp hlam_c_pos w hw
    dsimp only [μ]; simp only [Units.val_inv_eq_inv_val, Units.val_mul, map_inv₀, map_mul]
    exact inv_pos.mpr (mul_pos (mul_pos (inv_pos.mpr h1) h2) h3)
  have hγ_d'_eq : (γ_d' : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) μ⁻¹ * (γ_c'⁻¹ * γ⁻¹ * γ_c) := by
    have hγ_inv : γ⁻¹ = r_q' * (γ_d : GL (Fin 2) F) * s_gl * r_q⁻¹ := by
      dsimp only [γ]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    have hγc'_inv : γ_c'⁻¹ = (g_d1 : GL (Fin 2) F)⁻¹ * r_q'⁻¹ *
        Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c'⁻¹ := by
      rw [hγ_c'_eq, mul_inv_rev, mul_inv_rev, map_inv, mul_assoc]
    have hγ_c_eq' : γ_c = Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c * r_q * (g_d1 : GL (Fin 2) F) := by
      dsimp only [γ_c, r_q, g_d1]
      change classCrossMat P p 𝔫 c = _ * _ * orbDiaMat U c₀ 1
      simpa only [o, q, c₀] using hγ_c_eq
    have hrel : γ_c'⁻¹ * γ⁻¹ * γ_c =
        Matrix.GeneralLinearGroup.scalar (Fin 2) μ * (γ_d' : GL (Fin 2) F) := by
      rw [hγc'_inv, hγ_inv, hγ_c_eq']
      change ((g_d1 : GL (Fin 2) F)⁻¹ * r_q'⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c'⁻¹) *
          (r_q' * (γ_d : GL (Fin 2) F) * Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) * r_q⁻¹) *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c * r_q * (g_d1 : GL (Fin 2) F)) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (lam_c'⁻¹ * (a : Fˣ) * lam_c) *
          ((g_d1 : GL (Fin 2) F)⁻¹ * (γ_d : GL (Fin 2) F) * (g_d1 : GL (Fin 2) F))
      have hc1 := gl2_scalar_comm lam_c'⁻¹ ((g_d1 : GL (Fin 2) F)⁻¹ * r_q'⁻¹)
      have hc2 := gl2_scalar_comm (a : Fˣ) ((g_d1 : GL (Fin 2) F)⁻¹ * (γ_d : GL (Fin 2) F))
      have hc3 := gl2_scalar_comm lam_c ((g_d1 : GL (Fin 2) F)⁻¹ * (γ_d : GL (Fin 2) F))
      rw [map_mul, map_mul]
      calc ((g_d1 : GL (Fin 2) F)⁻¹ * r_q'⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c'⁻¹) *
            (r_q' * (γ_d : GL (Fin 2) F) * Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) * r_q⁻¹) *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c * r_q * (g_d1 : GL (Fin 2) F))
          = Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c'⁻¹ *
              (((g_d1 : GL (Fin 2) F)⁻¹ * (r_q'⁻¹ * r_q') * (γ_d : GL (Fin 2) F)) *
                (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) *
                  Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c)) *
              (r_q⁻¹ * r_q) * (g_d1 : GL (Fin 2) F) := by
              have hsw : r_q⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c * (r_q * (g_d1 : GL (Fin 2) F))) =
                  Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c * (r_q⁻¹ * (r_q * (g_d1 : GL (Fin 2) F))) := by
                rw [← mul_assoc, ← gl2_scalar_comm lam_c r_q⁻¹, mul_assoc]
              rw [← hc1]; simp only [mul_assoc]; rw [hsw]
        _ = Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c'⁻¹ *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ) * Matrix.GeneralLinearGroup.scalar (Fin 2) lam_c) *
              ((g_d1 : GL (Fin 2) F)⁻¹ * (γ_d : GL (Fin 2) F) * (g_d1 : GL (Fin 2) F)) := by
              rw [inv_mul_cancel, mul_one, inv_mul_cancel, mul_one,
                ← mul_assoc ((g_d1 : GL (Fin 2) F)⁻¹ * (γ_d : GL (Fin 2) F)),
                ← hc2, mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) (a : Fˣ)), ← hc3]
              simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    rw [hrel, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hpt : orbDiaMat U c₀ (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹ • (γ_c⁻¹ • τ) =
      (α₀ : GL (Fin 2) F) • (γ_c'⁻¹ • (γ⁻¹ • τ)) := by
    change orbDiaMat U c₀ h_orb • (γ_c⁻¹ • τ) = _
    rw [horb_mat, hγ_d'_eq, gl2_mul_smul, scalarGLF_mul_smul]
    congr 1; rw [← gl2_mul_smul, ← gl2_mul_smul]; congr 1; group
  have hs : automorphyFactor 1 γ_c⁻¹ τ *
        automorphyFactor 1 (orbDiaMat U c₀ (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹) (γ_c⁻¹ • τ) *
        (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c'⁻¹ • (γ⁻¹ • τ)))⁻¹ =
      automorphyFactor 1 γ_c'⁻¹ (γ⁻¹ • τ) * automorphyFactor 1 γ⁻¹ τ := by
    have hγc_plus : γ_c ∈ GL2Plus F := classCrossMat_mem_GL2Plus P p 𝔫 c
    have hγc'_plus : γ_c' ∈ GL2Plus F := classCrossMat_mem_GL2Plus P p 𝔫 c'
    have hα₀_plus : (α₀ : GL (Fin 2) F) ∈ GL2Plus F := α₀.2.1
    have hγd'_plus : (γ_d' : GL (Fin 2) F) ∈ GL2Plus F := γ_d'.2.1
    have hsm : (γ_d' : GL (Fin 2) F) • (γ_c⁻¹ • τ) = γ_c'⁻¹ • (γ⁻¹ • τ) := by
      rw [hγ_d'_eq, scalarGLF_mul_smul, ← gl2_mul_smul,
        show γ_c'⁻¹ * γ⁻¹ * γ_c * γ_c⁻¹ = γ_c'⁻¹ * γ⁻¹ by group, gl2_mul_smul]
    change automorphyFactor 1 γ_c⁻¹ τ * automorphyFactor 1 (orbDiaMat U c₀ h_orb) (γ_c⁻¹ • τ) * _ = _
    rw [horb_mat, automorphyFactor_one_mul hα₀_plus hγd'_plus, hsm]
    have hne := automorphyFactor_one_ne_zero hα₀_plus (γ_c'⁻¹ • (γ⁻¹ • τ))
    calc automorphyFactor 1 γ_c⁻¹ τ *
          (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c'⁻¹ • (γ⁻¹ • τ)) *
            automorphyFactor 1 (γ_d' : GL (Fin 2) F) (γ_c⁻¹ • τ)) *
          (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c'⁻¹ • (γ⁻¹ • τ)))⁻¹
        = (automorphyFactor 1 (γ_d' : GL (Fin 2) F) (γ_c⁻¹ • τ) * automorphyFactor 1 γ_c⁻¹ τ) *
          (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c'⁻¹ • (γ⁻¹ • τ)) *
            (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_c'⁻¹ • (γ⁻¹ • τ)))⁻¹) := by ring
      _ = automorphyFactor 1 ((γ_d' : GL (Fin 2) F) * γ_c⁻¹) τ := by
            rw [mul_inv_cancel₀ hne, mul_one, ← automorphyFactor_one_mul hγd'_plus (inv_mem hγc_plus)]
      _ = automorphyFactor 1 (Matrix.GeneralLinearGroup.scalar (Fin 2) μ⁻¹ * (γ_c'⁻¹ * γ⁻¹)) τ := by
            rw [hγ_d'_eq, show Matrix.GeneralLinearGroup.scalar (Fin 2) μ⁻¹ *
              (γ_c'⁻¹ * γ⁻¹ * γ_c) * γ_c⁻¹ =
              Matrix.GeneralLinearGroup.scalar (Fin 2) μ⁻¹ * (γ_c'⁻¹ * γ⁻¹) by group]
      _ = automorphyFactor 1 (Matrix.GeneralLinearGroup.scalar (Fin 2) μ⁻¹) ((γ_c'⁻¹ * γ⁻¹) • τ) *
            automorphyFactor 1 (γ_c'⁻¹ * γ⁻¹) τ :=
            automorphyFactor_one_mul (scalarGLF_mem_GL2Plus μ⁻¹)
              (mul_mem (inv_mem hγc'_plus) (inv_mem hγ_plus)) τ
      _ = automorphyFactor 1 γ_c'⁻¹ (γ⁻¹ • τ) * automorphyFactor 1 γ⁻¹ τ := by
            rw [automorphyFactor_one_scalar_totPos μ⁻¹ hμ_inv_pos, one_mul,
              automorphyFactor_one_mul (inv_mem hγc'_plus) (inv_mem hγ_plus) τ]
  obtain ⟨hη, hfib⟩ := eval_trueCoverLin_on_sheet P p 𝔫 c c' ho_c'.symm τ (γ⁻¹ • τ) g hq'_eq
    α₀ hα₀ hpt (automorphyFactor 1 γ⁻¹ τ) hs
  exact ⟨g, hg_dia, hη, hfib⟩

end DiamondEquivariance

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
