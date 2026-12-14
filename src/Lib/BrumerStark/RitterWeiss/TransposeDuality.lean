module

public import Lib.BrumerStark.RitterWeiss.MinusPresentation
public import TauCeti.Algebra.Module.Presentation.Transpose
import Lib.BrumerStark.RitterWeiss.RichSelmerBridge
import Lib.BrumerStark.RitterWeiss.TransposeDualityDual
import Lib.BrumerStark.Selmer.Presentation
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.TotallySplit
import TauCeti.Algebra.Module.AuslanderReiten.BaseChange
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Transpose Duality `(∇_ℓ⁻)^tr ≃ Sel_Σ^T(H)_ℓ⁻` (DK Lemma A.8 & Cor. 6.2)

Identifies the contragredient transpose of the quadratic presentation `minusQuadraticPresentation`
over `R = ℤ_ℓ[G]⁻` with `R ⊗ Sel_Σ^T(H)`:

1. Base change commutes with `PresentationTranspose` for finite projective `ℤ[G]`-modules along
   the `#`-intertwining ring homomorphism `ℤ[G] → R`.
2. Over `ℤ[G]`, the integral transpose `PresentationTranspose #_ℤ (vToBLin F H rd)` is isomorphic
   to `SelmerPresentationModule F H Sram rd.top.S' D.T` (DK Appendix A.4, Lemma A.8, eqs. (154)–(158)).
3. Composing with `selmerToPresentation_bijective` (DK eq. (31)) and base-changing to `R` yields
   `RitterWeissDatum.transposeEquiv`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Base change along `ℤ[G] → R = ℤ_ℓ[G]⁻` commutes with `PresentationTranspose` for a linear map
between finitely generated projective `ℤ[G]`-modules. -/
theorem nonempty_transpose_baseChange {P₀ P₁ : Type} [AddCommGroup P₀]
    [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) P₀] [Module.Finite (MonoidAlgebra ℤ (H ≃ₐ[F] H)) P₀]
    [Module.Projective (MonoidAlgebra ℤ (H ≃ₐ[F] H)) P₀]
    [AddCommGroup P₁] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) P₁]
    [Module.Finite (MonoidAlgebra ℤ (H ≃ₐ[F] H)) P₁]
    [Module.Projective (MonoidAlgebra ℤ (H ≃ₐ[F] H)) P₁]
    (f : P₁ →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] P₀) :
    Nonempty (PresentationTranspose
        (minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H))
        (f.baseChange (ellMinusGroupRing F H ℓ)) ≃ₗ[ellMinusGroupRing F H ℓ]
      ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        PresentationTranspose (groupRingInvolution ℤ (H ≃ₐ[F] H)) f) := by
  let A := MonoidAlgebra ℤ (H ≃ₐ[F] H); let B := ellMinusGroupRing F H ℓ
  let σA := groupRingInvolution ℤ (H ≃ₐ[F] H)
  let σB := minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)
  have hcomm : ∀ a : A, σB.symm (algebraMap A B a) = algebraMap A B (σA.symm a) := fun a ↦ by
    apply σB.injective
    rw [σB.apply_symm_apply, minusGroupRingInvolution_algebraMap, σA.apply_symm_apply]
  have : RingHomInvPair (σA : A →+* A) (σA.symm : A →+* A) := RingHomInvPair.of_ringEquiv σA
  have : RingHomInvPair (σA.symm : A →+* A) (σA : A →+* A) := RingHomInvPair.of_ringEquiv_symm σA
  have : RingHomInvPair (σB : B →+* B) (σB.symm : B →+* B) := RingHomInvPair.of_ringEquiv σB
  have : RingHomInvPair (σB.symm : B →+* B) (σB : B →+* B) := RingHomInvPair.of_ringEquiv_symm σB
  have : RingHomInvPair (σB.symm.symm : B →+* B) (σB.symm : B →+* B) := RingHomInvPair.of_ringEquiv σB.symm
  have : RingHomInvPair (σB.symm : B →+* B) (σB.symm.symm : B →+* B) := RingHomInvPair.of_ringEquiv_symm σB.symm
  let e₁ := PresentationTranspose.auslanderReitenTransposeEquiv σB (f.baseChange B)
  let e₂ := (TauCeti.AuslanderReitenTranspose.baseChangeEquiv B f).symm
  let e₃ := tensorSemilinearEquiv hcomm (PresentationTranspose.auslanderReitenTransposeEquiv σA f).symm
  refine ⟨{ __ := (e₁.toAddEquiv.trans e₂.toAddEquiv).trans e₃.toAddEquiv, map_smul' := fun b x ↦ ?_ }⟩
  change e₃ (e₂ (e₁ (b • x))) = b • e₃ (e₂ (e₁ x))
  rw [map_smulₛₗ e₁, map_smul e₂, map_smulₛₗ e₃]
  simp [σB.symm_apply_apply]

/-- **DK Lemma A.8 (integral form)**: the contragredient transpose of `Vθ → Bθ` over `ℤ[G]` is
isomorphic to the finite-unit Selmer presentation `SelmerPresentationModule F H Sram rd.top.S' D.T`. -/
theorem nonempty_integralTranspose_selmerPres (D : DKSData ℓ F H)
    {C : PlaceChoice F H}
    (Sram : Finset (HeightOneSpectrum (𝓞 F))) (hSram : IsRamifiedPrimeSet F H Sram)
    (rd : RichDiagram F H Sram D.T C) :
    Nonempty (PresentationTranspose (groupRingInvolution ℤ (H ≃ₐ[F] H)) (vToBLin F H rd)
      ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerPresentationModule F H Sram rd.top.S' D.T) := by
  have hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ Sram →
      Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := fun v hv ↦ not_not.mp ((hSram v).not.mp hv)
  obtain ⟨br⟩ := exists_richSelmerBridge F H hS_ram rd
  let A := MonoidAlgebra ℤ (H ≃ₐ[F] H); let σ := groupRingInvolution ℤ (H ≃ₐ[F] H)
  let eV := contragredientIntDualEquiv F H rd.rw.Vθ; let eB := contragredientIntDualEquiv F H rd.rw.Bθ
  let eVM := (contragredientIntDualRep F H rd.rw.Vθ).asModuleEquiv
  have hcomp : (dualIntHom F H rd.rw.vToB).comp eB.toLinearMap =
      eV.toLinearMap.comp (ContragredientDual.map σ (vToBLin F H rd)) :=
    LinearMap.ext fun Φ ↦ eVM.injective (AddMonoidHom.ext fun x ↦ by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eV, eB, eVM]
      rw [dualIntHom_apply, contragredientIntDualEquiv_apply, contragredientIntDualEquiv_apply,
        ContragredientDual.map_apply]; rfl)
  have hrange_eq : (LinearMap.range (ContragredientDual.map σ (vToBLin F H rd))).map
      eV.toLinearMap = LinearMap.range (dualIntHom F H rd.rw.vToB) := by
    rw [← LinearMap.range_comp, ← hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eB)]
  have : Module.Free ℤ (degreeZeroPlacesRep F H Sram).V := Submodule.free_of_isPrincipalIdealRing _
  have hwB_surj : Function.Surjective (dualIntHom F H rd.wθToBθ) :=
    dualIntHom_surjective_of_shortExact F H rd.shortExact_wθ_bθ_X
  have hrange_vW : LinearMap.range (dualIntHom F H rd.rw.vToB) =
      LinearMap.range (dualIntHom F H rd.vToWθ) := by
    have hvB : dualIntHom F H rd.rw.vToB = (dualIntHom F H rd.vToWθ).comp (dualIntHom F H rd.wθToBθ) :=
      LinearMap.ext fun y ↦ eVM.injective (AddMonoidHom.ext fun m ↦ by
        dsimp only [LinearMap.comp_apply, eVM]
        rw [dualIntHom_apply, dualIntHom_apply, dualIntHom_apply, ← rd.vToWθ_comp_wθToBθ]; rfl)
    rw [hvB, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hwB_surj)]
  let uRep := smoothSUnitsRep F H rd.top.S' D.T
  let eU := (contragredientIntDualRep F H uRep).asModuleEquiv
  have hu'_surj : Function.Surjective (dualIntHom F H br.u'ToVθ) := by
    have := br.free_W'θ
    exact dualIntHom_surjective_of_shortExact F H br.u'V_W'_shortExact
  let eqU := smoothSUnitsEquiv F H rd.top.S' D.T
  let eU' : uRep.V ≃+ Additive (Lib.BrumerStark.smoothSUnits F H rd.top.S' D.T) := eqU.toAdditive
  let eSP := (selmerPresentationRep F H Sram rd.top.S' D.T).asModuleEquiv
  let q : (contragredientIntDualRep F H uRep).asModule →ₗ[A]
      SelmerPresentationModule F H Sram rd.top.S' D.T :=
    monoidAlgebraLinearMap
      { toFun := fun y ↦ eSP.symm (QuotientAddGroup.mk ((eU y).comp eU'.symm.toAddMonoidHom))
        map_zero' := eSP.injective (by simp)
        map_add' := fun _ _ ↦ eSP.injective (by
          simp only [map_add, LinearEquiv.apply_symm_apply, AddMonoidHom.add_comp,
            QuotientAddGroup.mk_add]) }
      fun g y ↦ by
        apply eSP.injective
        change eSP (eSP.symm (QuotientAddGroup.mk ((eU (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g • y)).comp
            eU'.symm.toAddMonoidHom))) =
          eSP (MonoidAlgebra.of ℤ (H ≃ₐ[F] H) g • eSP.symm (QuotientAddGroup.mk ((eU y).comp
            eU'.symm.toAddMonoidHom)))
        rw [eSP.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
          Representation.asAlgebraHom_single_one, Representation.asModuleEquiv_map_smul,
          Representation.asAlgebraHom_single_one, eSP.apply_symm_apply]
        exact congrArg QuotientAddGroup.mk (AddMonoidHom.ext fun u ↦
          congrArg (eU y) (Additive.toMul.injective (Subtype.ext rfl)))
  have hq_surj : Function.Surjective q := fun z ↦ by
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (eSP z)
    refine ⟨eU.symm (φ.comp eU'.toAddMonoidHom), eSP.injective ?_⟩
    change QuotientAddGroup.mk ((eU (eU.symm _)).comp eU'.symm.toAddMonoidHom) = eSP z
    rw [eU.apply_symm_apply, ← hφ]
    exact congrArg QuotientAddGroup.mk (AddMonoidHom.ext fun u ↦ congrArg φ (eU'.apply_symm_apply u))
  let π := q.comp (dualIntHom F H br.u'ToVθ)
  have hker_π : LinearMap.ker π = LinearMap.range (dualIntHom F H rd.vToWθ) := by
    ext Φ; rw [LinearMap.mem_ker, LinearMap.mem_range]; constructor
    · intro hΦ
      have hmem : (eU (dualIntHom F H br.u'ToVθ Φ)).comp eU'.symm.toAddMonoidHom ∈
          divisorFunctionalsOnSUnits F H Sram rd.top.S' D.T := by
        have h0 := congrArg eSP hΦ
        change eSP (eSP.symm (QuotientAddGroup.mk
          ((eU (dualIntHom F H br.u'ToVθ Φ)).comp eU'.symm.toAddMonoidHom))) = eSP 0 at h0
        rw [eSP.apply_symm_apply, map_zero] at h0; exact (QuotientAddGroup.eq_zero_iff _).mp h0
      obtain ⟨ψ, hψ⟩ := (br.range_dual_u'vToWθ _).1 hmem
      let eW := (contragredientIntDualRep F H rd.Wθ).asModuleEquiv
      have hdiff : ((eVM Φ) - (eVM (dualIntHom F H rd.vToWθ (eW.symm ψ)))).comp
          br.u'ToVθ.hom.toAddMonoidHom = 0 := AddMonoidHom.ext fun u ↦ by
        have hu := hψ (eU' u)
        change (eU (dualIntHom F H br.u'ToVθ Φ)) (eU'.symm (eU' u)) =
          ψ (rd.vToWθ.hom (br.u'ToVθ.hom (eU'.symm (eU' u)))) at hu
        rw [eU'.symm_apply_apply] at hu
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.zero_apply,
          sub_eq_zero, dualIntHom_apply, eVM, eW, LinearEquiv.apply_symm_apply]
        exact hu
      obtain ⟨ψ', hψ'⟩ := dual_factor_of_exact_surjective br.u'ToVθ.hom.toAddMonoidHom
        (rd.vToWθ ≫ br.wθToW'θ).hom.toAddMonoidHom
        ((Rep.epi_iff_surjective _).1 br.u'V_W'_shortExact.epi_g)
        ((Rep.exact_iff_function_exact _).1 br.u'V_W'_shortExact.exact) _ hdiff
      refine ⟨eW.symm (ψ + ψ'.comp br.wθToW'θ.hom.toAddMonoidHom),
        eVM.injective (AddMonoidHom.ext fun v ↦ ?_)⟩
      have hv := DFunLike.congr_fun hψ' v
      change ψ' (br.wθToW'θ.hom (rd.vToWθ.hom v)) =
        eVM Φ v - eVM (dualIntHom F H rd.vToWθ (eW.symm ψ)) v at hv
      rw [dualIntHom_apply, eW.apply_symm_apply] at hv
      change ψ (rd.vToWθ.hom v) + ψ' (br.wθToW'θ.hom (rd.vToWθ.hom v)) = eVM Φ v; linarith
    · rintro ⟨y, rfl⟩
      apply eSP.injective; rw [map_zero]
      change QuotientAddGroup.mk ((eU (dualIntHom F H br.u'ToVθ
        (dualIntHom F H rd.vToWθ y))).comp eU'.symm.toAddMonoidHom) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact (br.range_dual_u'vToWθ _).2 ⟨(contragredientIntDualRep F H rd.Wθ).asModuleEquiv y,
        fun u ↦ by dsimp only [AddMonoidHom.comp_apply, eU]; rw [dualIntHom_apply, dualIntHom_apply]; rfl⟩
  exact ⟨(Submodule.Quotient.equiv _ (LinearMap.range (dualIntHom F H rd.vToWθ)) eV
      (hrange_eq.trans hrange_vW)).trans
    ((Submodule.quotEquivOfEq _ _ hker_π.symm).trans
      (π.quotKerEquivOfSurjective (hq_surj.comp hu'_surj)))⟩

/-- **DK `(P3)` / Lemma A.8**: the transpose of `minusQuadraticPresentation` over `R = ℤ_ℓ[G]⁻` is
`R`-linearly isomorphic to `R ⊗ Sel_Σ^T(H)`. -/
theorem nonempty_transposeEquiv (D : DKSData ℓ F H)
    {C : PlaceChoice F H}
    (Sram : Finset (HeightOneSpectrum (𝓞 F))) (hSram : IsRamifiedPrimeSet F H Sram)
    (rd : RichDiagram F H Sram D.T C) :
    Nonempty (PresentationTranspose
        (minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H))
        (Matrix.toLin' (minusQuadraticPresentation ℓ F H D Sram hSram rd).rel)
      ≃ₗ[ellMinusGroupRing F H ℓ]
        ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          SelmerModule F H Sram D.T) := by
  let A := MonoidAlgebra ℤ (H ≃ₐ[F] H); let R := ellMinusGroupRing F H ℓ
  let σR := minusGroupRingInvolution ℤ_[ℓ] (H ≃ₐ[F] H) (cmConjAut F H) (cmConjAut_mul_self F H)
  let b₁ := basisVθMinus ℓ F H D Sram hSram rd; let b₀ := basisBθMinus ℓ F H D Sram rd
  let fR := (vToBLin F H rd).baseChange R
  have hrel_entry (a b : Fin rd.bot.rankB) :
      (minusQuadraticPresentation ℓ F H D Sram hSram rd).rel a b = b₀.repr (fR (b₁ b)) a := by
    dsimp only [minusQuadraticPresentation]
    erw [QuadraticPresentation.ofExact_rel, LinearMap.toMatrix_apply]
  have hcomm : b₀.equivFun.toLinearMap ∘ₗ fR =
      Matrix.toLin' (minusQuadraticPresentation ℓ F H D Sram hSram rd).rel ∘ₗ
        b₁.equivFun.toLinearMap :=
    b₁.ext fun i ↦ funext fun j ↦ by
      change b₀.repr (fR (b₁ i)) j =
        ∑ k : Fin rd.bot.rankB, (minusQuadraticPresentation ℓ F H D Sram hSram rd).rel j k *
          (b₁.repr (b₁ i)) k
      rw [Module.Basis.repr_self, Finset.sum_eq_single i
        (fun k _ hk ↦ by simp [hk.symm]) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
        Finsupp.single_eq_same, mul_one, hrel_entry]
  let e₀ := (PresentationTranspose.congr σR b₁.equivFun b₀.equivFun hcomm).symm
  have : Module.Finite A rd.rw.Bθ.ρ.asModule := Module.Finite.of_basis rd.basisBθ
  have : Module.Projective A rd.rw.Bθ.ρ.asModule := rd.rw.proj_Bθ
  have : Module.Finite A rd.rw.Vθ.ρ.asModule :=
    letI := rd.rw.Vθ.hV1
    letI : AddGroup.FG rd.rw.Vθ.V := Module.Finite.iff_addGroup_fg.mp
      (by convert rd.rw.fg_Vθ; exact Subsingleton.elim _ _)
    have h2 : AddGroup.FG rd.rw.Vθ.ρ.asModule := AddGroup.fg_of_surjective
      (f := rd.rw.Vθ.ρ.asModuleEquiv.symm.toAddMonoidHom) rd.rw.Vθ.ρ.asModuleEquiv.symm.surjective
    have : Module.Finite ℤ rd.rw.Vθ.ρ.asModule := Module.Finite.iff_addGroup_fg.mpr h2
    Module.Finite.of_restrictScalars_finite ℤ A rd.rw.Vθ.ρ.asModule
  have : Module.Projective A rd.rw.Vθ.ρ.asModule := projective_Vθ ℓ F H D Sram rd
  obtain ⟨e₁⟩ := nonempty_transpose_baseChange ℓ F H (vToBLin F H rd)
  obtain ⟨e₂⟩ := nonempty_integralTranspose_selmerPres ℓ F H D Sram hSram rd
  have htriv : Subsingleton (RayClassGroupS F H rd.top.S' D.T) := ⟨fun a b ↦ by
    obtain ⟨ca, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨cb, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.mpr (rd.top.hray ▸ Subgroup.mem_top _)⟩
  let eSel : SelmerModule F H Sram D.T ≃ₗ[A] SelmerPresentationModule F H Sram rd.top.S' D.T :=
    LinearEquiv.ofBijective (selmerToPresentation F H Sram rd.top.S' D.T)
      (selmerToPresentation_bijective F H Sram rd.top.S' D.T rd.top.hSS' rd.top.hS'T htriv)
  exact ⟨((e₀.trans e₁).trans (e₂.baseChange A R _ _)).trans (eSel.symm.baseChange A R _ _)⟩

end Lib.BrumerStark.RitterWeiss
