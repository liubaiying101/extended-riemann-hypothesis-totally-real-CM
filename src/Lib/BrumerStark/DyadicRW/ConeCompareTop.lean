module

public import Lib.BrumerStark.DyadicRW.ConeCompareBasic
public import Lib.BrumerStark.DyadicRW.DyRichData1

/-!
# Comparison Map `DyadicCone → ∇` (Top Part)

For an enriched Ritter–Weiss diagram `rd : RichDiagram F H S T C` (whose finite splitting maps are
those of `C`), constructs the `ℤ[G]`-linear map `coneKerToNabla rd : coneKer F H S → ∇`, sending
`(y, b)` to the class of `ι_S(b) + γ(vToW(x))` for any `x` with `θ(x) = y`.

* `coneSToB`: the inclusion `ℤ[G]^S → B = ∏_{S_∞ ⊔ S'} ℤ[G]`.
* `liftDom`, `liftToCone`, `liftToB`, `liftToNabla`: the auxiliary lift construction.
* `coneKerToNabla`, `coneKerToNabla_liftToCone`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

section SToB

variable (F H)

open Classical in
/-- Components of the inclusion `ℤ[G]^S → ∏_{S_∞ ⊔ S'} ℤ[G]`. -/
def coneSToBFun (S S' : Finset (HeightOneSpectrum (𝓞 F))) (b : S → MonoidAlgebra ℤ (GalG F H)) :
    InfinitePlace F ⊕ S' → MonoidAlgebra ℤ (GalG F H)
  | .inl _ => 0
  | .inr v => if h : v.1 ∈ S then b ⟨v.1, h⟩ else 0

/-- The `ℤ[G]`-linear inclusion `ℤ[G]^S → B = ∏_{S_∞ ⊔ S'} ℤ[G]`. -/
def coneSToB (S S' : Finset (HeightOneSpectrum (𝓞 F))) :
    (S → MonoidAlgebra ℤ (GalG F H)) →ₗ[MonoidAlgebra ℤ (GalG F H)] (smoothB F H S').ρ.asModule :=
  dyr_piLeftRegularAsModuleEquiv.symm.toLinearMap ∘ₗ
    { toFun := coneSToBFun F H S S'
      map_add' := fun b₁ b₂ ↦ funext fun i ↦ by
        rcases i with _ | v
        · simp [coneSToBFun]
        · simp only [coneSToBFun, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun r b ↦ funext fun i ↦ by
        rcases i with _ | v
        · simp [coneSToBFun]
        · simp only [coneSToBFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp }

omit [NumberField F] [NumberField H] [IsGalois F H] in
theorem coneSToB_apply (S S' : Finset (HeightOneSpectrum (𝓞 F)))
    (b : S → MonoidAlgebra ℤ (GalG F H)) (i : InfinitePlace F ⊕ S') :
    ((smoothB F H S').ρ.asModuleEquiv (coneSToB F H S S' b)) i = coneSToBFun F H S S' b i := rfl

omit [NumberField F] [NumberField H] [IsGalois F H] in
open Classical in
theorem coneSToB_single_self (S S' : Finset (HeightOneSpectrum (𝓞 F))) (hSS' : S ⊆ S') (v : S)
    (r : MonoidAlgebra ℤ (GalG F H)) :
    ((smoothB F H S').ρ.asModuleEquiv (coneSToB F H S S' (Pi.single v r))) (.inr ⟨v.1, hSS' v.2⟩) =
      r := by
  classical
  rw [coneSToB_apply]; simp only [coneSToBFun, v.2, ↓reduceDIte]
  exact Pi.single_eq_same (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v r

omit [NumberField F] [NumberField H] [IsGalois F H] in
open Classical in
theorem coneSToB_single_ne (S S' : Finset (HeightOneSpectrum (𝓞 F))) (hSS' : S ⊆ S') (v : S)
    (r : MonoidAlgebra ℤ (GalG F H)) (i : InfinitePlace F ⊕ S') (hi : i ≠ .inr ⟨v.1, hSS' v.2⟩) :
    ((smoothB F H S').ρ.asModuleEquiv (coneSToB F H S S' (Pi.single v r))) i = 0 := by
  classical
  rw [coneSToB_apply]
  rcases i with _ | w
  · rfl
  · simp only [coneSToBFun]
    split_ifs with h
    · refine Pi.single_eq_of_ne (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) (fun e ↦ hi ?_) r
      rw [Sum.inr.injEq]; exact Subtype.ext (show w.1 = v.1 from congrArg Subtype.val e)
    · rfl

theorem θB_coneSToB {S S' : Finset (HeightOneSpectrum (𝓞 F))} {hSS' : S ⊆ S'}
    {wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v}
    {wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }}
    (bot : RichBottomData F H S S' hSS' wInf wFin) (b : S → MonoidAlgebra ℤ (GalG F H)) :
    bot.θB.hom ((smoothB F H S').ρ.asModuleEquiv (coneSToB F H S S' b)) = ∑ v, b v := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single b, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ bot.θB_inr_single v (b v) _
    (coneSToB_single_self F H S S' hSS' v (b v)) fun i hi ↦ coneSToB_single_ne F H S S' hSS' v _ i hi

end SToB

section Lift

variable {S T : Finset (HeightOneSpectrum (𝓞 F))} {C : DyadicPlaceChoice F H}
  (rd : RichDiagram F H S T C)

/-- The global module `V = V₀ ⊞ J_rest` of `rd`. -/
abbrev RichDiagram.V : Rep ℤ (GalG F H) := smoothV F H T rd.top.S' rd.top.wInf C.wFin

/-- The local-to-global map `θ : V ⟶ 𝔒` of `rd`. -/
abbrev RichDiagram.θ : rd.V ⟶ globalSplittingModule F H :=
  richθ F H S T rd.top.S' rd.top.wInf C.wFin rd.top.ψInf C.ψ

/-- The projection `V ⟶ W` of `rd`. -/
abbrev RichDiagram.vToW : rd.V ⟶ smoothW F H S rd.top.S' rd.top.wInf C.wFin :=
  richVToW F H S T rd.top.S' rd.top.wInf C.wFin

/-- `(x, b) ↦ (θ x, b)`. -/
def liftAmbient : rd.V.ρ.asModule × (S → MonoidAlgebra ℤ (GalG F H)) →ₗ[MonoidAlgebra ℤ (GalG F H)]
    coneAmbient F H S :=
  LinearMap.prodMap (repHomAsLinear rd.θ) LinearMap.id

/-- Pairs `(x, b)` with `(θ x, b) ∈ coneKer`. -/
def liftDom : Submodule (MonoidAlgebra ℤ (GalG F H))
    (rd.V.ρ.asModule × (S → MonoidAlgebra ℤ (GalG F H))) :=
  (coneKer F H S).comap (liftAmbient rd)

/-- `liftDom → coneKer`, `(x, b) ↦ (θ x, b)`. -/
def liftToCone : liftDom rd →ₗ[MonoidAlgebra ℤ (GalG F H)] coneKer F H S :=
  (liftAmbient rd).restrict fun _ h ↦ h

theorem liftToCone_coe (p : liftDom rd) :
    (liftToCone rd p : coneAmbient F H S) = (repHomAsLinear rd.θ p.1.1, p.1.2) := rfl

theorem liftToCone_surjective : Function.Surjective (liftToCone rd) := by
  intro z
  have := rd.top.epi_θ
  obtain ⟨x, hx⟩ := repHomAsLinear_surjective rd.θ z.1.1
  refine ⟨⟨(x, z.1.2), ?_⟩, Subtype.ext ?_⟩
  · change liftAmbient rd (x, z.1.2) ∈ coneKer F H S
    have h : liftAmbient rd (x, z.1.2) = z.1 := Prod.ext hx rfl
    rw [h]; exact z.2
  · exact Prod.ext hx rfl

/-- `(x, b) ↦ ι_S(b) + γ(vToW x) ∈ B`. -/
def liftToB : rd.V.ρ.asModule × (S → MonoidAlgebra ℤ (GalG F H)) →ₗ[MonoidAlgebra ℤ (GalG F H)]
    (smoothB F H rd.top.S').ρ.asModule :=
  coneSToB F H S rd.top.S' ∘ₗ LinearMap.snd _ _ _ +
    repHomAsLinear (rd.vToW ≫ rd.bot.γ) ∘ₗ LinearMap.fst _ _ _

theorem θB_vToW_γ (x : rd.V.ρ.asModule) :
    repHomAsLinear rd.bot.θB (repHomAsLinear (rd.vToW ≫ rd.bot.γ) x) =
      splittingToGroupRing F H (repHomAsLinear rd.θ x) := by
  rw [← repHomAsLinear_comp_apply, Category.assoc, rd.bot.comm_γ, ← Category.assoc,
    rd.top.comm_W, Category.assoc]; rfl

theorem liftToB_mem_ker (p : liftDom rd) :
    liftToB rd p.1 ∈ LinearMap.ker (repHomAsLinear rd.bot.θB) := by
  have hp : coneDiff₁ F H S (liftAmbient rd p.1) = 0 := p.2
  rw [LinearMap.mem_ker]
  simp only [liftToB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, map_add]
  rw [θB_vToW_γ]
  have h1 : (repHomAsLinear rd.bot.θB (coneSToB F H S rd.top.S' p.1.2) :
      MonoidAlgebra ℤ (GalG F H)) = ∑ v, p.1.2 v := θB_coneSToB F H rd.bot p.1.2
  rw [h1]; exact (add_comm _ _).trans hp

/-- `liftDom → ker θB`, `(x, b) ↦ ι_S(b) + γ(vToW x)`. -/
def liftToKerB : liftDom rd →ₗ[MonoidAlgebra ℤ (GalG F H)] LinearMap.ker (repHomAsLinear rd.bot.θB) :=
  LinearMap.codRestrict _ (liftToB rd ∘ₗ (liftDom rd).subtype) fun p ↦ liftToB_mem_ker rd p

/-- `liftDom → ∇`, `(x, b) ↦ [ι_S(b) + γ(vToW x)]`. -/
def liftToNabla : liftDom rd →ₗ[MonoidAlgebra ℤ (GalG F H)] rd.rw.nabla.ρ.asModule :=
  repHomAsLinear rd.rw.bToNabla ∘ₗ repHomAsLinear rd.bθIso.inv ∘ₗ
    (kerAsModuleEquiv rd.bot.θB).symm.toLinearMap ∘ₗ liftToKerB rd

theorem liftToNabla_eq (p : liftDom rd) (k : (kernel rd.bot.θB).ρ.asModule)
    (hk : repHomAsLinear (kernel.ι rd.bot.θB) k = liftToB rd p.1) :
    liftToNabla rd p = repHomAsLinear rd.rw.bToNabla (repHomAsLinear rd.bθIso.inv k) := by
  simp only [liftToNabla, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [kerAsModuleEquiv_symm_eq _ _ k hk]

theorem liftToNabla_eq_zero (p : liftDom rd) (h : liftToB rd p.1 = 0) : liftToNabla rd p = 0 := by
  rw [liftToNabla_eq rd p 0 (by rw [map_zero, h]), map_zero, map_zero]

theorem vθ_key : kernel.ι rd.θ ≫ rd.vToW ≫ rd.bot.γ =
    rd.vθIso.inv ≫ rd.rw.vToB ≫ rd.bθIso.hom ≫ kernel.ι rd.bot.θB := by
  rw [← Category.assoc, ← rd.vToW_comm]
  simp only [Category.assoc]
  rw [← rd.wToB_comm, Iso.hom_inv_id_assoc, ← rd.vToWθ_comp_wθToBθ, Category.assoc]

theorem ker_liftToCone_le : LinearMap.ker (liftToCone rd) ≤ LinearMap.ker (liftToNabla rd) := by
  intro p hp
  rw [LinearMap.mem_ker] at hp ⊢
  have h1 : repHomAsLinear rd.θ p.1.1 = 0 := congrArg (fun z : coneKer F H S ↦ z.1.1) hp
  have h2 : p.1.2 = 0 := congrArg (fun z : coneKer F H S ↦ z.1.2) hp
  obtain ⟨k, hk⟩ := (kerAsModuleEquiv rd.θ).surjective ⟨p.1.1, h1⟩
  have hk' : repHomAsLinear (kernel.ι rd.θ) k = p.1.1 := congrArg Subtype.val hk
  refine (liftToNabla_eq rd p (repHomAsLinear (rd.vθIso.inv ≫ rd.rw.vToB ≫ rd.bθIso.hom) k)
    ?_).trans ?_
  · simp only [liftToB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, h2, map_zero, zero_add]
    rw [← hk', ← repHomAsLinear_comp_apply, ← repHomAsLinear_comp_apply, vθ_key]
    simp only [Category.assoc]
  · rw [← repHomAsLinear_comp_apply, ← repHomAsLinear_comp_apply]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, rd.rw.vToB_comp_bToNabla, comp_zero]
    rfl

/-- **The comparison map** `coneKer F H S → ∇`, `(y, b) ↦ [ι_S(b) + γ(vToW x)]` with `θ x = y`. -/
def coneKerToNabla : coneKer F H S →ₗ[MonoidAlgebra ℤ (GalG F H)] rd.rw.nabla.ρ.asModule :=
  (LinearMap.ker (liftToCone rd)).liftQ (liftToNabla rd) (ker_liftToCone_le rd) ∘ₗ
    ((liftToCone rd).quotKerEquivOfSurjective (liftToCone_surjective rd)).symm.toLinearMap

theorem coneKerToNabla_liftToCone (p : liftDom rd) :
    coneKerToNabla rd (liftToCone rd p) = liftToNabla rd p := by
  have h : ((liftToCone rd).quotKerEquivOfSurjective (liftToCone_surjective rd)).symm
      (liftToCone rd p) = Submodule.Quotient.mk p := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [coneKerToNabla, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    Submodule.liftQ_apply]

end Lift

end Lib.BrumerStark.DyadicRW
