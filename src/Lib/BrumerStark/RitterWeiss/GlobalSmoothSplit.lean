module

public import Lib.BrumerStark.RitterWeiss.GlobalCoind
public import Lib.BrumerStark.RitterWeiss.GlobalPlaceLattice
public import Lib.BrumerStark.RitterWeiss.GlobalRepAlgebra
public import Lib.BrumerStark.RitterWeiss.GlobalSmoothRest
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Direct-Sum Decomposition of `(S₀, T)`-Smoothed Ideles (Part 1)

Defines the local/rest decomposition pieces `placeDecomp`, `smoothJLoc`, `smoothJ0`, `smoothJRest`,
the forward/inverse maps `smoothFwdJ0`, `smoothInvJ0`, and proves the left-inverse identity
`smoothIdelesDecomp_hom_inv`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AdeleGaloisAction Pointwise AdicCompletionExtension TensorProduct

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

attribute [local instance] instMulDistribMulActionSmoothIdelesAux

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [IsGalois F H]

omit [NumberField F] [NumberField H] [IsGalois F H] in
/-- Helper instance giving `w.1.LiesOver v` from `InfPlaceOver F H v`. -/
lemma infPlaceOver_liesOver {v : InfinitePlace F} (w : InfPlaceOver F H v) : w.1.LiesOver v :=
  ⟨by ext x; exact congrArg (fun u : InfinitePlace F ↦ u x) w.2⟩

/-- Decomposition subgroup at each place in `InfinitePlace F ⊕ S'`. -/
abbrev placeDecomp (S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    InfinitePlace F ⊕ S' → Subgroup (GalG F H)
  | .inl v => MulAction.stabilizer (GalG F H) (wInf v).1
  | .inr v => MulAction.stabilizer (GalG F H) (wFin v.1).1.asIdeal

open Classical in
/-- Local idele factor at `i ∈ InfinitePlace F ⊕ S'` for `(S₀, T)`-smoothed ideles. -/
def smoothJLoc (S₀ S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') : Rep ℤ (placeDecomp F H S' wInf wFin i) :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      infiniteDecompositionUnitsRep (K := F) (L := H) v (wInf v).1
  | .inr v =>
      letI := (wFin v.1).2
      if v.1 ∈ S₀ then decompositionUnitsRep (K := F) (L := H) v.1 (wFin v.1).1
      else decompositionIntegralUnitsRep (K := F) (L := H) v.1 (wFin v.1).1

/-- Product of coinduced local factors over `InfinitePlace F ⊕ S'`. -/
abbrev smoothJ0 (S₀ S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Rep ℤ (GalG F H) :=
  Rep.pi fun i : InfinitePlace F ⊕ S' ↦
    Rep.coind (placeDecomp F H S' wInf wFin i).subtype (smoothJLoc F H S₀ S' wInf wFin i)

/-- Product of semilocal unit filtrations outside `S'`. -/
abbrev smoothJRest (T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    Rep ℤ (GalG F H) :=
  Rep.pi fun v : { v : HeightOneSpectrum (𝓞 F) // v ∉ S' } ↦
    semilocalUnitFiltrationRep F H v.1 (expOf F H T wFin v.1)

open Classical in
def smoothLocToSmooth (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F))) (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    smoothJLoc F H S₀ S' wInf wFin i ⟶
      Rep.res (placeDecomp F H S' wInf wFin i).subtype (smoothIdelesRepAux F H S₀ T) :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      infLocalToSmooth F H S₀ T v (wInf v).1
  | .inr v =>
      letI := (wFin v.1).2
      if hv : v.1 ∈ S₀ then
        (eqToHom (by simp [smoothJLoc, hv])) ≫
          finLocalToSmooth F H S₀ T hv (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1
      else
        (eqToHom (by simp [smoothJLoc, hv])) ≫
          finIntegralToSmooth F H S₀ T (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1

open Classical in
def smoothToLoc (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (i : InfinitePlace F ⊕ S') :
    Rep.res (placeDecomp F H S' wInf wFin i).subtype (smoothIdelesRepAux F H S₀ T) ⟶
      smoothJLoc F H S₀ S' wInf wFin i :=
  match i with
  | .inl v =>
      letI := infPlaceOver_liesOver F H (wInf v)
      smoothToInfUnits F H S₀ T v (wInf v).1
  | .inr v =>
      letI := (wFin v.1).2
      if hv : v.1 ∈ S₀ then
        smoothToFinUnits F H S₀ T v.1 (wFin v.1).1 ≫ (eqToHom (by simp [smoothJLoc, hv]))
      else
        smoothToFinIntegral F H S₀ T hv (wFin v.1).1 ≫ (eqToHom (by simp [smoothJLoc, hv]))

def smoothFwdJ0 (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothIdelesRepAux F H S₀ T ⟶ smoothJ0 F H S₀ S' wInf wFin :=
  Rep.piLift fun i ↦ Rep.resCoindToHom _ _ _ (smoothToLoc F H S₀ T S' wInf wFin i)

def smoothInvJ0 (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F))) (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    smoothJ0 F H S₀ S' wInf wFin ⟶ smoothIdelesRepAux F H S₀ T :=
  sumPi F H _ fun i ↦ coindCounit F H (smoothLocToSmooth F H S₀ T S' hS'T wInf wFin i)

omit [IsGalois F H] in
lemma smoothToInfUnits_apply_toMul (S₀ T : Finset (HeightOneSpectrum (𝓞 F)))
    (v : InfinitePlace F) (w : InfinitePlace H) [hw : w.LiesOver v]
    (x : (smoothIdelesRepAux F H S₀ T).V) :
    Additive.toMul (α := w.Completionˣ) ((smoothToInfUnits F H S₀ T v w).hom x) =
      w.ideleInfiniteCoord (Rep.toAdditive x).toMul.1 := by
  apply Units.ext
  change ((Additive.toMul (α := w.Completionˣ) (((GlobalNumberFields.infiniteSemilocalUnitsToCoind v w).hom
    ((idelesToInfSemilocal F H v).hom ((smoothSIdelesToIdelesAux F H S₀ T).hom x))).val 1) : w.Completionˣ) : w.Completion) = _
  erw [GlobalNumberFields.infiniteSemilocalUnitsToCoind_apply]; rw [map_one, AlgEquiv.one_apply]
  erw [coe_idelesToInfSemilocal_hom_apply]; rw [GlobalNumberFields.infiniteSemilocalEquiv_infiniteAdeleSemilocalHom]
  exact (InfinitePlace.coe_ideleInfiniteCoord w _).symm

omit [IsGalois F H] in
lemma smoothToFinUnits_apply_toMul (S₀ T : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) [hw : w.asIdeal.LiesOver v.asIdeal]
    (x : (smoothIdelesRepAux F H S₀ T).V) :
    Additive.toMul (α := (w.adicCompletion H)ˣ) ((smoothToFinUnits F H S₀ T v w).hom x) =
      w.ideleFiniteCoord (Rep.toAdditive x).toMul.1 := by
  apply Units.ext
  change (Additive.toMul (α := (w.adicCompletion H)ˣ) (((semilocalUnitsToCoind v w).hom
    ((idelesToFinSemilocal F H v).hom ((smoothSIdelesToIdelesAux F H S₀ T).hom x))).val 1) : w.adicCompletion H) = _
  erw [TauCeti.semilocalUnitsToCoind_apply]; rw [map_one, AlgEquiv.one_apply]
  change v.adicCompletionSemilocalEquiv F (𝓞 H) H
    (TauCeti.finiteIdeleSemilocalHom H v (IdeleGroup.toFiniteIdele (𝓞 H) H x.toMul.1)) ⟨w, hw⟩ = _
  rw [TauCeti.semilocalEquiv_finiteIdeleSemilocalHom, IdeleGroup.coe_toFiniteIdele,
    ← HeightOneSpectrum.coe_ideleFiniteCoord]; rfl

/-- Extracts the underlying idele from an element of `smoothIdelesRepAux F H S₀ T`. -/
abbrev smoothVal (S₀ T : Finset (HeightOneSpectrum (𝓞 F)))
    (x : (smoothIdelesRepAux F H S₀ T).V) : IdeleGroup (𝓞 H) H :=
  (Rep.toAdditive x).toMul.1

omit [IsGalois F H] in
lemma liesOver_smul_asIdeal {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) (g : GalG F H) : (g • w.asIdeal).LiesOver v.asIdeal := by
  have h := (g • HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 H) v ⟨w, hw⟩).2.2
  rwa [TauCeti.coe_smul_primesOver_ringOfIntegers, HeightOneSpectrum.liesOverEquivPrimesOver_apply] at h

omit [IsGalois F H] in
lemma ideleCoord_sum {α M : Type*} [CommGroup M] (f : IdeleGroup (𝓞 H) H →* M)
    (S₀ T : Finset (HeightOneSpectrum (𝓞 F))) (s : Finset α)
    (u : α → (smoothIdelesRepAux F H S₀ T).V) :
    f (smoothVal F H S₀ T (∑ a ∈ s, u a)) =
      ∏ a ∈ s, f (smoothVal F H S₀ T (u a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, smoothVal, map_zero, toMul_zero, Subgroup.coe_one, map_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, smoothVal, map_add, toMul_add, Subgroup.coe_mul, map_mul, ih]

lemma idele_of_locToSmooth_inr (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS'T : Disjoint S' T) (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (v : S') (m : (smoothJLoc F H S₀ S' wInf wFin (.inr v)).V) :
    ∃ u : ((wFin v.1).1.adicCompletion H)ˣ,
      smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin (.inr v)).hom m) =
        IdeleGroup.ofAdicCompletion (𝓞 H) H (wFin v.1).1 u := by
  classical
  have := (wFin v.1).2
  by_cases hv : v.1 ∈ S₀
  · refine ⟨Additive.toMul (α := ((wFin v.1).1.adicCompletion H)ˣ)
      ((eqToHom (show smoothJLoc F H S₀ S' wInf wFin (.inr v) =
        decompositionUnitsRep (K := F) (L := H) v.1 (wFin v.1).1 by simp [smoothJLoc, hv])).hom m),
      by simp only [smoothLocToSmooth, hv, ↓reduceDIte]; rfl⟩
  · refine ⟨(Additive.toMul (α := TauCeti.unitFiltration ((wFin v.1).1.adicCompletion H) 0)
      ((eqToHom (show smoothJLoc F H S₀ S' wInf wFin (.inr v) =
        decompositionIntegralUnitsRep (K := F) (L := H) v.1 (wFin v.1).1 by simp [smoothJLoc, hv])).hom m)).1,
      by simp only [smoothLocToSmooth, hv, ↓reduceDIte]; rfl⟩

private lemma idele_of_locToSmooth_smoothToLoc_inr (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS'T : Disjoint S' T) (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (v : S') (x : (smoothIdelesRepAux F H S₀ T).V) :
    smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin (.inr v)).hom
      ((smoothToLoc F H S₀ T S' wInf wFin (.inr v)).hom x)) =
      IdeleGroup.ofAdicCompletion (𝓞 H) H (wFin v.1).1 ((wFin v.1).1.ideleFiniteCoord (smoothVal F H S₀ T x)) := by
  classical
  have := (wFin v.1).2
  by_cases hv : v.1 ∈ S₀
  · have hcomp : smoothToLoc F H S₀ T S' wInf wFin (.inr v) ≫
        smoothLocToSmooth F H S₀ T S' hS'T wInf wFin (.inr v) =
        smoothToFinUnits F H S₀ T v.1 (wFin v.1).1 ≫
          finLocalToSmooth F H S₀ T hv (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1 := by
      simp only [smoothToLoc, smoothLocToSmooth, hv, ↓reduceDIte]
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← rep_hom_comp_apply, hcomp]
    exact congrArg (IdeleGroup.ofAdicCompletion (𝓞 H) H (wFin v.1).1) (smoothToFinUnits_apply_toMul F H S₀ T v.1 (wFin v.1).1 x)
  · have hcomp : smoothToLoc F H S₀ T S' wInf wFin (.inr v) ≫
        smoothLocToSmooth F H S₀ T S' hS'T wInf wFin (.inr v) =
        smoothToFinIntegral F H S₀ T hv (wFin v.1).1 ≫
          finIntegralToSmooth F H S₀ T (Finset.disjoint_left.1 hS'T v.2) (wFin v.1).1 := by
      simp only [smoothToLoc, smoothLocToSmooth, hv, ↓reduceDIte]
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← rep_hom_comp_apply, hcomp]
    exact congrArg (IdeleGroup.ofAdicCompletion (𝓞 H) H (wFin v.1).1) (smoothToFinUnits_apply_toMul F H S₀ T v.1 (wFin v.1).1 x)

lemma smoothInvJ0_hom_apply (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS'T : Disjoint S' T) (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (y : (smoothJ0 F H S₀ S' wInf wFin).V) :
    (smoothInvJ0 F H S₀ T S' hS'T wInf wFin).hom y =
      ∑ i : InfinitePlace F ⊕ S',
        (coindCounit F H (smoothLocToSmooth F H S₀ T S' hS'T wInf wFin i)).hom (y i) :=
  sumPi_hom_apply F H _ _ y

open Classical in
theorem smoothIdelesDecomp_hom_inv (S₀ T S' : Finset (HeightOneSpectrum (𝓞 F)))
    (hS₀S' : S₀ ⊆ S') (hS'T : Disjoint S' T)
    (wInf : ∀ v : InfinitePlace F, InfPlaceOver F H v)
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F), { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    biprod.lift (smoothFwdJ0 F H S₀ T S' wInf wFin) (smoothSIdelesToRest F H S₀ T S' hS₀S' wFin) ≫
      biprod.desc (smoothInvJ0 F H S₀ T S' hS'T wInf wFin) (restToSmoothSIdeles F H S₀ T S' wFin) = 𝟙 _ := by
  let fwd0 := smoothFwdJ0 F H S₀ T S' wInf wFin
  let fwdR := smoothSIdelesToRest F H S₀ T S' hS₀S' wFin
  let inv0 := smoothInvJ0 F H S₀ T S' hS'T wInf wFin
  let invR := restToSmoothSIdeles F H S₀ T S' wFin
  refine Rep.hom_ext <| DFunLike.ext _ _ fun x ↦ Rep.toAdditive.injective <| Additive.toMul.injective <| Subtype.ext ?_
  have hsplit : smoothVal F H S₀ T ((biprod.lift fwd0 fwdR ≫ biprod.desc inv0 invR).hom x) =
      smoothVal F H S₀ T (inv0.hom (fwd0.hom x)) * smoothVal F H S₀ T (invR.hom (fwdR.hom x)) := by
    have hadd : (biprod.lift fwd0 fwdR ≫ biprod.desc inv0 invR).hom x = inv0.hom (fwd0.hom x) + invR.hom (fwdR.hom x) := by
      rw [biprod.lift_desc]; rfl
    rw [smoothVal, smoothVal, smoothVal, hadd, map_add, toMul_add, Subgroup.coe_mul]
  refine hsplit.trans (NumberField.IdeleGroup.ext (fun w ↦ ?_) (fun w ↦ ?_))
  · rw [map_mul]
    have hR1 : w.ideleInfiniteCoord (smoothVal F H S₀ T (invR.hom (fwdR.hom x))) = 1 :=
      Units.ext (by rw [InfinitePlace.coe_ideleInfiniteCoord]; rfl)
    rw [hR1, mul_one, smoothInvJ0_hom_apply, ideleCoord_sum]
    let v := w.comap (algebraMap F H); have hwv : w.LiesOver v := ⟨rfl⟩
    have h1 (i : InfinitePlace F ⊕ S') (hi : i ≠ .inl v) :
        w.ideleInfiniteCoord (smoothVal F H S₀ T ((coindCounit F H
          (smoothLocToSmooth F H S₀ T S' hS'T wInf wFin i)).hom (fwd0.hom x i))) = 1 := by
      change w.ideleInfiniteCoord (smoothVal F H S₀ T (∑ q, coindCounitTerm F H _ _ q)) = 1
      rw [ideleCoord_sum]; refine Finset.prod_eq_one fun q _ ↦ ?_
      induction q using Quotient.inductionOn' with | _ g =>
      cases i with
      | inl v' =>
        have := infPlaceOver_liesOver F H (wInf v'); have hv' : v' ≠ v := fun h ↦ hi (congrArg Sum.inl h)
        have hne : w ≠ g⁻¹ • (wInf v').1 := fun heq ↦ hv' <| (wInf v').2.symm.trans <| by
          dsimp only [v]; rw [heq]; ext z; change (wInf v').1 (algebraMap F H z) = (g⁻¹ • (wInf v').1) (algebraMap F H z)
          rw [InfinitePlace.smul_apply, AlgEquiv.commutes]
        exact ideleInfiniteCoord_smul_ofCompletion_eq_one F H (v := v) (v' := v') w (wInf v').1 g⁻¹ hne _
      | inr v' =>
        obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin v' _
        change w.ideleInfiniteCoord (g⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S'
          hS'T wInf wFin (.inr v')).hom _)) = 1
        rw [hu]; exact ideleInfiniteCoord_smul_ofAdicCompletion F H w g⁻¹ (wFin v'.1).1 u
    rw [Finset.prod_eq_single (.inl v) (fun i _ hi ↦ h1 i hi) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    change w.ideleInfiniteCoord (smoothVal F H S₀ T (∑ q, coindCounitTerm F H _ _ q)) = _; rw [ideleCoord_sum]
    obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq (GalG F H) (⟨w, rfl⟩ : InfPlaceOver F H v) (wInf v)
    have hg₀w : g₀ • w = (wInf v).1 := congrArg Subtype.val hg₀
    let q₀ : Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inl v))) := ⟦g₀⟧
    rw [Finset.prod_eq_single q₀]
    · set g := q₀.out
      have hd : g₀ * g⁻¹ ∈ MulAction.stabilizer (GalG F H) (wInf v).1 :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q₀))
      have hgw : g • w = (wInf v).1 := by
        calc g • w = (g₀ * g⁻¹)⁻¹ • (g₀ • w) := by rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
          _ = (wInf v).1 := by rw [hg₀w]; exact MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ hd)
      rw [(Quotient.out_eq q₀).symm]; have := infPlaceOver_liesOver F H (wInf v)
      have hfwd : (fwd0.hom x (.inl v)).1 g =
          (smoothToInfUnits F H S₀ T v (wInf v).1).hom ((smoothIdelesRepAux F H S₀ T).ρ g x) := by
        dsimp only [fwd0, smoothFwdJ0]; rw [Rep.piLift_hom_apply]; rfl
      change w.ideleInfiniteCoord (g⁻¹ • IdeleGroup.ofCompletion (𝓞 H) H (wInf v).1
        (Additive.toMul (α := (wInf v).1.Completionˣ) ((fwd0.hom x (.inl v)).1 g))) = _
      rw [hfwd, smoothToInfUnits_apply_toMul]
      have heq := ideleInfiniteCoord_smul_eq_of_eq F H w g
        (y₁ := IdeleGroup.ofCompletion (𝓞 H) H (wInf v).1 ((wInf v).1.ideleInfiniteCoord (g • smoothVal F H S₀ T x)))
        (y₂ := g • smoothVal F H S₀ T x) (by rw [hgw, InfinitePlace.ideleInfiniteCoord_ofCompletion_self])
      exact heq.trans (by rw [inv_smul_smul]; rfl)
    · intro q _ hq
      induction q using Quotient.inductionOn' with | _ g =>
      have := infPlaceOver_liesOver F H (wInf v)
      have hne : w ≠ g⁻¹ • (wInf v).1 := fun heq ↦ hq <| Quotient.sound <|
        QuotientGroup.rightRel_apply.2 <| by rw [MulAction.mem_stabilizer_iff, mul_smul, ← heq, hg₀w]
      exact ideleInfiniteCoord_smul_ofCompletion_eq_one F H (v := v) (v' := v) w (wInf v).1 g⁻¹ hne _
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [map_mul]
    let v := w.under (𝓞 F)
    have hwv : w.asIdeal.LiesOver v.asIdeal := inferInstance
    by_cases hvS' : v ∈ S'
    · have hR1 : w.ideleFiniteCoord (smoothVal F H S₀ T (invR.hom (fwdR.hom x))) = 1 := Units.ext <| by
        rw [HeightOneSpectrum.coe_ideleFiniteCoord]
        change ((TauCeti.finiteIdeleOfSemilocalUnits _ _ : (FiniteAdeleRing (𝓞 H) H)ˣ) : FiniteAdeleRing (𝓞 H) H) w = 1
        rw [TauCeti.coe_finiteIdeleOfSemilocalUnits_apply]; simp [show w.under (𝓞 F) ∈ S' from hvS']
      rw [hR1, mul_one, smoothInvJ0_hom_apply, ideleCoord_sum]
      have h1 (i : InfinitePlace F ⊕ S') (hi : i ≠ .inr ⟨v, hvS'⟩) :
          w.ideleFiniteCoord (smoothVal F H S₀ T ((coindCounit F H
            (smoothLocToSmooth F H S₀ T S' hS'T wInf wFin i)).hom (fwd0.hom x i))) = 1 := by
        change w.ideleFiniteCoord (smoothVal F H S₀ T (∑ q, coindCounitTerm F H _ _ q)) = 1
        rw [ideleCoord_sum]; refine Finset.prod_eq_one fun q _ ↦ ?_
        induction q using Quotient.inductionOn' with | _ g =>
        cases i with
        | inl v' => exact ideleFiniteCoord_smul_ofCompletion F H w g⁻¹ (wInf v').1 _
        | inr v' =>
          have := (wFin v'.1).2
          have hv' : v'.1 ≠ v := fun h ↦ hi (congrArg Sum.inr (Subtype.ext h))
          have hne : w.asIdeal ≠ g⁻¹ • (wFin v'.1).1.asIdeal := fun heq ↦ hv' <|
            liesOver_under_eq F H (heq ▸ liesOver_smul_asIdeal F H (wFin v'.1).2 g⁻¹) hwv
          obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin v' _
          change w.ideleFiniteCoord (g⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S'
            hS'T wInf wFin (.inr v')).hom _)) = 1
          rw [hu]; exact ideleFiniteCoord_smul_ofAdicCompletion_eq_one F H (v := v) (v' := v'.1) w (wFin v'.1).1 g⁻¹ hne u
      rw [Finset.prod_eq_single (.inr ⟨v, hvS'⟩) (fun i _ hi ↦ h1 i hi) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      change w.ideleFiniteCoord (smoothVal F H S₀ T (∑ q, coindCounitTerm F H _ _ q)) = _
      rw [ideleCoord_sum]
      have := (wFin v).2
      obtain ⟨g₀, hg₀⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal (wFin v).1.asIdeal (GalG F H)
      let q₀ : Quotient (QuotientGroup.rightRel (placeDecomp F H S' wInf wFin (.inr ⟨v, hvS'⟩))) := ⟦g₀⟧
      rw [Finset.prod_eq_single q₀]
      · set g := q₀.out
        have hd : g₀ * g⁻¹ ∈ MulAction.stabilizer (GalG F H) (wFin v).1.asIdeal :=
          QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q₀))
        have hgw : w.asIdeal = g⁻¹ • (wFin v).1.asIdeal := by
          have h1 : g • w.asIdeal = (wFin v).1.asIdeal := by
            calc g • w.asIdeal = (g₀ * g⁻¹)⁻¹ • (g₀ • w.asIdeal) := by rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
              _ = (wFin v).1.asIdeal := by rw [hg₀]; exact MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ hd)
          rw [← h1, inv_smul_smul]
        rw [(Quotient.out_eq q₀).symm]
        have hfwd : (fwd0.hom x (.inr ⟨v, hvS'⟩)).1 g =
            (smoothToLoc F H S₀ T S' wInf wFin (.inr ⟨v, hvS'⟩)).hom ((smoothIdelesRepAux F H S₀ T).ρ g x) := by
          dsimp only [fwd0, smoothFwdJ0]; rw [Rep.piLift_hom_apply]; rfl
        change w.ideleFiniteCoord (g⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin
          (.inr ⟨v, hvS'⟩)).hom ((fwd0.hom x (.inr ⟨v, hvS'⟩)).1 g))) = _
        rw [hfwd, idele_of_locToSmooth_smoothToLoc_inr]
        have heq := ideleFiniteCoord_smul_eq_of_eq F H w (wFin v).1 g hgw
          (y₁ := IdeleGroup.ofAdicCompletion (𝓞 H) H (wFin v).1 ((wFin v).1.ideleFiniteCoord (g • smoothVal F H S₀ T x)))
          (y₂ := g • smoothVal F H S₀ T x) (by rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self])
        exact heq.trans (by rw [inv_smul_smul]; rfl)
      · intro q _ hq
        induction q using Quotient.inductionOn' with | _ g =>
        have hne : w.asIdeal ≠ g⁻¹ • (wFin v).1.asIdeal := fun heq ↦ hq <| Quotient.sound <|
          QuotientGroup.rightRel_apply.2 <| by
            rw [MulAction.mem_stabilizer_iff, mul_smul, ← heq, hg₀]
        obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin ⟨v, hvS'⟩ _
        change w.ideleFiniteCoord (g⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin
          (.inr ⟨v, hvS'⟩)).hom _)) = 1
        rw [hu]; exact ideleFiniteCoord_smul_ofAdicCompletion_eq_one F H (v := v) (v' := v) w (wFin v).1 g⁻¹ hne u
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have h0 : w.ideleFiniteCoord (smoothVal F H S₀ T (inv0.hom (fwd0.hom x))) = 1 := by
        rw [smoothInvJ0_hom_apply, ideleCoord_sum]; refine Finset.prod_eq_one fun i _ ↦ ?_
        change w.ideleFiniteCoord (smoothVal F H S₀ T (∑ q, coindCounitTerm F H _ _ q)) = 1
        rw [ideleCoord_sum]; refine Finset.prod_eq_one fun q _ ↦ ?_
        induction q using Quotient.inductionOn' with | _ g =>
        cases i with
        | inl v' => exact ideleFiniteCoord_smul_ofCompletion F H w g⁻¹ (wInf v').1 _
        | inr v' =>
          have := (wFin v'.1).2
          have hv' : v'.1 ≠ v := fun h ↦ hvS' (h ▸ v'.2)
          have hne : w.asIdeal ≠ g⁻¹ • (wFin v'.1).1.asIdeal := fun heq ↦ hv' <|
            liesOver_under_eq F H (heq ▸ liesOver_smul_asIdeal F H (wFin v'.1).2 g⁻¹) hwv
          obtain ⟨u, hu⟩ := idele_of_locToSmooth_inr F H S₀ T S' hS'T wInf wFin v' _
          change w.ideleFiniteCoord (g⁻¹ • smoothVal F H S₀ T ((smoothLocToSmooth F H S₀ T S' hS'T wInf wFin
            (.inr v')).hom _)) = 1
          rw [hu]; exact ideleFiniteCoord_smul_ofAdicCompletion_eq_one F H (v := v) (v' := v'.1) w (wFin v'.1).1 g⁻¹ hne u
      rw [h0, one_mul]; apply Units.ext
      rw [HeightOneSpectrum.coe_ideleFiniteCoord]
      change ((TauCeti.finiteIdeleOfSemilocalUnits _ _ : (FiniteAdeleRing (𝓞 H) H)ˣ) : FiniteAdeleRing (𝓞 H) H) w = _
      rw [TauCeti.coe_finiteIdeleOfSemilocalUnits_apply]
      simp only [show w.under (𝓞 F) ∉ S' from hvS', dite_false]
      have hfwdR : (Additive.toMul (α := semilocalUnitFiltration F H v (expOf F H T wFin v))
          (fwdR.hom x ⟨v, hvS'⟩)).1 =
          TauCeti.finiteIdeleSemilocalHom H v (IdeleGroup.toFiniteIdele (𝓞 H) H (smoothVal F H S₀ T x)) := by
        dsimp only [fwdR, smoothSIdelesToRest]; erw [Rep.piLift_hom_apply]; rfl
      exact (congrArg (fun u : (v.adicCompletion F ⊗[F] H)ˣ ↦
          v.adicCompletionSemilocalEquiv F (𝓞 H) H u ⟨w, hwv⟩) hfwdR).trans <| by
        rw [TauCeti.semilocalEquiv_finiteIdeleSemilocalHom, IdeleGroup.coe_toFiniteIdele,
          ← HeightOneSpectrum.coe_ideleFiniteCoord]; rfl

end Lib.BrumerStark.RitterWeiss
