module

public import Lib.Shimura.AbelianScheme.Basic
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import Lib.Shimura.AbelianScheme.TangentCoordinates
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.RingTheory.Henselian.IntegrallyClosed

/-!
# Torsion reduction and lifting for abelian schemes over local domains

1. Valuative-criterion extension (`extendValEquiv`) and reduction (`redPointHom`) of `K`-points
   for a valuation subring `R` of `K`.
2. Unconditional unramifiedness, finiteness, surjectivity, flatness, and étaleness of
   multiplication by `m` when `IsUnit (m : V')` (`mulBy_and_torsion_isFinite_etale`).
3. Lifting prime-to-characteristic torsion points from `ResidueField R` to `K`
   (`exists_torsion_lift`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Over
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open scoped CategoryTheory.MonObj AbelianVariety.Hom

namespace Lib.AlgebraicGeometry.AbelianScheme

/-! ### 1. Valuative Criterion extension and reduction -/

section ValuativeBridge

/-- Valuative-criterion bijection (as a group isomorphism) extending `K`-points of `𝒜` over `R`
to `R`-points of `𝒜`, for a valuation subring `R` of `K`. -/
def extendValEquiv {V' : Type} [CommRing V'] (𝒜 : AbelianScheme (Spec (.of V')))
    {K : Type} [Field K] (R : ValuationSubring K) (ψ' : V' →+* R) :
    (Over.mk (Spec.map (CommRingCat.ofHom (R.subtype.comp ψ'))) ⟶ 𝒜.toOver) ≃*
      (Over.mk (Spec.map (CommRingCat.ofHom ψ')) ⟶ 𝒜.toOver) := by
  let sR := Spec.map (CommRingCat.ofHom ψ')
  let jR := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hcomp : jR ≫ sR = Spec.map (CommRingCat.ofHom (R.subtype.comp ψ')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  let inc : Over.mk (Spec.map (CommRingCat.ofHom (R.subtype.comp ψ'))) ⟶ Over.mk sR :=
    Over.homMk jR hcomp
  let res : (Over.mk sR ⟶ 𝒜.toOver) →*
      (Over.mk (Spec.map (CommRingCat.ofHom (R.subtype.comp ψ'))) ⟶ 𝒜.toOver) :=
    { toFun := fun P ↦ inc ≫ P, map_one' := MonObj.comp_one inc, map_mul' := MonObj.comp_mul inc }
  have hval : ValuativeCriterion 𝒜.toOver.hom :=
    (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper 𝒜.toOver.hom)).1.1.1
  refine (MulEquiv.ofBijective res ⟨fun P Q hPQ ↦ ?_, fun P ↦ ?_⟩).symm
  · let sq : ValuativeCommSq 𝒜.toOver.hom :=
      { R := R, K := K, i₁ := jR ≫ P.left, i₂ := sR
        commSq := ⟨by change (jR ≫ P.left) ≫ 𝒜.toOver.hom = jR ≫ sR; rw [Category.assoc, P.w]; rfl⟩ }
    obtain ⟨u⟩ := hval sq
    let hl1 : sq.commSq.LiftStruct := ⟨P.left, rfl, P.w⟩
    let hl2 : sq.commSq.LiftStruct := ⟨Q.left, congrArg Over.Hom.left hPQ.symm, Q.w⟩
    exact OverMorphism.ext (congrArg CommSq.LiftStruct.l ((u.uniq hl1).trans (u.uniq hl2).symm))
  · let sq : ValuativeCommSq 𝒜.toOver.hom :=
      { R := R, K := K, i₁ := P.left, i₂ := sR, commSq := ⟨by rw [P.w]; exact hcomp.symm⟩ }
    obtain ⟨⟨⟨l, hl1, hl2⟩, _⟩⟩ := hval sq
    exact ⟨Over.homMk l hl2, OverMorphism.ext hl1⟩

/-- Group homomorphism reducing `K`-points of `𝒜` (via their unique `R`-extension) to the
residue field `ResidueField R`. -/
def redPointHom {V' : Type} [CommRing V'] (𝒜 : AbelianScheme (Spec (.of V')))
    {K : Type} [Field K] (R : ValuationSubring K) (ψ' : V' →+* R) :
    (Over.mk (Spec.map (CommRingCat.ofHom (R.subtype.comp ψ'))) ⟶ 𝒜.toOver) →*
      (Over.mk (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp ψ'))) ⟶ 𝒜.toOver) :=
  let sR := Spec.map (CommRingCat.ofHom ψ')
  let resR := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have hcomp : resR ≫ sR = Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp ψ')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let redInc : Over.mk (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp ψ'))) ⟶
      Over.mk sR := Over.homMk resR hcomp
  { toFun := fun P ↦ redInc ≫ extendValEquiv 𝒜 R ψ' P
    map_one' := by simp only [map_one, MonObj.comp_one]
    map_mul' := fun P Q ↦ by simp only [map_mul, MonObj.comp_mul] }

end ValuativeBridge

/-! ### 2. Unramifiedness and étaleness of `[m]` away from residue characteristic -/

section EtaleMulBy

/-- Convert a commutative `GrpObj` on `A : Over S` into `New.AddObj A`. -/
@[instance_reducible]
def addObjOfGrpObj {S : Scheme.{0}} (A : Over S) [GrpObj A] [IsCommMonObj A] : New.AddObj A where
  zero := η[A]; add := μ[A]; neg := ι[A]
  zero_add := @MonObj.one_mul _ _ _ A _; add_zero := @MonObj.mul_one _ _ _ A _
  add_assoc := @MonObj.mul_assoc _ _ _ A _; left_neg := @GrpObj.left_inv _ _ _ A _
  right_neg := @GrpObj.right_inv _ _ _ A _; add_comm := IsCommMonObj.mul_comm A

private lemma nsmul_eq_pow_of_grpObj {S : Scheme.{0}} {A T : Over S} [GrpObj A] [IsCommMonObj A]
    (n : ℕ) (p : T ⟶ A) : letI := addObjOfGrpObj A; n • p = p ^ n := by
  let : New.AddObj A := addObjOfGrpObj A
  induction n with
  | zero => rw [zero_nsmul, pow_zero]; rfl
  | succ k ih => rw [succ_nsmul, ih, pow_succ]; rfl

private lemma pow_eq_comp_id_pow {S : Scheme.{0}} {A T : Over S} [MonObj A]
    (p : T ⟶ A) (k : ℕ) : p ^ k = p ≫ 𝟙 A ^ k := by
  induction k with
  | zero => exact (MonObj.comp_one p).symm
  | succ k ih => rw [pow_succ, pow_succ, MonObj.comp_mul, Category.comp_id, ih]

/-- Over a domain `V'`, an abelian scheme `𝒜 / Spec V'` is commutative. -/
theorem isCommMonObj_of_isDomain {V' : Type} [CommRing V'] [IsDomain V']
    (𝒜 : AbelianScheme (Spec (.of V'))) : IsCommMonObj 𝒜.toOver := by
  let E' := FractionRing V'; let j := Spec.algebraMap V' E'; let AA := 𝒜.toOver ⊗ 𝒜.toOver
  have : Flat AA.hom := by
    change Flat (pullback.fst 𝒜.toOver.hom 𝒜.toOver.hom ≫ 𝒜.toOver.hom); infer_instance
  let A_E := (𝒜.baseChange j).toAbelianVariety
  have hcomm_E : IsCommMonObj A_E.toOver := inferInstance
  constructor
  refine OverMorphism.ext (TauCeti.ext_of_genericFiberι_eq V' E' (IsFractionRing.injective V' E')
    AA.hom 𝒜.toOver.hom (by rw [Over.w, Over.w]) ?_)
  let F := Over.pullback j
  have h_pb_comm : F.map ((β_ 𝒜.toOver 𝒜.toOver).hom ≫ μ[𝒜.toOver]) = F.map μ[𝒜.toOver] := by
    apply (cancel_epi (Functor.LaxMonoidal.μ F 𝒜.toOver 𝒜.toOver)).1
    rw [Functor.map_comp, ← Category.assoc, Functor.LaxBraided.braided (F := F) 𝒜.toOver 𝒜.toOver,
      Category.assoc]
    exact hcomm_E.mul_comm
  have h_nat (f : AA ⟶ 𝒜.toOver) : TauCeti.genericFiberι V' E' AA.hom ≫ f.left =
      (F.map f).left ≫ pullback.fst 𝒜.toOver.hom j := by
    change pullback.fst AA.hom j ≫ f.left = _; simp [F, Over.pullback_map_left]
  rw [h_nat _, h_nat _, h_pb_comm]

/-- For an abelian scheme `𝒜` over a local domain `V'` and `m : ℕ` with `IsUnit (m : V')`,
multiplication by `m` is formally unramified. -/
theorem formallyUnramified_mulBy_of_isDomain {V' : Type} [CommRing V'] [IsDomain V'] [IsLocalRing V']
    (𝒜 : AbelianScheme (Spec (.of V'))) (m : ℕ) (hm : IsUnit (m : V')) :
    letI : IsCommMonObj 𝒜.toOver := isCommMonObj_of_isDomain 𝒜
    let f : Grp.mk 𝒜.toOver ⟶ Grp.mk 𝒜.toOver :=
      (CommGrp.forget₂Grp _).map (m : CategoryTheory.End (CommGrp.mk 𝒜.toOver)).asHom
    FormallyUnramified f.hom.hom.left := by
  let : IsCommMonObj 𝒜.toOver := isCommMonObj_of_isDomain 𝒜; let G := CommGrp.mk 𝒜.toOver
  let f : Grp.mk 𝒜.toOver ⟶ Grp.mk 𝒜.toOver := (CommGrp.forget₂Grp _).map (m : CategoryTheory.End G).asHom
  let : New.AddObj 𝒜.toOver := addObjOfGrpObj 𝒜.toOver
  have hd : SmoothOfRelativeDimension (𝒜.relativeDimension (IsLocalRing.closedPoint V')) 𝒜.toOver.hom := by
    rw [𝒜.smoothOfRelativeDimension_iff]
    exact fun _ ↦ 𝒜.isLocallyConstant_relativeDimension.apply_eq_of_isPreconnected
      PreconnectedSpace.isPreconnected_univ trivial trivial
  refine FormallyUnramified.of_hom_ext _ fun R S φ hφ_surj hφ_ker g₁ g₂ hred hmul ↦ ?_
  let : New.IsSqZeroExt φ :=
    { coe_surjective := hφ_surj
      mul_eq_zero := fun {a b} ha hb ↦ by
        rw [← Ideal.mem_bot, ← hφ_ker, pow_two]; exact Ideal.mul_mem_mul ha hb }
  let t : Spec R ⟶ Spec (.of V') := g₁ ≫ 𝒜.toOver.hom
  have hg₂t : g₂ ≫ 𝒜.toOver.hom = t := by
    have hw := f.hom.hom.w
    calc g₂ ≫ 𝒜.toOver.hom = g₂ ≫ f.hom.hom.left ≫ 𝒜.toOver.hom := by rw [hw]
      _ = g₁ ≫ f.hom.hom.left ≫ 𝒜.toOver.hom := by rw [← Category.assoc, ← hmul, Category.assoc]
      _ = t := by rw [hw]
  let p₁ : Over.mk t ⟶ 𝒜.toOver := Over.homMk g₁ rfl; let p₂ : Over.mk t ⟶ 𝒜.toOver := Over.homMk g₂ hg₂t
  let y := p₁ - p₂
  have hy_inf : New.IsInfinitesimal φ y := by
    apply OverMorphism.ext
    let q : Over.mk (Spec.map φ ≫ t) ⟶ Over.mk t := Over.homMk (Spec.map φ) rfl
    have h12 : q ≫ p₁ = q ≫ p₂ := OverMorphism.ext hred
    change (q ≫ (p₁ * p₂⁻¹)).left = (0 : Over.mk (Spec.map φ ≫ t) ⟶ 𝒜.toOver).left
    rw [MonObj.comp_mul, GrpObj.comp_inv, h12, mul_inv_cancel]; rfl
  have hm_unit : IsUnit (m : R) := by simpa only [map_natCast] using hm.map (Spec.preimage t).hom
  have hmy : m • y = 0 := by
    have hpow (p : Over.mk t ⟶ 𝒜.toOver) : (m • p).left = p.left ≫ f.hom.hom.left := by
      have hf_eq : f.hom.hom = 𝟙 𝒜.toOver ^ (m : ℤ) := CommGrp.intCast_hom_hom_hom G (m : ℤ)
      rw [nsmul_eq_pow_of_grpObj, pow_eq_comp_id_pow, ← zpow_natCast (𝟙 𝒜.toOver) m, ← hf_eq]; rfl
    rw [smul_sub, sub_eq_zero]; exact OverMorphism.ext (by rw [hpow p₁, hpow p₂]; exact hmul)
  exact congrArg Over.Hom.left (sub_eq_zero.mp
    ((hy_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero hd (Over.homMk t (Category.comp_id t)) m).1
      hm_unit hmy))

private lemma abelianVariety_mulBy_toSchemeHom {k : Type} [Field k] (B : AbelianVariety k) (m : ℕ) :
    AbelianVariety.Hom.toSchemeHom (B.mulBy (m : ℤ)) = (𝟙 B.toOver ^ (m : ℤ)).left := by
  have h (n : ℕ) : AbelianVariety.Hom.toOverHom (B.mulBy (n : ℤ)) = 𝟙 B.toOver ^ n := by
    induction n with
    | zero => simp [AbelianVariety.mulBy_zero]
    | succ n ih =>
      rw [Nat.cast_succ, AbelianVariety.mulBy_add, AbelianVariety.mulBy_one, pow_succ]
      have hmul (a b : B ⟶ B) : AbelianVariety.Hom.toOverHom (a * b) =
          AbelianVariety.Hom.toOverHom a * AbelianVariety.Hom.toOverHom b := rfl
      rw [hmul, ih]; rfl
  exact congrArg Over.Hom.left ((h m).trans (zpow_natCast (𝟙 B.toOver) m).symm)

/-- For an abelian variety `B` over a field `k` and `m : ℕ` with `(m : k) ≠ 0`, multiplication by
`m` is finite, surjective, flat, and étale. -/
theorem mulBy_isFinite_surjective_flat_etale {k : Type} [Field k] (B : AbelianVariety k)
    (m : ℕ) (hm : (m : k) ≠ 0) :
    let f := AbelianVariety.Hom.toSchemeHom (B.mulBy (m : ℤ))
    IsFinite f ∧ Surjective f ∧ Flat f ∧ Etale f := by
  dsimp only; let f_hom := B.mulBy (m : ℤ); let f := AbelianVariety.Hom.toSchemeHom f_hom
  have : FormallyUnramified f := by
    have h1 := formallyUnramified_mulBy_of_isDomain (AbelianScheme.ofAbelianVariety B) m (Ne.isUnit hm)
    have h_eq : f = ((CommGrp.forget₂Grp _).map
        (m : CategoryTheory.End (CommGrp.mk B.toOver)).asHom).hom.hom.left :=
      (abelianVariety_mulBy_toSchemeHom B m).trans
        (congrArg Over.Hom.left (CommGrp.intCast_hom_hom_hom (CommGrp.mk B.toOver) (m : ℤ))).symm
    exact h_eq ▸ h1
  have : LocallyOfFinitePresentation f := by
    have : LocallyOfFinitePresentation (f ≫ B.toOver.hom) := by
      rw [AbelianVariety.Hom.toSchemeHom_comp_hom]; infer_instance
    exact locallyOfFinitePresentation_of_comp f B.toOver.hom
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_formallyUnramified f
  have : IsProper f := by
    have : IsProper (f ≫ B.toOver.hom) := by
      rw [AbelianVariety.Hom.toSchemeHom_comp_hom]; infer_instance
    exact IsProper.of_comp f B.toOver.hom
  have : IsFinite f := IsFinite.of_isProper_of_locallyQuasiFinite f
  have hsurj : Surjective f := by
    let I := AbelianVariety.image f_hom
    have h_fin_to : IsFinite (AbelianVariety.Hom.toSchemeHom (AbelianVariety.toImage f_hom)) := by
      have : IsFinite (AbelianVariety.Hom.toSchemeHom (AbelianVariety.toImage f_hom) ≫
          AbelianVariety.Hom.toSchemeHom (AbelianVariety.imageι f_hom)) := by
        rw [← AbelianVariety.Hom.toSchemeHom_comp, AbelianVariety.toImage_imageι]; infer_instance
      exact IsFinite.of_comp _ (AbelianVariety.Hom.toSchemeHom (AbelianVariety.imageι f_hom))
    have hdim : topologicalKrullDim B.toScheme = topologicalKrullDim I.toScheme :=
      Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
        (AbelianVariety.Hom.toSchemeHom (AbelianVariety.toImage f_hom))
    have h_range_dim : topologicalKrullDim (Set.range (AbelianVariety.Hom.toSchemeHom
        (AbelianVariety.imageι f_hom))) = topologicalKrullDim I.toScheme :=
      topologicalKrullDim_range_of_isPreimmersion _
    have h_univ : Set.range (AbelianVariety.Hom.toSchemeHom (AbelianVariety.imageι f_hom)) = Set.univ := by
      by_contra hne
      have hlt := ((AbelianVariety.Hom.toSchemeHom
        (AbelianVariety.imageι f_hom)).isClosedEmbedding.isClosed_range).topologicalKrullDim_lt
        hne (h_range_dim.trans_ne (hdim ▸ topologicalKrullDim_ne_top_of_locallyOfFiniteType B.toOver.hom))
      rw [h_range_dim, ← hdim] at hlt; exact hlt.ne rfl
    have hsurj_ι : Surjective (AbelianVariety.Hom.toSchemeHom (AbelianVariety.imageι f_hom)) :=
      ⟨fun x ↦ by have hx := Set.mem_univ x; rwa [← h_univ] at hx⟩
    change Surjective (AbelianVariety.Hom.toSchemeHom f_hom)
    rw [← AbelianVariety.toImage_imageι f_hom, AbelianVariety.Hom.toSchemeHom_comp]; infer_instance
  have : Flat f := AbelianVariety.flat_of_surjective f_hom
  exact ⟨inferInstance, hsurj, inferInstance, Etale.of_formallyUnramified_of_flat f⟩

/-- Over a local domain `V'`, if `IsUnit (m : V')`, then multiplication by `m` on `𝒜` is finite,
surjective, flat, and étale, and `𝒜[m]` is finite, flat, and étale over `Spec V'`. -/
theorem mulBy_and_torsion_isFinite_etale {V' : Type} [CommRing V'] [IsDomain V'] [IsLocalRing V']
    (𝒜 : AbelianScheme (Spec (.of V'))) (m : ℕ) (hm : IsUnit (m : V')) :
    letI : IsCommMonObj 𝒜.toOver := isCommMonObj_of_isDomain 𝒜
    let G := CommGrp.mk 𝒜.toOver
    let f : Grp.mk 𝒜.toOver ⟶ Grp.mk 𝒜.toOver :=
      (CommGrp.forget₂Grp _).map (m : CategoryTheory.End G).asHom
    IsFinite f.hom.hom.left ∧ Surjective f.hom.hom.left ∧ Flat f.hom.hom.left ∧
      Etale f.hom.hom.left ∧
      IsFinite (torsion G m).X.hom ∧ Flat (torsion G m).X.hom ∧ Etale (torsion G m).X.hom := by
  let : IsCommMonObj 𝒜.toOver := isCommMonObj_of_isDomain 𝒜; let G := CommGrp.mk 𝒜.toOver
  let f : Grp.mk 𝒜.toOver ⟶ Grp.mk 𝒜.toOver := (CommGrp.forget₂Grp _).map (m : CategoryTheory.End G).asHom
  have h_fu : FormallyUnramified f.hom.hom.left := formallyUnramified_mulBy_of_isDomain 𝒜 m hm
  have h_lfp : LocallyOfFinitePresentation f.hom.hom.left :=
    have : LocallyOfFinitePresentation (f.hom.hom.left ≫ 𝒜.toOver.hom) := by rw [Over.w]; infer_instance
    locallyOfFinitePresentation_of_comp f.hom.hom.left 𝒜.toOver.hom
  have h_lqf : LocallyQuasiFinite f.hom.hom.left := LocallyQuasiFinite.of_formallyUnramified _
  have h_prop : IsProper f.hom.hom.left :=
    have : IsProper (f.hom.hom.left ≫ 𝒜.toOver.hom) := by rw [Over.w]; infer_instance
    IsProper.of_comp f.hom.hom.left 𝒜.toOver.hom
  have h_fin : IsFinite f.hom.hom.left := IsFinite.of_isProper_of_locallyQuasiFinite _
  have h_surj : Surjective f.hom.hom.left := by
    refine ⟨fun y ↦ ?_⟩
    let s := 𝒜.toOver.hom y; let p := (Spec (.of V')).fromSpecResidueField s
    let B := (𝒜.baseChange p).toAbelianVariety
    have hmk : (m : (Spec (.of V')).residueField s) ≠ 0 := by
      simpa only [map_natCast] using ((hm.map (Scheme.ΓSpecIso (.of V')).inv.hom).map
        ((Spec (.of V')).evaluation ⊤ s trivial).hom).ne_zero
    obtain ⟨_, hB_surj, _, _⟩ := mulBy_isFinite_surjective_flat_etale B m hmk
    let F := Over.pullback p
    have h_eq : (F.map f.hom.hom).left = AbelianVariety.Hom.toSchemeHom (B.mulBy (m : ℤ)) :=
      ((congrArg (fun h ↦ h.hom.hom.hom.left) ((Over.pullback p).mapCommGrp_map_intCast G (m : ℤ))).trans
        (congrArg Over.Hom.left (CommGrp.intCast_hom_hom_hom ((Over.pullback p).mapCommGrp.obj G) (m : ℤ)))).trans
        (abelianVariety_mulBy_toSchemeHom B m).symm
    have h_fst_comm : (F.map f.hom.hom).left ≫ pullback.fst 𝒜.toOver.hom p =
        pullback.fst 𝒜.toOver.hom p ≫ f.hom.hom.left := by simp [F, Over.pullback_map_left]
    let pt : Spec ((Spec (.of V')).residueField s) := IsLocalRing.closedPoint _
    obtain ⟨y', hy'_fst, _⟩ := Scheme.Pullback.exists_preimage_pullback y pt
      (Scheme.fromSpecResidueField_apply s pt).symm
    obtain ⟨x', hx'⟩ := hB_surj.1 y'; let x'' : ↥(Limits.pullback 𝒜.toOver.hom p) := x'
    have hx'' : (F.map f.hom.hom).left x'' = y' :=
      (congrArg (fun (g : pullback 𝒜.toOver.hom p ⟶ pullback 𝒜.toOver.hom p) ↦ g x'') h_eq).trans hx'
    refine ⟨pullback.fst 𝒜.toOver.hom p x'', ?_⟩
    calc f.hom.hom.left (pullback.fst 𝒜.toOver.hom p x'')
        = (pullback.fst 𝒜.toOver.hom p ≫ f.hom.hom.left) x'' := rfl
      _ = ((F.map f.hom.hom).left ≫ pullback.fst 𝒜.toOver.hom p) x'' := by rw [← h_fst_comm]
      _ = pullback.fst 𝒜.toOver.hom p ((F.map f.hom.hom).left x'') := rfl
      _ = y := (congrArg (pullback.fst 𝒜.toOver.hom p) hx'').trans hy'_fst
  let f_as := AbelianScheme.homMk f.hom.hom (IsMonHom.one_hom f.hom.hom) (IsMonHom.mul_hom f.hom.hom)
  have hf_as : AbelianScheme.toOverHom f_as = f.hom.hom := AbelianScheme.toOverHom_homMk _ _ _
  have h_isog : AbelianScheme.IsIsogeny f_as :=
    (AbelianScheme.isIsogeny_iff_isFinite_and_surjective _).mpr ⟨hf_as ▸ h_fin, hf_as ▸ h_surj⟩
  have h_flat : Flat f.hom.hom.left := hf_as ▸ h_isog.flat
  have h_et : Etale f.hom.hom.left := Etale.of_formallyUnramified_of_flat _
  have h_pb_ker := (isPullback_torsionι (G := G) (m : ℤ)).map (Over.forget _)
  have h_toUnit : ((Over.forget (Spec (.of V'))).map (toUnit (torsion G m).X)) = (torsion G m).X.hom := by simp
  have hf_eq : f.hom.hom = 𝟙 𝒜.toOver ^ (m : ℤ) := CommGrp.intCast_hom_hom_hom G (m : ℤ)
  have h_fin_pow : IsFinite (𝟙 G.X ^ (m : ℤ)).left := by
    change IsFinite (𝟙 𝒜.toOver ^ (m : ℤ)).left; rw [← hf_eq]; exact h_fin
  have h_flat_pow : Flat (𝟙 G.X ^ (m : ℤ)).left := by
    change Flat (𝟙 𝒜.toOver ^ (m : ℤ)).left; rw [← hf_eq]; exact h_flat
  exact ⟨h_fin, h_surj, h_flat, h_et,
    h_toUnit ▸ MorphismProperty.of_isPullback h_pb_ker h_fin_pow,
    h_toUnit ▸ MorphismProperty.of_isPullback h_pb_ker h_flat_pow,
    (congrArg (fun H ↦ Etale H.X.hom) (torsion_eq_kernel G m)).mpr (Grp.etale_kernel_hom f h_et)⟩

end EtaleMulBy

/-! ### 3. Torsion lifting along strictly Henselian valuation rings -/

section TorsionLift

/-- Over a local domain `V'` and a valuation subring `R` of an algebraically closed field `K`,
every `m`-torsion point in `𝒜(ResidueField R)` (with `IsUnit (m : V')`) lifts to an `m`-torsion
point in `𝒜(K)` whose reduction is the given point. -/
theorem exists_torsion_lift {V' : Type} [CommRing V'] [IsDomain V'] [IsLocalRing V']
    (𝒜 : AbelianScheme (Spec (.of V'))) {K : Type} [Field K] [IsAlgClosed K]
    (R : ValuationSubring K) (ψ' : V' →+* R) (m : ℕ) (hm : IsUnit (m : V'))
    (x_bar : Over.mk (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp ψ'))) ⟶ 𝒜.toOver)
    (hx_bar : x_bar ^ m = 1) :
    ∃ x : Over.mk (Spec.map (CommRingCat.ofHom (R.subtype.comp ψ'))) ⟶ 𝒜.toOver,
      x ^ m = 1 ∧ redPointHom 𝒜 R ψ' x = x_bar := by
  let : IsCommMonObj 𝒜.toOver := isCommMonObj_of_isDomain 𝒜; let G := CommGrp.mk 𝒜.toOver
  obtain ⟨_, _, _, _, h_ker_fin, _, h_ker_et⟩ := mulBy_and_torsion_isFinite_etale 𝒜 m hm
  have : TauCeti.IsStrictlyHenselianLocalRing R := TauCeti.ValuationRing.isStrictlyHenselianLocalRing R K
  have : HenselianLocalRing (CommRingCat.of R) := inferInstance
  let sR := Spec.map (CommRingCat.ofHom ψ')
  let resR := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have hcomp : resR ≫ sR = Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp ψ')) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let u := pullback.snd (torsion G m).X.hom sR
  have : IsFinite (torsion G m).X.hom := h_ker_fin; have : Etale (torsion G m).X.hom := h_ker_et
  have : IsFinite u := inferInstance; have : Etale u := inferInstance
  have : IsAffine (pullback (torsion G m).X.hom sR) := isAffine_of_isAffineHom u
  let V_R := pullback (torsion G m).X.hom sR; let e := V_R.isoSpec
  let f_B : CommRingCat.of R ⟶ Γ(V_R, ⊤) := Spec.preimage (e.inv ≫ u)
  have hf_B : Spec.map f_B = e.inv ≫ u := Spec.map_preimage _
  have : Etale (Spec.map f_B) := hf_B ▸ inferInstance
  let : Algebra R Γ(V_R, ⊤) := f_B.hom.toAlgebra
  have : Algebra.Etale R Γ(V_R, ⊤) :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 inferInstance)
  let t_bar : Over.mk (Spec.map (CommRingCat.ofHom ((IsLocalRing.residue R).comp ψ'))) ⟶
      (torsion G m).X := torsionLift x_bar (by simpa [G] using (zpow_natCast x_bar m).trans hx_bar)
  let t' := pullback.lift t_bar.left resR (t_bar.w.trans hcomp.symm)
  let ψ_B : Γ(V_R, ⊤) ⟶ .of (IsLocalRing.ResidueField R) := Spec.preimage (t' ≫ e.hom)
  have hψ_B : f_B ≫ ψ_B = CommRingCat.ofHom (IsLocalRing.residue R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hf_B, Spec.map_preimage, Category.assoc, ← Category.assoc e.hom e.inv u,
      e.hom_inv_id, Category.id_comp]; exact pullback.lift_snd ..
  let a : Γ(V_R, ⊤) →ₐ[R] IsLocalRing.ResidueField R :=
    { toRingHom := ψ_B.hom
      commutes' := fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hψ_B) r }
  obtain ⟨g_B, hg_B, _⟩ := TauCeti.HenselianLocalRing.existsUnique_algHom_comp_eq a
  let gR : Spec (.of R) ⟶ V_R := Spec.map (CommRingCat.ofHom g_B.toRingHom) ≫ e.inv
  have hgR_u : gR ≫ u = 𝟙 (Spec (.of R)) := by
    rw [Category.assoc, ← hf_B, ← Spec.map_comp, ← Spec.map_id]
    congr 2; exact CommRingCat.hom_ext (RingHom.ext g_B.commutes)
  have hgR_red : resR ≫ gR = t' := by
    rw [← cancel_mono e.hom]; simp only [gR, resR, Category.assoc, e.inv_hom_id]
    rw [← Spec.map_preimage (t' ≫ e.hom), ← Category.assoc, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ AlgHom.congr_fun hg_B x))
  let t_R : Over.mk sR ⟶ (torsion G m).X :=
    Over.homMk (gR ≫ pullback.fst (torsion G m).X.hom sR) (by
      change (gR ≫ pullback.fst (torsion G m).X.hom sR) ≫ (torsion G m).X.hom = sR
      rw [Category.assoc, pullback.condition, reassoc_of% hgR_u])
  let x_R : Over.mk sR ⟶ 𝒜.toOver := t_R ≫ torsionι G m
  let x := (extendValEquiv 𝒜 R ψ').symm x_R
  refine ⟨x, ?_, ?_⟩
  · have hxR_m : x_R ^ m = 1 := by
      have hz : torsionι G m ^ (m : ℤ) = (1 : (torsion G m).X ⟶ 𝒜.toOver) := torsionι_zpow G m
      calc x_R ^ m = (t_R ≫ torsionι G m) ^ (m : ℤ) := (zpow_natCast x_R m).symm
        _ = t_R ≫ torsionι G m ^ (m : ℤ) := (GrpObj.comp_zpow t_R (torsionι G m) (m : ℤ)).symm
        _ = 1 := by rw [hz, MonObj.comp_one]
    calc x ^ m = (extendValEquiv 𝒜 R ψ').symm (x_R ^ m) := (map_pow _ x_R m).symm
      _ = 1 := by rw [hxR_m, map_one]
  · change Over.homMk resR hcomp ≫ extendValEquiv 𝒜 R ψ' ((extendValEquiv 𝒜 R ψ').symm x_R) = x_bar
    rw [MulEquiv.apply_symm_apply]
    have ht_R : Over.homMk resR hcomp ≫ t_R = t_bar := by
      apply OverMorphism.ext; change resR ≫ gR ≫ pullback.fst _ _ = t_bar.left
      rw [← Category.assoc, hgR_red, pullback.lift_fst]
    change (Over.homMk resR hcomp ≫ t_R) ≫ torsionι G m = x_bar
    rw [ht_R]; exact torsionLift_ι (G := G) x_bar _

end TorsionLift

end Lib.AlgebraicGeometry.AbelianScheme
