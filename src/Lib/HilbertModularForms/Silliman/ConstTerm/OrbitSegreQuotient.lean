module

public import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegreClosed
public import Lib.HilbertModularForms.Geometry.Engine.ProjectiveInvariantMap
public import Lib.HilbertModularForms.Geometry.Engine.QuotientOverVeroneseProj
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactProjEmbed
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Equivariant Orbit-Segre Quotient and Descended Ample Norm Bundle

Given any Noetherian domain `O` (with no `IsUnit (Fintype.card G : O)` hypothesis), finite group
`G`, finite coordinate index `σ`, reduced scheme `M / Spec O` with `G`-action `σM : G →* Aut M`
over `Spec O`, and a non-equivariant finite morphism `f : M ⟶ Proj (homogeneousSubmodule σ O)`
over `Spec O`:
1. `orbitSegreHom` constructs a finite, `G`-equivariant morphism
   `ν : M ⟶ Proj (homogeneousSubmodule (G → σ) O)`.
2. `exists_quotient_ample_bundle_and_projSym` produces the geometric quotient `Y_base := quotient σM`,
   finite projection `π : M ⟶ Y_base`, finite descended `qDesc : Y_base ⟶ Proj (vg.T)`,
   ample invertible sheaf `ℒ_base := qDesc^* 𝒪(1)`, and closed immersions into
   `Proj (Sym_O (T' →₀ O))` for both `ℒ_base` and its even-weight square `ℒ_base^{⊗ 2}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MvPolynomial
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.MvPolynomial
  Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

section OrbitSegre

variable (O G σ : Type) [CommRing O] [Group G] [Fintype G]

/-- Standard left `G`-action on `G → σ`: `(g • φ) h = φ (g⁻¹ * h)`. -/
@[instance_reducible]
def funLeftMulAction : MulAction G (G → σ) where
  smul g φ h := φ (g⁻¹ * h)
  one_smul φ := funext fun h ↦ show φ ((1 : G)⁻¹ * h) = φ h by simp
  mul_smul g₁ g₂ φ := funext fun h ↦ by
    change φ ((g₁ * g₂)⁻¹ * h) = φ (g₂⁻¹ * (g₁⁻¹ * h))
    rw [mul_inv_rev, mul_assoc]

attribute [local instance] funLeftMulAction

omit [Fintype G] in
/-- `piSegreProjPerm` for `Equiv.mulLeft g` matches `projPermAction O (G → σ) G g`. -/
theorem piSegreProjPerm_mulLeft_eq_projPermAction (g : G) :
    piSegreProjPerm O G σ (Equiv.mulLeft g) = (projPermAction O (G → σ) G g).asIso.hom := by
  apply Proj.map_congr
  apply GradedRingHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r; simp [segreGradedRename, segreMvRename, mvGradedRename]
  · intro φ
    simp only [segreGradedRename, segreMvRename, mvGradedRename, GradedRingHom.coe_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    congr 1
    funext h
    simp only [Equiv.coe_mulLeft, MulAction.toPermHom_apply, MulAction.toPerm_apply]
    change φ (g * h) = φ ((g⁻¹)⁻¹ * h)
    rw [inv_inv]

/-- Orbit product morphism `Φ : Over.mk sM ⟶ piProj O G σ` from a non-equivariant morphism
`f : M ⟶ Proj (homogeneousSubmodule σ O)` over `Spec (.of O)`. -/
def orbitProdHom {M : Scheme.{0}} {sM : M ⟶ Spec (.of O)} (σM : G →* Aut M)
    (hσM_over : ∀ g : G, (σM g).asIso.hom ≫ sM = sM)
    (f : M ⟶ Proj (homogeneousSubmodule σ O))
    (hf_over : f ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM) :
    Over.mk sM ⟶ piProj O G σ :=
  Pi.lift fun h : G ↦
    Over.homMk ((σM h⁻¹).asIso.hom ≫ f) (by
      change ((σM h⁻¹).asIso.hom ≫ f) ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM
      rw [Category.assoc, hf_over, hσM_over])

/-- `orbitProdHom` is `G`-equivariant with respect to `σM` and
`piProjPerm O G σ (Equiv.mulLeft g)`. -/
theorem orbitProdHom_equivariant {M : Scheme.{0}} {sM : M ⟶ Spec (.of O)} (σM : G →* Aut M)
    (hσM_over : ∀ g : G, (σM g).asIso.hom ≫ sM = sM)
    (f : M ⟶ Proj (homogeneousSubmodule σ O))
    (hf_over : f ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM) (g : G) :
    (σM g).asIso.hom ≫ (orbitProdHom O G σ σM hσM_over f hf_over).left =
      (orbitProdHom O G σ σM hσM_over f hf_over).left ≫
        (piProjPerm O G σ (Equiv.mulLeft g)).left := by
  let gOver : Over.mk sM ⟶ Over.mk sM := Over.homMk (σM g).asIso.hom (hσM_over g)
  change (gOver ≫ orbitProdHom O G σ σM hσM_over f hf_over).left =
    (orbitProdHom O G σ σM hσM_over f hf_over ≫ piProjPerm O G σ (Equiv.mulLeft g)).left
  congr 1
  apply Pi.hom_ext; intro h
  rw [Category.assoc, Category.assoc]
  dsimp only [piProjPerm, orbitProdHom]
  simp only [limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
  apply Over.OverMorphism.ext
  change (σM g).asIso.hom ≫ (σM h⁻¹).asIso.hom ≫ f =
    (σM ((Equiv.mulLeft g).symm h)⁻¹).asIso.hom ≫ f
  rw [← Category.assoc]
  congr 1
  have hmul : (σM g).asIso.hom ≫ (σM h⁻¹).asIso.hom = (σM (h⁻¹ * g)).asIso.hom := by
    rw [map_mul]; rfl
  rw [hmul]
  congr 2
  simp [mul_inv_rev]

/-- Orbit-Segre morphism `ν : M ⟶ Proj (homogeneousSubmodule (G → σ) O)`. -/
def orbitSegreHom {M : Scheme.{0}} {sM : M ⟶ Spec (.of O)} (σM : G →* Aut M)
    (hσM_over : ∀ g : G, (σM g).asIso.hom ≫ sM = sM)
    (f : M ⟶ Proj (homogeneousSubmodule σ O))
    (hf_over : f ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM) :
    M ⟶ Proj (homogeneousSubmodule (G → σ) O) :=
  (orbitProdHom O G σ σM hσM_over f hf_over).left ≫ piSegre O G σ

/-- `orbitSegreHom` is `G`-equivariant for `projPermAction O (G → σ) G`. -/
theorem orbitSegreHom_equivariant {M : Scheme.{0}} {sM : M ⟶ Spec (.of O)} (σM : G →* Aut M)
    (hσM_over : ∀ g : G, (σM g).asIso.hom ≫ sM = sM)
    (f : M ⟶ Proj (homogeneousSubmodule σ O))
    (hf_over : f ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM) (g : G) :
    (σM g).asIso.hom ≫ orbitSegreHom O G σ σM hσM_over f hf_over =
      orbitSegreHom O G σ σM hσM_over f hf_over ≫ (projPermAction O (G → σ) G g).asIso.hom := by
  rw [orbitSegreHom, ← Category.assoc, orbitProdHom_equivariant, Category.assoc,
    piSegre_perm_equivariant, piSegreProjPerm_mulLeft_eq_projPermAction, ← Category.assoc]

private lemma isSeparated_toSpecCoeff [Fintype σ] :
    IsSeparated (Proj.toSpecCoeff (homogeneousSubmodule σ O)) := by
  have hsurj : Function.Surjective (algebraMap O (homogeneousSubmodule σ O 0)) := fun p ↦ by
    refine ⟨p.1.coeff 0, Subtype.ext ?_⟩
    rw [SetLike.GradeZero.coe_algebraMap]
    change MvPolynomial.C (p.1.coeff 0) = p.1
    rw [p.1.as_sum, Finset.sum_eq_single 0]
    · simp [MvPolynomial.monomial_zero']
    · intro d hd hd0
      exfalso
      have hdeg := ((mem_homogeneousSubmodule _ _).mp p.2) (Finsupp.mem_support_iff.mp hd)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
      apply hd0; ext i; by_contra hi
      have hpos : 0 < ∑ j ∈ d.support, d j :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
      omega
    · intro h0; simp [Finsupp.notMem_support_iff.mp h0]
  have : Algebra.IsIntegral O (homogeneousSubmodule σ O 0) :=
    ⟨fun x ↦ RingHom.isIntegral_of_surjective _ hsurj x⟩
  have : IsProper (Proj.toSpecCoeff (homogeneousSubmodule σ O)) := inferInstance
  infer_instance

omit [Group G] in
private lemma isSeparated_piProj_hom [Fintype σ] :
    IsSeparated (piProj O G σ).hom := by
  classical
  have : IsSeparated (Proj.toSpecCoeff (homogeneousSubmodule (G → σ) O)) :=
    isSeparated_toSpecCoeff O (G → σ)
  have hcomp : piSegre O G σ ≫ Proj.toSpecCoeff (homogeneousSubmodule (G → σ) O) =
      (piProj O G σ).hom := piSegre_toSpecCoeff O G σ
  rw [← hcomp]
  infer_instance

/-- `orbitSegreHom` is finite whenever `f` is finite. -/
theorem isFinite_orbitSegreHom [Fintype σ] {M : Scheme.{0}} {sM : M ⟶ Spec (.of O)}
    (σM : G →* Aut M) (hσM_over : ∀ g : G, (σM g).asIso.hom ≫ sM = sM)
    (f : M ⟶ Proj (homogeneousSubmodule σ O)) [IsFinite f]
    (hf_over : f ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM) :
    IsFinite (orbitSegreHom O G σ σM hσM_over f hf_over) := by
  have hcomp : (orbitProdHom O G σ σM hσM_over f hf_over).left ≫
      (Pi.π _ (1 : G) : piProj O G σ ⟶ _).left = f := by
    have h1 : (orbitProdHom O G σ σM hσM_over f hf_over ≫ Pi.π _ (1 : G)).left =
        (σM (1 : G)⁻¹).asIso.hom ≫ f := by
      simp [orbitProdHom]
    simpa [inv_one, map_one] using h1
  have : IsSeparated (piProj O G σ).hom := isSeparated_piProj_hom O G σ
  have : IsSeparated ((Pi.π _ (1 : G) : piProj O G σ ⟶ _).left ≫
      Proj.toSpecCoeff (homogeneousSubmodule σ O)) := by
    have hw : (Pi.π _ (1 : G) : piProj O G σ ⟶ _).left ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ O) = (piProj O G σ).hom :=
      (Pi.π _ (1 : G) : piProj O G σ ⟶ _).w
    rw [hw]; infer_instance
  have : IsSeparated (Pi.π _ (1 : G) : piProj O G σ ⟶ _).left :=
    IsSeparated.of_comp _ (Proj.toSpecCoeff (homogeneousSubmodule σ O))
  have : IsFinite ((orbitProdHom O G σ σM hσM_over f hf_over).left ≫
      (Pi.π _ (1 : G) : piProj O G σ ⟶ _).left) := by
    rwa [hcomp]
  have hfinΦ : IsFinite (orbitProdHom O G σ σM hσM_over f hf_over).left :=
    IsFinite.of_comp _ (Pi.π _ (1 : G) : piProj O G σ ⟶ _).left
  dsimp [orbitSegreHom]
  infer_instance

end OrbitSegre

section QuotientDescentAndEmbedding

variable (O G σ : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O]
  [Group G] [Fintype G] [Fintype σ]

attribute [local instance] funLeftMulAction

/-- **Finite-group projective quotient & ample norm bundle (NO `|G| ∈ Oˣ`):**
from a reduced scheme `M / Spec O` with finite group action `σM` over `Spec O` and a
NON-EQUIVARIANT finite morphism `f : M ⟶ Proj (homogeneousSubmodule σ O)` over `Spec O`,
produces the reduced projective quotient `Y_base := quotient σM`, finite projection
`π : M ⟶ Y_base`, finite descended `qDesc : Y_base ⟶ Proj (vg.T)`, ample norm bundle
`ℒ_base := qDesc^* 𝒪(1)`, and `Proj (Sym_O)` closed immersions for `ℒ_base` and `ℒ_base^{⊗ 2}`. -/
theorem exists_quotient_ample_bundle_and_projSym
    {M : Scheme.{0}} [IsReduced M] {sM : M ⟶ Spec (.of O)}
    (σM : G →* Aut M) (hσM_over : ∀ g : G, (σM g).asIso.hom ≫ sM = sM)
    (f : M ⟶ Proj (homogeneousSubmodule σ O)) [IsFinite f]
    (hf_over : f ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM) :
    ∃ (vg : GradedVeroneseData O (G → σ) G) (hσM : HasInvariantAffineCover σM)
      (qDesc : quotient σM ⟶ Proj (homogeneousSubmodule vg.T O))
      (T' : Type) (_ : Finite T') (d : ℕ) (_ : 0 < d)
      (j_base : quotient σM ⟶ New.ProjSpace T' ⨯ Spec (.of O))
      (j_Ver : quotient σM ⟶ New.ProjSpace (Fin 2 → T') ⨯ Spec (.of O)),
      IsReduced (quotient σM) ∧
      IsFinite (projection σM hσM) ∧
      IsFinite qDesc ∧
      IsProper (qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O)) ∧
      projection σM hσM ≫ qDesc =
        orbitSegreHom O G σ σM hσM_over f hf_over ≫ projToVeronese O (G → σ) G vg ∧
      IsClosedImmersion j_base ∧
      j_base ≫ Limits.prod.snd = qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O) ∧
      IsClosedImmersion j_Ver ∧
      j_Ver ≫ Limits.prod.snd = qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O) ∧
      let ℒ_base : InvertibleSheaf (quotient σM) :=
        (InvertibleSheaf.pullback (qDesc ≫ (projSpaceProdSpecIsoProjMvPoly O vg.T).inv ≫
          Limits.prod.fst)).obj (projSpaceTwistingSheafOne vg.T)
      Nonempty ((TauCeti.tensorPow ℒ_base d).obj ≅
        (Scheme.Modules.pullback (projSymImmersionExplicit O T' j_base)).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T' →₀ O)) 1)) ∧
      Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow ℒ_base 2) d).obj ≅
        (Scheme.Modules.pullback (projSymImmersionExplicit O (Fin 2 → T') j_Ver)).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O ((Fin 2 → T') →₀ O))
            1)) := by
  classical
  let ν := orbitSegreHom O G σ σM hσM_over f hf_over
  have hν_eq := orbitSegreHom_equivariant O G σ σM hσM_over f hf_over
  have : IsFinite ν := isFinite_orbitSegreHom O G σ σM hσM_over f hf_over
  obtain ⟨vg⟩ := exists_gradedVeroneseData O (G → σ) G
  let _ := vg.fintypeT
  have hσM := hasInvariantAffineCover_of_veronese O (G → σ) G σM vg ν hν_eq
  let qDesc := quotProjDesc O (G → σ) G σM vg ν hν_eq
  have hred : IsReduced (quotient σM) := isReduced_quotient G σM hσM
  have hfin_q : IsFinite qDesc := inferInstance
  have hprop_q : IsProper (qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O)) := inferInstance
  have hcomm : projection σM hσM ≫ qDesc = ν ≫ projToVeronese O (G → σ) G vg :=
    projection_quotProjDesc O (G → σ) G σM vg ν hν_eq
  have hfin_π : IsFinite (projection σM hσM) := by
    have : IsFinite (projection σM hσM ≫ qDesc) := by rw [hcomm]; infer_instance
    exact IsFinite.of_comp (projection σM hσM) qDesc
  let qProj : quotient σM ⟶ New.ProjSpace vg.T ⨯ Spec (.of O) :=
    qDesc ≫ (projSpaceProdSpecIsoProjMvPoly O vg.T).inv
  have hfin_qProj : IsFinite qProj := by dsimp [qProj]; infer_instance
  obtain ⟨T', _, d, hd, j_base, hj_cl, hj_snd, ⟨hiso_base⟩⟩ :=
    exists_closedImmersion_projSpace_of_isFinite_projSpace
      (𝟙 (New.ProjSpace vg.T ⨯ Spec (.of O))) qProj
  have hj_snd' : j_base ≫ Limits.prod.snd =
      qDesc ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O) := by
    rw [hj_snd, Category.id_comp]
    dsimp [qProj]
    rw [Category.assoc, ← projSpaceProdSpecIsoProjMvPoly_hom_toSpecCoeff O vg.T, Iso.inv_hom_id_assoc]
  obtain ⟨hpb_base⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso O T' j_base
  have hj_cl_inst : IsClosedImmersion j_base := hj_cl
  obtain ⟨j_Ver, hjV_cl, hjV_snd, _, ⟨hiso_Ver⟩⟩ :=
    exists_veronese_closedImmersion_projSpace j_base (a := 2) (by omega)
  let ℒ_base : InvertibleSheaf (quotient σM) :=
    (InvertibleSheaf.pullback (qDesc ≫ (projSpaceProdSpecIsoProjMvPoly O vg.T).inv ≫
      Limits.prod.fst)).obj (projSpaceTwistingSheafOne vg.T)
  have hℒ_base_eq : ((InvertibleSheaf.pullback (qProj ≫ 𝟙 _ ≫ Limits.prod.fst)).obj
      (projSpaceTwistingSheafOne vg.T)) = ℒ_base := by
    simp [ℒ_base, qProj, Category.assoc]
  have hiso_d : Nonempty ((TauCeti.tensorPow ℒ_base d).obj ≅
      (Scheme.Modules.pullback (projSymImmersionExplicit O T' j_base)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T' →₀ O)) 1)) := by
    rw [← hℒ_base_eq]
    exact ⟨hiso_base ≪≫ hpb_base.symm⟩
  have hiso_2d : Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow ℒ_base 2) d).obj ≅
      (Scheme.Modules.pullback (projSymImmersionExplicit O (Fin 2 → T') j_Ver)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O ((Fin 2 → T') →₀ O))
          1)) := by
    have hcls : LineBundleClass.mk (TauCeti.tensorPow (TauCeti.tensorPow ℒ_base 2) d) =
        LineBundleClass.mk (TauCeti.tensorPow
          ((InvertibleSheaf.pullback (j_base ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T'))
          2) := by
      have hd_cls : LineBundleClass.mk ℒ_base ^ d =
          LineBundleClass.mk ((InvertibleSheaf.pullback (j_base ≫ Limits.prod.fst)).obj
            (projSpaceTwistingSheafOne T')) := by
        rw [← LineBundleClass.mk_tensorPow, ← hℒ_base_eq]
        exact LineBundleClass.mk_eq_mk_iff.mpr ⟨hiso_base⟩
      rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, ← pow_mul, mul_comm 2 d,
        pow_mul, hd_cls, LineBundleClass.mk_tensorPow]
    exact ⟨(LineBundleClass.mk_eq_mk_iff.mp hcls).some ≪≫ hiso_Ver⟩
  exact ⟨vg, hσM, qDesc, T', inferInstance, d, hd, j_base, j_Ver,
    hred, hfin_π, hfin_q, hprop_q, hcomm, hj_cl, hj_snd', hjV_cl, hjV_snd.trans hj_snd',
    hiso_d, hiso_2d⟩

end QuotientDescentAndEmbedding

end Lib.HilbertModularForms.Silliman.ConstTerm
