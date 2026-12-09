module

public import Lib.HilbertModularForms.Geometry.Engine.CartierHasseGlobal
public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSheaf
public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1Etale
public import Lib.Speed
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.HilbertModularForms.Geometry.Engine.SchemeHodgeGlobal

/-!
# Global Cartier–Hasse Producer for Abelian Schemes over `𝔽_p`-Schemes

Direct Cartier matrices on étale charts (`cartierMatrixOfEtaleChart`, `GL_g` conjugation,
Frobenius base change of `hodgeLine`), `tensorPowTrivCover`, and the producer
`AbelianCartierHasseData` → `GlobalCartierHasseData`, `H`, `H^n`, Hartogs extension,
base change along `Spec R ⟶ S`, and Tate evaluation `H = 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory KaehlerDifferential Limits Matrix MonoidalCategory
  NumberField Opposite TensorProduct TauCeti TauCeti.AlgebraicGeometry TauCeti.DeRham
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.Compactification
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

section EtaleGroupCartier
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Canonical `FrobTwist R A p hR`-basis of `Ω[A^(p) / FrobBase R p hR]` from `b`. -/
def twistedKaehlerBasis (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) {g : ℕ} (b : Module.Basis (Fin g) A Ω[A⁄R]) :
    Module.Basis (Fin g) (FrobTwist R A p hR) Ω[FrobTwist R A p hR ⁄ FrobBase R p hR] :=
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := FrobBase R p hR) (B := A)
  (b.baseChange (FrobTwist R A p hR)).map (KaehlerDifferential.tensorKaehlerEquiv R (FrobBase R p hR) A (FrobTwist R A p hR))

/-- Canonical `R`-basis of `R ⊗_{A, e} Ω[A⁄R]` induced by an `A`-basis `b` of `Ω[A⁄R]`. -/
def hodgeModuleBasis (e : A →ₐ[R] R) {g : ℕ} (b : Module.Basis (Fin g) A Ω[A⁄R]) :
    Module.Basis (Fin g) R (letI : Algebra A R := e.toRingHom.toAlgebra; R ⊗[A] Ω[A⁄R]) :=
  letI : Algebra A R := e.toRingHom.toAlgebra; b.baseChange R

/-- Concrete Cartier matrix of an invariant `A`-basis `b` on an étale group chart `(A, m, e)`. -/
def cartierMatrixOfEtaleChart (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) {g : ℕ}
    [Algebra (MvPolynomial (Fin g) R) A] [IsScalarTower R (MvPolynomial (Fin g) R) A] [Algebra.Etale (MvPolynomial (Fin g) R) A]
    (m : A →ₐ[R] A ⊗[R] A) (e : A →ₐ[R] R)
    (h_unit : ((Algebra.TensorProduct.lid R A).toAlgHom.comp (Algebra.TensorProduct.map e (AlgHom.id R A))).comp m = AlgHom.id R A)
    (b : Module.Basis (Fin g) A Ω[A⁄R]) (hb : ∀ i : Fin g, IsInvariantOneForm m ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (b i))) :
    Matrix (Fin g) (Fin g) R :=
  Matrix.of fun i j ↦ FrobBase.toRingEquiv (twistedZeroSection R A p hR e ((twistedKaehlerBasis p hR b).repr
    ((invCartier1EtaleEquiv R A p hR g).symm (deRhamH1Mk R A
      ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b i), d_eq_zero_of_isInvariantOneForm m e h_unit b hb (hb i)⟩)) j))

private lemma twistedZeroSection_one_tmul_algebraMap (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (e : A →ₐ[R] R) (r : R) :
    FrobBase.toRingEquiv (twistedZeroSection R A p hR e ((1 : FrobBase R p hR) ⊗ₜ[R] algebraMap R A r)) = r ^ p := by
  have h1 : twistedZeroSection R A p hR e ((1 : FrobBase R p hR) ⊗ₜ[R] algebraMap R A r) = algebraMap R (FrobBase R p hR) r := by
    unfold twistedZeroSection; erw [Algebra.TensorProduct.lift_tmul]; rw [map_one, one_mul]; simp [AlgHom.commutes]
  rw [h1]; change (FrobBase.toRingEquiv (hR := hR)) ((FrobBase.toRingEquiv (hR := hR)).symm (TauCeti.powRingHom R p hR r)) = r ^ p
  rw [(FrobBase.toRingEquiv (hR := hR)).apply_symm_apply, TauCeti.powRingHom_apply]

/-- `GL_g(R)` change-of-basis conjugation law `C(b₂) = M * C(b₁) * (M⁻¹)^(p)`. -/
theorem cartierMatrixOfEtaleChart_changeBasis (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) {g : ℕ}
    [Algebra (MvPolynomial (Fin g) R) A] [IsScalarTower R (MvPolynomial (Fin g) R) A] [Algebra.Etale (MvPolynomial (Fin g) R) A]
    (m : A →ₐ[R] A ⊗[R] A) (e : A →ₐ[R] R)
    (h_unit : ((Algebra.TensorProduct.lid R A).toAlgHom.comp (Algebra.TensorProduct.map e (AlgHom.id R A))).comp m = AlgHom.id R A)
    (b₁ b₂ : Module.Basis (Fin g) A Ω[A⁄R])
    (hb₁ : ∀ i : Fin g, IsInvariantOneForm m ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₁ i)))
    (hb₂ : ∀ i : Fin g, IsInvariantOneForm m ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₂ i)))
    (M : GL (Fin g) R) (hM : ∀ i : Fin g, b₂ i = ∑ k : Fin g, algebraMap R A (M i k) • b₁ k) :
    cartierMatrixOfEtaleChart p hR m e h_unit b₂ hb₂ =
      (M : Matrix (Fin g) (Fin g) R) * cartierMatrixOfEtaleChart p hR m e h_unit b₁ hb₁ *
        frobMatrix R p hR ((M⁻¹ : GL (Fin g) R) : Matrix (Fin g) (Fin g) R) := by
  let Cinv := invCartier1EtaleEquiv R A p hR g; let b₁' := twistedKaehlerBasis p hR b₁; let b₂' := twistedKaehlerBasis p hR b₂
  let w (k : Fin g) := Cinv.symm (deRhamH1Mk R A ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₁ k), d_eq_zero_of_isInvariantOneForm m e h_unit b₁ hb₁ (hb₁ k)⟩)
  have hb₁_eq (l : Fin g) : b₁ l = ∑ j : Fin g, algebraMap R A ((M⁻¹ : GL (Fin g) R) l j) • b₂ j := by
    have hinv (k : Fin g) : (∑ j : Fin g, (M⁻¹ : GL (Fin g) R) l j * M j k) = if l = k then 1 else 0 := by
      change (((M⁻¹ : GL (Fin g) R) : Matrix (Fin g) (Fin g) R) * (M : Matrix (Fin g) (Fin g) R)) l k = (1 : Matrix (Fin g) (Fin g) R) l k
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc b₁ l = ∑ k : Fin g, (if l = k then (1 : A) else 0) • b₁ k := by simp
      _ = ∑ k : Fin g, algebraMap R A (∑ j : Fin g, (M⁻¹ : GL (Fin g) R) l j * M j k) • b₁ k := Finset.sum_congr rfl fun k _ ↦ by rw [hinv k]; split_ifs <;> simp
      _ = ∑ j : Fin g, algebraMap R A ((M⁻¹ : GL (Fin g) R) l j) • ∑ k : Fin g, algebraMap R A (M j k) • b₁ k := by
        simp only [map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
      _ = ∑ j : Fin g, algebraMap R A ((M⁻¹ : GL (Fin g) R) l j) • b₂ j := Finset.sum_congr rfl fun j _ ↦ by rw [← hM j]
  have hb₁'_eq (l : Fin g) : b₁' l = ∑ j : Fin g, ((1 : FrobBase R p hR) ⊗ₜ[R] algebraMap R A ((M⁻¹ : GL (Fin g) R) l j)) • b₂' j := by
    let _ := Algebra.TensorProduct.rightAlgebra (R := R) (A := FrobBase R p hR) (B := A)
    have hbase : b₁.baseChange (FrobTwist R A p hR) l = ∑ j : Fin g, ((1 : FrobBase R p hR) ⊗ₜ[R] algebraMap R A ((M⁻¹ : GL (Fin g) R) l j)) • b₂.baseChange (FrobTwist R A p hR) j := by
      simp only [Module.Basis.baseChange_apply, hb₁_eq, TensorProduct.tmul_sum, TensorProduct.tmul_smul]; rfl
    simpa [b₁', b₂', twistedKaehlerBasis] using congrArg (KaehlerDifferential.tensorKaehlerEquiv R (FrobBase R p hR) A (FrobTwist R A p hR)) hbase
  have hCinv_symm (i : Fin g) : Cinv.symm (deRhamH1Mk R A ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₂ i), d_eq_zero_of_isInvariantOneForm m e h_unit b₂ hb₂ (hb₂ i)⟩) =
      ∑ k : Fin g, (FrobBase.toRingEquiv (hR := hR)).symm (M i k) • w k := by
    have hr (r : R) (ω : deRhamCycles1 R A) : r • deRhamH1Mk R A ω =
        deRhamH1Mk R A ⟨algebraMap R A r • ω.1, by rw [algebraMap_smul]; exact Submodule.smul_mem _ r ω.2⟩ := by rw [← LinearMap.map_smul]; congr 1
    have hde : deRhamH1Mk R A ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₂ i), d_eq_zero_of_isInvariantOneForm m e h_unit b₂ hb₂ (hb₂ i)⟩ =
        ∑ k : Fin g, M i k • deRhamH1Mk R A ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₁ k), d_eq_zero_of_isInvariantOneForm m e h_unit b₁ hb₁ (hb₁ k)⟩ := by
      simp only [hr, ← _root_.map_sum (deRhamH1Mk R A)]; congr 1; apply Subtype.ext; simp only [Submodule.coe_sum]
      change (exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₂ i) = ∑ k : Fin g, algebraMap R A (M i k) • (exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₁ k)
      rw [hM i, _root_.map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hde]; trans ∑ k : Fin g, Cinv.symm (M i k • deRhamH1Mk R A ⟨(exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₁ k), d_eq_zero_of_isInvariantOneForm m e h_unit b₁ hb₁ (hb₁ k)⟩)
    · exact _root_.map_sum Cinv.symm.toAddMonoidHom _ Finset.univ
    · exact Finset.sum_congr rfl fun k _ ↦ Cinv.symm.map_smulₛₗ (M i k) _
  ext i j; simp only [cartierMatrixOfEtaleChart, Matrix.of_apply, Matrix.mul_apply, frobMatrix, Matrix.map_apply]
  have hsum_repr (v : Ω[FrobTwist R A p hR ⁄ FrobBase R p hR]) :
      b₂'.repr v j = ∑ l : Fin g, b₁'.repr v l * ((1 : FrobBase R p hR) ⊗ₜ[R] algebraMap R A ((M⁻¹ : GL (Fin g) R) l j)) := by
    conv_lhs => rw [← b₁'.sum_repr v]
    simp only [_root_.map_sum, LinearEquiv.map_smul, hb₁'_eq, Module.Basis.repr_self]
    change (Finsupp.applyAddHom j) (∑ x : Fin g, (b₁'.repr v) x • ∑ x_1 : Fin g, (1 ⊗ₜ[R] algebraMap R A ((M⁻¹ : GL (Fin g) R) x x_1)) • Finsupp.single x_1 1) = _
    rw [_root_.map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finsupp.applyAddHom_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    change _ * (Finsupp.applyAddHom j) (∑ x_1 : Fin g, _) = _; rw [_root_.map_sum]; simp [Finsupp.single_apply]
  rw [hCinv_symm i]; trans FrobBase.toRingEquiv (twistedZeroSection R A p hR e (∑ k : Fin g, b₂'.repr ((FrobBase.toRingEquiv (hR := hR)).symm (M i k) • w k) j))
  · congr 2; exact _root_.map_sum ((Finsupp.applyAddHom j).comp b₂'.repr.toAddMonoidHom) _ Finset.univ
  rw [_root_.map_sum, _root_.map_sum]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← algebraMap_smul (FrobTwist R A p hR), b₂'.repr.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hsum_repr (w k), Finset.mul_sum, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [map_mul, map_mul, map_mul, map_mul, twistedZeroSection_one_tmul_algebraMap]
  have hfst : FrobBase.toRingEquiv (twistedZeroSection R A p hR e (algebraMap (FrobBase R p hR) (FrobTwist R A p hR) ((FrobBase.toRingEquiv (hR := hR)).symm (M i k)))) = M i k := by
    change FrobBase.toRingEquiv (twistedZeroSection R A p hR e (((FrobBase.toRingEquiv (hR := hR)).symm (M i k)) ⊗ₜ[R] (1 : A))) = M i k
    unfold twistedZeroSection; erw [Algebra.TensorProduct.lift_tmul]; rw [map_one, mul_one]; exact (FrobBase.toRingEquiv (hR := hR)).apply_symm_apply _
  rw [hfst, TauCeti.powRingHom_apply]; ring

/-- Local Hasse determinant cocycle for `cartierMatrixOfEtaleChart`. -/
theorem localCartierHasse_etaleChart_cocycle (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) {g : ℕ}
    [Algebra (MvPolynomial (Fin g) R) A] [IsScalarTower R (MvPolynomial (Fin g) R) A] [Algebra.Etale (MvPolynomial (Fin g) R) A]
    (m : A →ₐ[R] A ⊗[R] A) (e : A →ₐ[R] R)
    (h_unit : ((Algebra.TensorProduct.lid R A).toAlgHom.comp (Algebra.TensorProduct.map e (AlgHom.id R A))).comp m = AlgHom.id R A)
    (b₁ b₂ : Module.Basis (Fin g) A Ω[A⁄R])
    (hb₁ : ∀ i : Fin g, IsInvariantOneForm m ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₁ i)))
    (hb₂ : ∀ i : Fin g, IsInvariantOneForm m ((exteriorPower.oneEquiv A Ω[A⁄R]).symm (b₂ i)))
    (M : GL (Fin g) R) (hM : ∀ i : Fin g, b₂ i = ∑ k : Fin g, algebraMap R A (M i k) • b₁ k) :
    localCartierHasse R (cartierMatrixOfEtaleChart p hR m e h_unit b₂ hb₂) * ((M : Matrix (Fin g) (Fin g) R).det) ^ (p - 1) =
      localCartierHasse R (cartierMatrixOfEtaleChart p hR m e h_unit b₁ hb₁) := by
  rw [cartierMatrixOfEtaleChart_changeBasis p hR m e h_unit b₁ b₂ hb₁ hb₂ M hM]; exact localCartierHasse_cocycle R p hR M _

/-- Relative Frobenius of `A : AbelianScheme (Spec (.of R))` (`[CharP R p]`) as a group-scheme
homomorphism `A ⟶ A.baseChange F_S`, with Frobenius base change of `hodgeLine R A g`. -/
theorem abelianScheme_frobenius_hodgeLine_iso (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let S := Spec (.of R); let hR : (p : R) = 0 := CharP.cast_eq_zero R p
    let hS : (p : Γ(S, ⊤)) = 0 := by simpa using congrArg (Scheme.ΓSpecIso (.of R)).inv hR
    let F_S := S.frobenius p hS; let _ : Algebra R R := (TauCeti.powRingHom R p hR).toAlgebra
    let F_Spec := Spec.map (CommRingCat.ofHom (algebraMap R R))
    haveI : SmoothOfRelativeDimension g (A.baseChange F_Spec).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom F_Spec))
    F_S = F_Spec ∧ Nonempty ((Grp.mk A.toOver) ⟶ (Over.pullback F_S).mapGrp.obj (Grp.mk A.toOver)) ∧
    Nonempty (((InvertibleSheaf.pullback F_Spec).obj (hodgeLine R A g)).obj ≅ (hodgeLine R (A.baseChange F_Spec) g).obj) := by
  intro S hR hS F_S _ F_Spec
  exact ⟨by simpa [F_S, F_Spec] using (Scheme.Spec_map_powRingHom (CommRingCat.of R) hR).symm,
    ⟨Scheme.relativeFrobeniusGrpHom S p hS (Grp.mk A.toOver)⟩, hodgeLine_baseChange_iso A g⟩
end EtaleGroupCartier

section TensorPowCover
private lemma hom_app_map {X : Scheme.{0}} {F G : X.Modules} (φ : F ⟶ G) {U W : X.Opens} (i : W ⟶ U) (s : Γ(F, U)) :
    G.presheaf.map i.op (φ.app U s) = φ.app W (F.presheaf.map i.op s) := (ConcreteCategory.congr_hom (φ.val.naturality i.op) s).symm

private lemma hom_app_smul {X : Scheme.{0}} {F G : X.Modules} (φ : F ⟶ G) (W : X.Opens) (r : Γ(X, W)) (s : Γ(F, W)) :
    φ.app W (r • s) = r • φ.app W s := (φ.val.app (op W)).hom.map_smul r s

/-- Constant section of `M.over U` determined by `s : Γ(M, U)`. -/
def constSectionsOver {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) : (M.over U).sections :=
  PresheafOfModules.sectionsMk (fun V ↦ M.presheaf.map V.unop.hom.op s) fun {V₁ V₂} f ↦ by
    change (M.presheaf.map V₁.unop.hom.op ≫ M.presheaf.map f.unop.left.op) s = M.presheaf.map V₂.unop.hom.op s
    rw [← M.presheaf.map_comp, ← op_comp, Over.w f.unop]

/-- Construct a local trivialization `free PUnit ≅ M.over U` from a basis section `s : Γ(M, U)`. -/
def isoFreeOverOfBasis {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U))
    (hs : ∀ (W : X.Opens) (i : W ⟶ U), Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map i.op s) :
    SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U :=
  have : IsIso ((M.over U).unitHomEquiv.symm (constSectionsOver M U s)) :=
    TauCeti.SheafOfModules.isIso_unitHomEquiv_symm _ fun V ↦ hs V.unop.left V.unop.hom
  TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over U) ≪≫ asIso ((M.over U).unitHomEquiv.symm (constSectionsOver M U s))

/-- Canonical `(gen_i)^{⊗k}` basis section of `(TauCeti.tensorPow ω k).obj` over `C.opens i`. -/
def tensorPowBasisSection {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) (i : C.ι) :
    Γ((TauCeti.tensorPow ω k).obj, C.opens i) :=
  ((eqToIso (InvertibleSheaf.tensorPow_obj ω k).symm).hom.app (C.opens i)) (tensorPowSection (trivializationGenerator ω.obj (C.triv i)) k)

/-- Bijectivity of scalar multiples of `(gen_i)^{⊗k}` on opens `W ≤ C.opens i`. -/
theorem tensorPow_basis_bijective {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ)
    (i : C.ι) (W : S.Opens) (j : W ⟶ C.opens i) :
    Function.Bijective fun r : Γ(S, W) ↦ r • (TauCeti.tensorPow ω k).obj.presheaf.map j.op (tensorPowBasisSection ω C k i) := by
  let e := eqToIso (InvertibleSheaf.tensorPow_obj ω k).symm
  have he (W' : S.Opens) (j' : W' ⟶ C.opens i) : Function.Bijective fun r : Γ(S, W') ↦ r • ω.obj.presheaf.map j'.op (trivializationGenerator ω.obj (C.triv i)) := by
    have hfn : (fun r : Γ(S, W') ↦ r • ω.obj.presheaf.map j'.op (trivializationGenerator ω.obj (C.triv i))) = (trivializationCoordinate ω.obj (C.triv i) j').symm := funext fun r ↦ by
      apply (trivializationCoordinate ω.obj (C.triv i) j').injective; rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, trivializationCoordinate_map_trivializationGenerator, smul_eq_mul, mul_one]
    rw [hfn]; exact (trivializationCoordinate ω.obj (C.triv i) j').symm.bijective
  have hb := bijective_smul_tensorPowSection (trivializationGenerator ω.obj (C.triv i)) he k W j
  have : IsIso (e.hom.app W) := ⟨e.inv.app W, by rw [← Hom.comp_app, e.hom_inv_id]; rfl, by rw [← Hom.comp_app, e.inv_hom_id]; rfl⟩
  have hfn : (fun r : Γ(S, W) ↦ r • (TauCeti.tensorPow ω k).obj.presheaf.map j.op (tensorPowBasisSection ω C k i)) =
      (e.hom.app W) ∘ fun r : Γ(S, W) ↦ r • (TauCeti.tensorPow ω.obj k).presheaf.map j.op (tensorPowSection (trivializationGenerator ω.obj (C.triv i)) k) :=
    funext fun r ↦ by rw [Function.comp_apply, hom_app_smul, ← hom_app_map e.hom j]; rfl
  rw [hfn]; exact (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp hb

/-- Local trivialization of `TauCeti.tensorPow ω k` on `C.opens i` generated by `(gen_i)^{⊗k}`. -/
def tensorPowTrivOn {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) (i : C.ι) :
    SheafOfModules.free (R := S.ringCatSheaf.over (C.opens i)) PUnit ≅ (TauCeti.tensorPow ω k).obj.over (C.opens i) :=
  isoFreeOverOfBasis (TauCeti.tensorPow ω k).obj (C.opens i) (tensorPowBasisSection ω C k i) (tensorPow_basis_bijective ω C k i)

/-- Coordinate and inverse unit relating `trivializationGenerator` of `tensorPowTrivOn` to `(gen_i)^{⊗k}`. -/
def tensorPowCoord {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) (i : C.ι) : Γ(S, C.opens i) :=
  trivializationCoordinate (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) (𝟙 (C.opens i)) (tensorPowBasisSection ω C k i)

def tensorPowUnit {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) (i : C.ι) : Γ(S, C.opens i) :=
  ((tensorPow_basis_bijective ω C k i (C.opens i) (𝟙 (C.opens i))).surjective
    (trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i))).choose

private lemma tensorPowBasisSection_eq_coord_smul {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) (i : C.ι) :
    tensorPowBasisSection ω C k i = tensorPowCoord ω C k i • trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) := by
  have h := eq_trivializationCoordinate_smul_map_trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) (𝟙 (C.opens i)) (tensorPowBasisSection ω C k i)
  rwa [op_id, (TauCeti.tensorPow ω k).obj.presheaf.map_id, ConcreteCategory.id_apply] at h

private lemma trivializationGenerator_tensorPowTrivOn_eq_unit_smul {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) (i : C.ι) :
    trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) = tensorPowUnit ω C k i • tensorPowBasisSection ω C k i := by
  have h : tensorPowUnit ω C k i • (TauCeti.tensorPow ω k).obj.presheaf.map (𝟙 (C.opens i)).op (tensorPowBasisSection ω C k i) =
      trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) :=
    ((tensorPow_basis_bijective ω C k i (C.opens i) (𝟙 (C.opens i))).surjective _).choose_spec
  rw [op_id, (TauCeti.tensorPow ω k).obj.presheaf.map_id, ConcreteCategory.id_apply] at h; exact h.symm

private lemma tensorPowUnit_mul_coord {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) (i : C.ι) :
    tensorPowUnit ω C k i * tensorPowCoord ω C k i = 1 := by
  have h : (tensorPowUnit ω C k i * tensorPowCoord ω C k i) • trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) =
      trivializationGenerator (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) := by
    rw [mul_smul, ← tensorPowBasisSection_eq_coord_smul, ← trivializationGenerator_tensorPowTrivOn_eq_unit_smul]
  have h2 := congrArg (trivializationCoordinate (TauCeti.tensorPow ω k).obj (tensorPowTrivOn ω C k i) (𝟙 (C.opens i))) h
  rwa [LinearEquiv.map_smul, trivializationCoordinate_trivializationGenerator, smul_eq_mul, mul_one] at h2

/-- Matching `InvertibleTrivCover (TauCeti.tensorPow ω k)` with transition scalars `u_i · C.trans_{ij}^k · u_j⁻¹`. -/
abbrev tensorPowTrivCover {S : Scheme.{0}} (ω : InvertibleSheaf S) (C : InvertibleTrivCover ω) (k : ℕ) :
    InvertibleTrivCover (TauCeti.tensorPow ω k) where
  ι := C.ι; opens := C.opens; cover := C.cover; triv := tensorPowTrivOn ω C k
  trans i j := S.presheaf.map (homOfLE (inf_le_left : C.opens i ⊓ C.opens j ≤ C.opens i)).op (tensorPowUnit ω C k i) *
    (C.trans i j) ^ k * S.presheaf.map (homOfLE (inf_le_right : C.opens i ⊓ C.opens j ≤ C.opens j)).op (tensorPowCoord ω C k j)
  trans_spec i j := by
    let e := eqToIso (InvertibleSheaf.tensorPow_obj ω k).symm
    have hL : (TauCeti.tensorPow ω k).obj.presheaf.map (homOfLE (inf_le_left : C.opens i ⊓ C.opens j ≤ C.opens i)).op (tensorPowBasisSection ω C k i) =
        C.trans i j ^ k • (TauCeti.tensorPow ω k).obj.presheaf.map (homOfLE (inf_le_right : C.opens i ⊓ C.opens j ≤ C.opens j)).op (tensorPowBasisSection ω C k j) := by
      dsimp only [tensorPowBasisSection]; rw [hom_app_map e.hom, hom_app_map e.hom, ← hom_app_smul e.hom, map_tensorPowSection, map_tensorPowSection, C.trans_spec i j, tensorPowSection_smul]
    trans (S.presheaf.map (homOfLE (inf_le_left : C.opens i ⊓ C.opens j ≤ C.opens i)).op (tensorPowUnit ω C k i) * C.trans i j ^ k) •
        (TauCeti.tensorPow ω k).obj.presheaf.map (homOfLE (inf_le_right : C.opens i ⊓ C.opens j ≤ C.opens j)).op (tensorPowBasisSection ω C k j)
    · rw [trivializationGenerator_tensorPowTrivOn_eq_unit_smul, Scheme.Modules.map_smul, hL, smul_smul]
    · rw [tensorPowBasisSection_eq_coord_smul (i := j), Scheme.Modules.map_smul, smul_smul]
end TensorPowCover

section AbelianCartierHasseProducer
/-- Concrete abelian-scheme input over an `𝔽_p`-scheme `S`: affine trivializing cover `{U_i}`
of `ω`, local identifications with `hodgeLine = det(e^* Ω¹_{A/S})`, `GL_g`-transitions `g_{ij}`,
and Cartier matrices `C_i` satisfying `res_i(C_i) = g_{ij} · res_j(C_j) · (g_{ij}^(p))⁻¹`. -/
structure AbelianCartierHasseData {S : Scheme.{0}} (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)
    (g : ℕ) (A : AbelianScheme S) [SmoothOfRelativeDimension g A.toOver.hom] (ω : InvertibleSheaf S) where
  ι : Type
  opens : ι → S.Opens
  isAffine : ∀ i : ι, IsAffineOpen (opens i)
  cover : ⨆ i : ι, opens i = ⊤
  triv : ∀ i : ι, SheafOfModules.free (R := S.ringCatSheaf.over (opens i)) PUnit ≅ ω.obj.over (opens i)
  hodgeIso : ∀ i : ι,
    haveI : SmoothOfRelativeDimension g (A.baseChange (isAffine i).fromSpec).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom (isAffine i).fromSpec))
    Nonempty (((InvertibleSheaf.pullback (isAffine i).fromSpec).obj ω).obj ≅ (hodgeLine Γ(S, opens i) (A.baseChange (isAffine i).fromSpec) g).obj)
  transMat : (i j : ι) → GL (Fin g) Γ(S, opens i ⊓ opens j)
  triv_cocycle : ∀ i j : ι, ω.obj.presheaf.map (homOfLE (inf_le_left : opens i ⊓ opens j ≤ opens i)).op (trivializationGenerator ω.obj (triv i)) =
    ((transMat i j : Matrix (Fin g) (Fin g) Γ(S, opens i ⊓ opens j)).det) • ω.obj.presheaf.map (homOfLE (inf_le_right : opens i ⊓ opens j ≤ opens j)).op (trivializationGenerator ω.obj (triv j))
  cartierMat : (i : ι) → Matrix (Fin g) (Fin g) Γ(S, opens i)
  cartierMat_cocycle : ∀ i j : ι, (cartierMat i).map (S.presheaf.map (homOfLE (inf_le_left : opens i ⊓ opens j ≤ opens i)).op).hom =
    (transMat i j : Matrix (Fin g) (Fin g) Γ(S, opens i ⊓ opens j)) * (cartierMat j).map (S.presheaf.map (homOfLE (inf_le_right : opens i ⊓ opens j ≤ opens j)).op).hom *
      frobMatrix Γ(S, opens i ⊓ opens j) p (Scheme.natCast_app_eq_zero hS (opens i ⊓ opens j)) (((transMat i j)⁻¹ : GL (Fin g) Γ(S, opens i ⊓ opens j)) : Matrix (Fin g) (Fin g) Γ(S, opens i ⊓ opens j))

namespace AbelianCartierHasseData
variable {S : Scheme.{0}} {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0}
  {g : ℕ} {A : AbelianScheme S} [SmoothOfRelativeDimension g A.toOver.hom] {ω : InvertibleSheaf S} (D : AbelianCartierHasseData p hS g A ω)

/-- Trivializing cover of `ω` extracted from `AbelianCartierHasseData`. -/
abbrev toInvertibleTrivCover : InvertibleTrivCover ω where
  ι := D.ι; opens := D.opens; cover := D.cover; triv := D.triv
  trans i j := (D.transMat i j : Matrix (Fin g) (Fin g) Γ(S, D.opens i ⊓ D.opens j)).det; trans_spec := D.triv_cocycle

/-- Concrete `GlobalCartierHasseData` built from `AbelianCartierHasseData`. -/
abbrev toGlobalCartierHasseData : GlobalCartierHasseData p hS g where
  ι := D.ι; opens := D.opens; cover := D.cover; transMat := D.transMat; sectionLocal i := localCartierHasse Γ(S, D.opens i) (D.cartierMat i)
  gluing i j := by
    have hcoc := localCartierHasse_cocycle Γ(S, D.opens i ⊓ D.opens j) p (Scheme.natCast_app_eq_zero hS (D.opens i ⊓ D.opens j))
      (D.transMat i j) ((D.cartierMat j).map (S.presheaf.map (homOfLE (inf_le_right : D.opens i ⊓ D.opens j ≤ D.opens j)).op).hom)
    rw [← D.cartierMat_cocycle i j] at hcoc
    have hdet {U : S.Opens} (hU : D.opens i ⊓ D.opens j ≤ U) (M : Matrix (Fin g) (Fin g) Γ(S, U)) :
        S.presheaf.map (homOfLE hU).op (localCartierHasse Γ(S, U) M) = localCartierHasse Γ(S, D.opens i ⊓ D.opens j) (M.map (S.presheaf.map (homOfLE hU).op).hom) :=
      RingHom.map_det (S.presheaf.map (homOfLE hU).op).hom M
    rw [hdet inf_le_left, hdet inf_le_right, ← hcoc, mul_comm]

/-- Matching `InvertibleTrivCover` of `ω^{⊗(p-1)}`. -/
abbrev toTensorPowTrivCover : InvertibleTrivCover (TauCeti.tensorPow ω (p - 1)) := tensorPowTrivCover ω D.toInvertibleTrivCover (p - 1)

/-- Existence of the glued global Cartier–Hasse section `H ∈ Γ(ω^{⊗(p-1)}, ⊤)`. -/
theorem exists_globalCartierHasseSection :
    ∃ H : Γ((TauCeti.tensorPow ω (p - 1)).obj, ⊤), ∀ i : D.ι,
      (TauCeti.tensorPow ω (p - 1)).obj.presheaf.map (D.opens i).leTop.op H =
        localCartierHasse Γ(S, D.opens i) (D.cartierMat i) • tensorPowBasisSection ω D.toInvertibleTrivCover (p - 1) i := by
  let C := D.toInvertibleTrivCover; let sec (i : D.ι) := localCartierHasse Γ(S, D.opens i) (D.cartierMat i) * tensorPowCoord ω C (p - 1) i
  obtain ⟨H, hH, -⟩ := exists_unique_globalSection_of_cocycle (TauCeti.tensorPow ω (p - 1)) D.toTensorPowTrivCover sec fun i j ↦ by
    let pL := (homOfLE (inf_le_left : D.opens i ⊓ D.opens j ≤ D.opens i)).op; let pR := (homOfLE (inf_le_right : D.opens i ⊓ D.opens j ≤ D.opens j)).op
    have huc : S.presheaf.map pL (tensorPowUnit ω C (p - 1) i) * S.presheaf.map pL (tensorPowCoord ω C (p - 1) i) = 1 := by rw [← map_mul, tensorPowUnit_mul_coord, map_one]
    have hgl : S.presheaf.map pR (localCartierHasse Γ(S, D.opens j) (D.cartierMat j)) = (D.transMat i j : Matrix (Fin g) (Fin g) _).det ^ (p - 1) * S.presheaf.map pL (localCartierHasse Γ(S, D.opens i) (D.cartierMat i)) := D.toGlobalCartierHasseData.gluing i j
    change S.presheaf.map pR (sec j) = (S.presheaf.map pL (tensorPowUnit ω C (p - 1) i) * (D.transMat i j : Matrix (Fin g) (Fin g) _).det ^ (p - 1) * S.presheaf.map pR (tensorPowCoord ω C (p - 1) j)) * S.presheaf.map pL (sec i)
    dsimp only [sec]; rw [map_mul, map_mul, hgl]
    calc _ = (1 : Γ(S, D.opens i ⊓ D.opens j)) * _ := (one_mul _).symm
      _ = (S.presheaf.map pL (tensorPowUnit ω C (p - 1) i) * S.presheaf.map pL (tensorPowCoord ω C (p - 1) i)) * _ := by rw [huc]
      _ = _ := by ring
  refine ⟨H, fun i ↦ ?_⟩; rw [hH i, mul_smul, ← tensorPowBasisSection_eq_coord_smul]

/-- The global Cartier–Hasse invariant section `H ∈ Γ(ω^{⊗(p-1)}, ⊤)`. -/
def globalCartierHasseSection : Γ((TauCeti.tensorPow ω (p - 1)).obj, ⊤) := Classical.choose D.exists_globalCartierHasseSection

/-- Local formula `H|_{U_i} = det(C_i) • (gen_i)^{⊗(p-1)}` on each chart `U_i`. -/
theorem globalCartierHasseSection_local (i : D.ι) : (TauCeti.tensorPow ω (p - 1)).obj.presheaf.map (D.opens i).leTop.op D.globalCartierHasseSection =
    localCartierHasse Γ(S, D.opens i) (D.cartierMat i) • tensorPowBasisSection ω D.toInvertibleTrivCover (p - 1) i := Classical.choose_spec D.exists_globalCartierHasseSection i

/-- Nonvanishing locus characterization: `x ∈ D(H)` iff `x ∈ D(det(C_i))` on `U_i`. -/
theorem mem_nonvanishingLocus_globalCartierHasseSection_iff (i : D.ι) {x : S} (hx : x ∈ D.opens i) :
    x ∈ (TauCeti.tensorPow ω (p - 1)).obj.nonvanishingLocus D.globalCartierHasseSection ↔ x ∈ S.basicOpen (localCartierHasse Γ(S, D.opens i) (D.cartierMat i)) := by
  have hloc (j : D.ι) : (TauCeti.tensorPow ω (p - 1)).obj.presheaf.map (D.opens j).leTop.op D.globalCartierHasseSection =
      (localCartierHasse Γ(S, D.opens j) (D.cartierMat j) * tensorPowCoord ω D.toInvertibleTrivCover (p - 1) j) •
        trivializationGenerator (TauCeti.tensorPow ω (p - 1)).obj (D.toTensorPowTrivCover.triv j) := by rw [D.globalCartierHasseSection_local j, tensorPowBasisSection_eq_coord_smul, smul_smul]
  rw [mem_nonvanishingLocus_iff_local_basicOpen (TauCeti.tensorPow ω (p - 1)) D.toTensorPowTrivCover D.globalCartierHasseSection _ hloc i hx,
    Scheme.basicOpen_mul, S.basicOpen_of_isUnit (isUnit_iff_exists_inv.mpr ⟨tensorPowUnit ω D.toInvertibleTrivCover (p - 1) i, (mul_comm _ _).trans (tensorPowUnit_mul_coord ω D.toInvertibleTrivCover (p - 1) i)⟩)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

/-- All powers `H^n ∈ Γ(ω^{⊗ n(p-1)}, ⊤)` preserving the ordinary nonvanishing locus for `n ≥ 1`. -/
theorem exists_globalCartierHassePow (n : ℕ) : ∃ Hn : Γ((TauCeti.tensorPow ω (n * (p - 1))).obj, ⊤),
    1 ≤ n → (TauCeti.tensorPow ω (n * (p - 1))).obj.nonvanishingLocus Hn = (TauCeti.tensorPow ω (p - 1)).obj.nonvanishingLocus D.globalCartierHasseSection :=
  exists_cartierHasse_pow_section p ω D.globalCartierHasseSection n
end AbelianCartierHasseData
end AbelianCartierHasseProducer

section HartogsBaseChangeTate
/-- Transport global sections of `L₂` on an open `j : U ⟶ Y` to `Γ(L₁, j.opensRange)`. -/
def restrictSectionOfIso {Y U : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j] (L₁ : InvertibleSheaf Y) (L₂ : InvertibleSheaf U)
    (e : ((InvertibleSheaf.pullback j).obj L₁).obj ≅ L₂.obj) (s : Γ(L₂.obj, ⊤)) : Γ(L₁.obj, j.opensRange) :=
  let iso1 : L₂.obj ≅ L₁.obj.restrict j := e.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback j).app L₁.obj).symm
  let hrange : j ''ᵁ ⊤ = j.opensRange := by ext x; simp
  L₁.obj.presheaf.map (eqToHom hrange.symm).op ((L₁.obj.restrictAppIso j ⊤).hom ((iso1.hom.app ⊤).hom s))

/-- Hartogs extension of all powers `H^n` (`n = 1` gives `H`) across a codim-`≥ 2` boundary on
any normal locally Noetherian compactification `Y` containing `S` as an open subscheme. -/
theorem exists_unique_cartierHassePow_hartogs_extend {Y S : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (j : S ⟶ Y) [IsOpenImmersion j] (hcodim : ∀ x ∉ j.opensRange, 2 ≤ Order.coheight x) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) {g : ℕ} (A : AbelianScheme S) [SmoothOfRelativeDimension g A.toOver.hom] (ω : InvertibleSheaf S)
    (ωY : InvertibleSheaf Y) (eω : ((InvertibleSheaf.pullback j).obj ωY).obj ≅ ω.obj) (D : AbelianCartierHasseData p hS g A ω) (n : ℕ) :
    ∃ (Hn : Γ((TauCeti.tensorPow ω (n * (p - 1))).obj, ⊤)),
      (1 ≤ n → (TauCeti.tensorPow ω (n * (p - 1))).obj.nonvanishingLocus Hn = (TauCeti.tensorPow ω (p - 1)).obj.nonvanishingLocus D.globalCartierHasseSection) ∧
      ∃! HY : Γ((TauCeti.tensorPow ωY (n * (p - 1))).obj, ⊤), (TauCeti.tensorPow ωY (n * (p - 1))).obj.presheaf.map j.opensRange.leTop.op HY =
        restrictSectionOfIso j (TauCeti.tensorPow ωY (n * (p - 1))) (TauCeti.tensorPow ω (n * (p - 1)))
          ((InvertibleSheaf.nonempty_pullback_tensorPow_iso j ωY (n * (p - 1))).some ≪≫ (InvertibleSheaf.nonempty_tensorPow_obj_iso ⟨eω⟩ (n * (p - 1))).some) Hn := by
  obtain ⟨Hn, hHn⟩ := D.exists_globalCartierHassePow n
  exact ⟨Hn, hHn, exists_unique_tensorPow_hartogs_extend ωY (n * (p - 1)) j.opensRange hcodim (restrictSectionOfIso j _ _ _ Hn)⟩

/-- Base change of `GlobalCartierHasseData` along an arbitrary morphism `f : T ⟶ S`. -/
def pullbackGlobalCartierHasseData {S T : Scheme.{0}} (f : T ⟶ S) {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0} {g : ℕ} (D : GlobalCartierHasseData p hS g) :
    GlobalCartierHasseData p (Scheme.natCast_eq_zero_of_hom f hS) g where
  ι := D.ι; opens i := f ⁻¹ᵁ D.opens i; cover := by rw [← Scheme.Hom.preimage_iSup, D.cover]; exact Scheme.Hom.preimage_top f
  transMat i j := (D.transMat i j).map (f.appLE (D.opens i ⊓ D.opens j) (f ⁻¹ᵁ D.opens i ⊓ f ⁻¹ᵁ D.opens j) (by rw [Scheme.Hom.preimage_inf])).hom
  sectionLocal i := f.appLE (D.opens i) (f ⁻¹ᵁ D.opens i) le_rfl (D.sectionLocal i)
  gluing i j := by
    let Uij := D.opens i ⊓ D.opens j; let V := f ⁻¹ᵁ D.opens i ⊓ f ⁻¹ᵁ D.opens j; have hle : V ≤ f ⁻¹ᵁ Uij := by rw [Scheme.Hom.preimage_inf]
    have hres {U : S.Opens} {W : T.Opens} (hU : Uij ≤ U) (hW : V ≤ W) (hUW : W ≤ f ⁻¹ᵁ U) (s : Γ(S, U)) :
        T.presheaf.map (homOfLE hW).op (f.appLE U W hUW s) = f.appLE Uij V hle (S.presheaf.map (homOfLE hU).op s) := by
      change (f.appLE U W hUW ≫ T.presheaf.map (homOfLE hW).op) s = (S.presheaf.map (homOfLE hU).op ≫ f.appLE Uij V hle) s; rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    rw [hres inf_le_right inf_le_right le_rfl, hres inf_le_left inf_le_left le_rfl, D.gluing i j, map_mul, map_pow]
    congr 2; exact RingHom.map_det (f.appLE Uij V hle).hom (D.transMat i j : Matrix (Fin g) (Fin g) _)

/-- Evaluation on `Spec (.of R) ⟶ S` landing in chart `D.opens i`, and `H = 1` at a Tate chart. -/
theorem pullback_cartierHasse_chart_and_tate {S : Scheme.{0}} {p : ℕ} [Fact p.Prime] {hS : (p : Γ(S, ⊤)) = 0} {g : ℕ}
    {A : AbelianScheme S} [SmoothOfRelativeDimension g A.toOver.hom] {ω : InvertibleSheaf S} (D : AbelianCartierHasseData p hS g A ω)
    {R : Type} [CommRing R] [CharP R p] (f : Spec (.of R) ⟶ S) (i : D.ι) (hf : ⊤ ≤ f ⁻¹ᵁ D.opens i) :
    let φ : Γ(S, D.opens i) →+* R := (Scheme.ΓSpecIso (.of R)).hom.hom.comp (f.appLE (D.opens i) ⊤ hf).hom
    (Scheme.ΓSpecIso (.of R)).hom (f.appLE (D.opens i) ⊤ hf (D.toGlobalCartierHasseData.sectionLocal i)) = localCartierHasse R ((D.cartierMat i).map φ) ∧
    (∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] (hg : g = Module.finrank ℚ F),
      (D.cartierMat i).map φ = hg ▸ tateCartierMatrix F R p →
      (Scheme.ΓSpecIso (.of R)).hom (f.appLE (D.opens i) ⊤ hf (D.toGlobalCartierHasseData.sectionLocal i)) = 1) := by
  intro φ; have hval : (Scheme.ΓSpecIso (.of R)).hom (f.appLE (D.opens i) ⊤ hf (D.toGlobalCartierHasseData.sectionLocal i)) =
      localCartierHasse R ((D.cartierMat i).map φ) := RingHom.map_det φ (D.cartierMat i)
  refine ⟨hval, fun {F} _ _ _ hg htate ↦ ?_⟩; subst hg; rw [hval, htate]; exact localCartierHasse_tate_eq_one R p
end HartogsBaseChangeTate

end Lib.HilbertModularForms.Geometry.Engine
