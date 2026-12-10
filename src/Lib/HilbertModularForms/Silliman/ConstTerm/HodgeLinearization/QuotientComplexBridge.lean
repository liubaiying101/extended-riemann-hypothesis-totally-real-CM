module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.IdealTorsionEtaleAux
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Complex Abelian Scheme Bridge between TauCeti and `New.IsAbelianScheme`

Connects TauCeti `AbelianScheme (Spec (.of ℂ))` with `[IsCommMonObj A.toOver]` to `New.AddObj`
and `New.IsAbelianScheme`, proving étaleness, finiteness, and surjectivity of `[m]` (`m ≠ 0`)
and wrapping `exists_iso_of_same_kernel_points` with a common-degree dual scaling.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open New
open scoped MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section AbelianSchemeAddObjBridge

/-- The additive group-object structure on `A.toOver` induced by `A.grpObj`. -/
@[instance_reducible]
def abelianSchemeAddGrpObj {S : Scheme.{0}} (A : AbelianScheme S) : AddGrpObj A.toOver where
  zero := η[A.toOver]
  add := μ[A.toOver]
  neg := ι[A.toOver]
  zero_add := A.grpObj.one_mul
  add_zero := A.grpObj.mul_one
  add_assoc := A.grpObj.mul_assoc
  left_neg := A.grpObj.left_inv
  right_neg := A.grpObj.right_inv

/-- Commutativity of `abelianSchemeAddGrpObj A` when `[IsCommMonObj A.toOver]`. -/
theorem abelianSchemeIsCommAddMonObj {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] :
    @IsCommAddMonObj (Over S) _ _ _ A.toOver (abelianSchemeAddGrpObj A).toAddMonObj :=
  @IsCommAddMonObj.mk (Over S) _ _ _ A.toOver (abelianSchemeAddGrpObj A).toAddMonObj
    (IsCommMonObj.mul_comm A.toOver)

lemma point_mul_eq_add_of_mul_eq_add {S : Scheme.{0}} {A : AbelianScheme S} [New.AddObj A.toOver]
    (hmul : μ[A.toOver] = AddMonObj.add (X := A.toOver)) {Z : Over S} (x y : Z ⟶ A.toOver) :
    x * y = x + y := by
  rw [Hom.mul_def, hmul, ← Hom.add_def]

lemma point_one_eq_zero_of_mul_eq_add {S : Scheme.{0}} {A : AbelianScheme S} [New.AddObj A.toOver]
    (hmul : μ[A.toOver] = AddMonObj.add (X := A.toOver)) (Z : Over S) :
    (1 : Z ⟶ A.toOver) = 0 := by
  have h := point_mul_eq_add_of_mul_eq_add hmul (1 : Z ⟶ A.toOver) 0
  rw [_root_.one_mul, add_zero] at h
  exact h.symm

lemma one_eq_zero_of_mul_eq_add {S : Scheme.{0}} {A : AbelianScheme S} [New.AddObj A.toOver]
    (hmul : μ[A.toOver] = AddMonObj.add (X := A.toOver)) :
    η[A.toOver] = AddMonObj.zero (X := A.toOver) := by
  have h := point_one_eq_zero_of_mul_eq_add hmul (𝟙_ (Over S))
  rw [Hom.one_def, Hom.zero_def, toUnit_unique (toUnit _) (𝟙 _),
    Category.id_comp, Category.id_comp] at h
  exact h

lemma point_zpow_nat_eq_nsmul_of_mul_eq_add {S : Scheme.{0}} {A : AbelianScheme S}
    [New.AddObj A.toOver] (hmul : μ[A.toOver] = AddMonObj.add (X := A.toOver))
    {Z : Over S} (x : Z ⟶ A.toOver) (n : ℕ) :
    x ^ (n : ℤ) = n • x := by
  induction n with
  | zero =>
    simp [point_one_eq_zero_of_mul_eq_add hmul]
  | succ k ih =>
    push_cast
    rw [zpow_add, zpow_one, ih, point_mul_eq_add_of_mul_eq_add hmul, add_smul, one_smul]

lemma mulByNatOver_eq_nsmul_id {S : Scheme.{0}} {A : AbelianScheme S} [IsCommMonObj A.toOver]
    [New.AddObj A.toOver] (hmul : μ[A.toOver] = AddMonObj.add (X := A.toOver)) (n : ℕ) :
    mulByNatOver A n = n • 𝟙 A.toOver := by
  rw [mulByNatHom_eq_zpow, point_zpow_nat_eq_nsmul_of_mul_eq_add hmul]

lemma isAdditive_toOverHom_of_mul_eq_add {S : Scheme.{0}} {A Q : AbelianScheme S}
    [New.AddObj A.toOver] [New.AddObj Q.toOver]
    (hmulA : μ[A.toOver] = AddMonObj.add (X := A.toOver))
    (hmulQ : μ[Q.toOver] = AddMonObj.add (X := Q.toOver)) (f : A ⟶ Q) :
    New.IsAdditive (AbelianScheme.toOverHom f) :=
  ⟨by rw [← one_eq_zero_of_mul_eq_add hmulA, ← one_eq_zero_of_mul_eq_add hmulQ]
      exact IsMonHom.one_hom _,
   by rw [← hmulA, ← hmulQ]
      exact IsMonHom.mul_hom _⟩

lemma isMonHom_of_isAdditive_of_mul_eq_add {S : Scheme.{0}} {A Q : AbelianScheme S}
    [New.AddObj A.toOver] [New.AddObj Q.toOver]
    (hmulA : μ[A.toOver] = AddMonObj.add (X := A.toOver))
    (hmulQ : μ[Q.toOver] = AddMonObj.add (X := Q.toOver))
    (f : A.toOver ⟶ Q.toOver) [New.IsAdditive f] :
    IsMonHom f :=
  ⟨by rw [one_eq_zero_of_mul_eq_add hmulA, one_eq_zero_of_mul_eq_add hmulQ]
      exact IsAddMonHom.zero_hom f,
   by rw [hmulA, hmulQ]
      exact IsAddMonHom.add_hom f⟩

/-- Lift an additive isomorphism `ψ : A.toOver ≅ B.toOver` between TauCeti abelian schemes
(whose `AddObj` structures match `μ`) to an isomorphism in `AbelianScheme S`. -/
def abelianSchemeIsoOfAdditiveIso {S : Scheme.{0}} {A B : AbelianScheme S}
    [New.AddObj A.toOver] [New.AddObj B.toOver]
    (hmulA : μ[A.toOver] = AddMonObj.add (X := A.toOver))
    (hmulB : μ[B.toOver] = AddMonObj.add (X := B.toOver))
    (ψ : A.toOver ≅ B.toOver) [New.IsAdditive ψ.hom] : A ≅ B :=
  letI : IsMonHom ψ.hom := isMonHom_of_isAdditive_of_mul_eq_add hmulA hmulB ψ.hom
  AbelianScheme.isoMk ψ

@[simp]
lemma toOverHom_abelianSchemeIsoOfAdditiveIso_hom {S : Scheme.{0}} {A B : AbelianScheme S}
    [New.AddObj A.toOver] [New.AddObj B.toOver]
    (hmulA : μ[A.toOver] = AddMonObj.add (X := A.toOver))
    (hmulB : μ[B.toOver] = AddMonObj.add (X := B.toOver))
    (ψ : A.toOver ≅ B.toOver) [New.IsAdditive ψ.hom] :
    AbelianScheme.toOverHom (abelianSchemeIsoOfAdditiveIso hmulA hmulB ψ).hom = ψ.hom := by
  let _ : IsMonHom ψ.hom := isMonHom_of_isAdditive_of_mul_eq_add hmulA hmulB ψ.hom
  dsimp only [abelianSchemeIsoOfAdditiveIso]
  exact AbelianScheme.toOverHom_isoMk_hom ψ

end AbelianSchemeAddObjBridge

section ComplexAbelianSchemeNewWorld

/-- Any nonzero natural number is a unit in `Γ(Spec ℂ, ⊤)`. -/
lemma isUnit_natCast_specComplex {m : ℕ} (hm : m ≠ 0) :
    IsUnit (m : Γ(Spec (.of ℂ), ⊤)) := by
  have hC : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)
  simpa [map_natCast] using hC.map (Scheme.ΓSpecIso (.of ℂ)).inv.hom

/-- Multiplication by `m ≠ 0` on any commutative complex abelian scheme is étale. -/
theorem etale_mulByNatOver_complex (A : AbelianScheme (Spec (.of ℂ))) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : m ≠ 0) :
    Etale (mulByNatOver A m).left :=
  etale_mulByNatHom_of_isUnit A (isUnit_natCast_specComplex hm)

/-- Multiplication by `m ≠ 0` on any commutative complex abelian scheme is finite. -/
theorem isFinite_mulByNatOver_complex (A : AbelianScheme (Spec (.of ℂ))) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : m ≠ 0) :
    IsFinite (mulByNatOver A m).left :=
  isFinite_mulByNatHom_of_isUnit A (isUnit_natCast_specComplex hm)

/-- Multiplication by `m ≠ 0` on any commutative complex abelian scheme is locally quasi-finite. -/
theorem locallyQuasiFinite_mulByNatOver_complex (A : AbelianScheme (Spec (.of ℂ)))
    [IsCommMonObj A.toOver] {m : ℕ} (hm : m ≠ 0) :
    LocallyQuasiFinite (mulByNatOver A m).left := by
  have : Etale (mulByNatOver A m).left := etale_mulByNatOver_complex A hm
  exact LocallyQuasiFinite.of_formallyUnramified _

/-- Multiplication by `m ≠ 0` on any commutative complex abelian scheme is surjective. -/
theorem surjective_mulByNatOver_complex (A : AbelianScheme (Spec (.of ℂ))) [IsCommMonObj A.toOver]
    {m : ℕ} (hm : m ≠ 0) :
    AlgebraicGeometry.Surjective (mulByNatOver A m).left := by
  have hEt : Etale (mulByNatOver A m).left := etale_mulByNatOver_complex A hm
  have hFin : IsFinite (mulByNatOver A m).left := isFinite_mulByNatOver_complex A hm
  have hOpen : IsOpen (Set.range (mulByNatOver A m).left) := by
    simpa [Set.image_univ] using (mulByNatOver A m).left.isOpenMap Set.univ isOpen_univ
  have hClosed : IsClosed (Set.range (mulByNatOver A m).left) :=
    (mulByNatOver A m).left.isClosedMap.isClosed_range
  have hNe : (Set.range (mulByNatOver A m).left).Nonempty :=
    ⟨(mulByNatOver A m).left (A.zeroSection (IsLocalRing.closedPoint ℂ)), ⟨_, rfl⟩⟩
  have hConn : ConnectedSpace A.toScheme :=
    GeometricallyConnected.geometrically_connectedSpace (𝟙 (Spec (.of ℂ)))
      (𝟙 A.toScheme) A.toOver.hom (IsPullback.id_horiz A.toOver.hom)
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hClosed, hOpen⟩ hNe)⟩

/-- Any commutative complex `AbelianScheme` whose `toOver` carries a compatible `New.AddObj`
is a `New.IsAbelianScheme`. -/
@[instance_reducible]
def complexAbelianScheme_isAbelianScheme_of_mul_eq_add (A : AbelianScheme (Spec (.of ℂ)))
    [IsCommMonObj A.toOver] [New.AddObj A.toOver]
    (hmul : μ[A.toOver] = AddMonObj.add (X := A.toOver)) :
    New.IsAbelianScheme A.toOver where
  toSmooth := A.smooth
  toIsProper := A.isProper
  nsmul_surjective := fun m hm ↦ by
    rw [← mulByNatOver_eq_nsmul_id hmul m]
    exact surjective_mulByNatOver_complex A hm

/-- Any commutative complex `AbelianScheme` equipped with `abelianSchemeAddGrpObj` is a
`New.IsAbelianScheme`. -/
@[instance_reducible]
def complexAbelianScheme_isAbelianScheme (A : AbelianScheme (Spec (.of ℂ)))
    [IsCommMonObj A.toOver] :
    letI : AddGrpObj A.toOver := abelianSchemeAddGrpObj A
    letI : IsCommAddMonObj A.toOver := abelianSchemeIsCommAddMonObj A
    New.IsAbelianScheme A.toOver :=
  letI : AddGrpObj A.toOver := abelianSchemeAddGrpObj A
  letI : IsCommAddMonObj A.toOver := abelianSchemeIsCommAddMonObj A
  complexAbelianScheme_isAbelianScheme_of_mul_eq_add A rfl

end ComplexAbelianSchemeNewWorld

section ComplexComparison

/-- General comparison between a complex TauCeti isogeny `π : A' ⟶ Q` (with dual `π_d` of degree
`N ≠ 0`) and a complex `New`-world additive isogeny `φ : A'.toOver ⟶ B` (with dual `φ_d` of degree
`M ≠ 0`) having the same `ℂ`-point kernel: produces an additive isomorphism `ψ : Q.toOver ≅ B`
with `AbelianScheme.toOverHom π ≫ ψ.hom = φ`. -/
theorem exists_iso_of_complex_isogeny_same_kernel
    {A' Q : AbelianScheme (Spec (.of ℂ))} [IsCommMonObj A'.toOver] [IsCommMonObj Q.toOver]
    [New.AddObj A'.toOver] (hmul : μ[A'.toOver] = AddMonObj.add (X := A'.toOver))
    (π : A' ⟶ Q) (π_d : Q ⟶ A') {N : ℕ} (hN : N ≠ 0)
    (hπ_l : AbelianScheme.toOverHom (π ≫ π_d) = (𝟙 A'.toOver) ^ (N : ℤ))
    (hπ_r : AbelianScheme.toOverHom (π_d ≫ π) = (𝟙 Q.toOver) ^ (N : ℤ))
    {B : Over (Spec (.of ℂ))} [New.IsAbelianScheme B]
    (φ : A'.toOver ⟶ B) (φ_d : B ⟶ A'.toOver) [New.IsAdditive φ] {M : ℕ} (hM : M ≠ 0)
    (hφ_l : φ ≫ φ_d = M • 𝟙 A'.toOver) (hφ_r : φ_d ≫ φ = M • 𝟙 B)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A'.toOver,
      x ≫ AbelianScheme.toOverHom π = 1 ↔ x ≫ φ = 0) :
    letI : AddGrpObj Q.toOver := abelianSchemeAddGrpObj Q
    letI : IsCommAddMonObj Q.toOver := abelianSchemeIsCommAddMonObj Q
    ∃ ψ : Q.toOver ≅ B, New.IsAdditive ψ.hom ∧ AbelianScheme.toOverHom π ≫ ψ.hom = φ := by
  let _ : New.IsAbelianScheme A'.toOver :=
    complexAbelianScheme_isAbelianScheme_of_mul_eq_add A' hmul
  let _ : AddGrpObj Q.toOver := abelianSchemeAddGrpObj Q
  let _ : IsCommAddMonObj Q.toOver := abelianSchemeIsCommAddMonObj Q
  let _ : New.IsAbelianScheme Q.toOver := complexAbelianScheme_isAbelianScheme Q
  have : New.IsAdditive (AbelianScheme.toOverHom π) :=
    isAdditive_toOverHom_of_mul_eq_add hmul rfl π
  let K : ℕ := N * M
  have hK : K ≠ 0 := mul_ne_zero hN hM
  have hK_et : Etale (K • 𝟙 A'.toOver).left := by
    rw [← mulByNatOver_eq_nsmul_id hmul K]
    exact etale_mulByNatOver_complex A' hK
  have hK_lqf : LocallyQuasiFinite (K • 𝟙 A'.toOver).left := by
    rw [← mulByNatOver_eq_nsmul_id hmul K]
    exact locallyQuasiFinite_mulByNatOver_complex A' hK
  refine exists_iso_of_same_kernel_points
    (AbelianScheme.toOverHom π) (M • AbelianScheme.toOverHom π_d) φ (N • φ_d)
    hK hK_et hK_lqf ?_ ?_ ?_ ?_ ?_
  · rw [AddMonObj.comp_nsmul, ← AbelianScheme.toOverHom_comp, hπ_l,
      point_zpow_nat_eq_nsmul_of_mul_eq_add hmul, smul_smul, mul_comm]
  · rw [AddMonObj.nsmul_comp, ← AbelianScheme.toOverHom_comp, hπ_r,
      point_zpow_nat_eq_nsmul_of_mul_eq_add (A := Q) rfl, smul_smul, mul_comm]
  · rw [AddMonObj.comp_nsmul, hφ_l, smul_smul]
  · rw [AddMonObj.nsmul_comp, hφ_r, smul_smul]
  · intro x
    rw [← point_one_eq_zero_of_mul_eq_add (A := Q) rfl]
    exact h_ker x

end ComplexComparison

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
