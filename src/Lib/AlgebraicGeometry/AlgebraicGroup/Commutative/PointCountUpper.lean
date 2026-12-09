module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.RationalPoint.Finite
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Polynomial Upper Bounds on Rational Points over Finite Fields

Proves elementary polynomial upper bounds on the number of `L`-rational points of finite-type
`k`-algebras and quasi-compact locally-of-finite-type `k`-schemes in terms of their Krull
dimension, via Noether normalization and linear independence of characters, together with the
specialization to abelian varieties.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative

/-- If `A` is spanned over `P` by a finite set `S`, then `A →ₐ[P] L` is finite and has at most
`S.card` elements for any field `L`. -/
private lemma finite_and_natCard_algHom_le_of_span {P A L : Type} [CommRing P] [CommRing A]
    [Algebra P A] [Field L] [Algebra P L] {S : Finset A}
    (hS : Submodule.span P (S : Set A) = ⊤) :
    Finite (A →ₐ[P] L) ∧ Nat.card (A →ₐ[P] L) ≤ S.card := by
  let ev : (A →ₗ[P] L) →ₗ[L] (S → L) :=
    { toFun := fun f x ↦ f x.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext a
    have ha : a ∈ LinearMap.ker f := by
      have : (S : Set A) ⊆ LinearMap.ker f := fun x hx ↦ congrFun hf ⟨x, hx⟩
      have htop : (⊤ : Submodule P A) ≤ LinearMap.ker f := hS ▸ Submodule.span_le.mpr this
      exact htop Submodule.mem_top
    exact ha
  have hli : LinearIndependent L (fun ψ : A →ₐ[P] L ↦ ev ψ.toLinearMap) :=
    (linearIndependent_algHom_toLinearMap P A L).map' ev (LinearMap.ker_eq_bot.mpr hev)
  have : Finite (A →ₐ[P] L) := hli.finite
  let _ : Fintype (A →ₐ[P] L) := Fintype.ofFinite _
  refine ⟨‹_›, ?_⟩
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card (A →ₐ[P] L)
      ≤ Module.finrank L (S → L) := hli.fintype_card_le_finrank
    _ = S.card := by rw [Module.finrank_pi, Fintype.card_coe]

/-- An equivalence between `k`-algebra homomorphisms from `MvPolynomial (Fin s) k` to `L` and
tuples `Fin s → L`. -/
private def mvPolynomialAlgHomEquiv {k L : Type} [CommSemiring k] [CommSemiring L] [Algebra k L]
    (s : ℕ) : (MvPolynomial (Fin s) k →ₐ[k] L) ≃ (Fin s → L) where
  toFun φ i := φ (MvPolynomial.X i)
  invFun v := MvPolynomial.aeval v
  left_inv φ := MvPolynomial.algHom_ext fun i ↦ by simp
  right_inv v := funext fun i ↦ by simp

/-- **Affine polynomial point-count bound.** If `A` is a finitely generated `k`-algebra of Krull
dimension at most `d`, there is a constant `C` such that for every finite field extension `L / k`,
`Nat.card (A →ₐ[k] L) ≤ C * (Nat.card L) ^ d`. -/
theorem exists_card_algHom_le_of_finiteType {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) (hd : ringKrullDim A ≤ d) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Finite L] [Algebra k L],
      Nat.card (A →ₐ[k] L) ≤ C * (Nat.card L) ^ d := by
  by_cases hA : Subsingleton A
  · refine ⟨0, fun L _ _ _ ↦ ?_⟩
    have : IsEmpty (A →ₐ[k] L) := ⟨fun ψ ↦ zero_ne_one (α := L) <| by
      simpa only [map_zero, map_one] using congrArg ψ (Subsingleton.elim (0 : A) 1)⟩
    simp
  · rw [not_subsingleton_iff_nontrivial] at hA
    obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
    let P := MvPolynomial (Fin s) k
    let _ : Algebra P A := g.toAlgebra
    have : Module.Finite P A := hgfin
    have : Algebra.IsIntegral P A := Algebra.IsIntegral.of_finite P A
    have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hginj
    have hdim : (s : WithBot ℕ∞) = ringKrullDim A := by
      rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := P) (S := A),
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
    have hsd : s ≤ d := by
      have hle : (s : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := hdim ▸ hd
      exact_mod_cast hle
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := P) (M := A)
    refine ⟨S.card, fun L _ _ _ ↦ ?_⟩
    have hfib : ∀ φ : P →ₐ[k] L, Nat.card {ψ : A →ₐ[k] L // ψ.comp g = φ} ≤ S.card := by
      intro φ
      let _ : Algebra P L := φ.toAlgebra
      let emb : {ψ : A →ₐ[k] L // ψ.comp g = φ} → (A →ₐ[P] L) := fun ψ ↦
        { toRingHom := ψ.1.toRingHom
          commutes' := fun p ↦ DFunLike.congr_fun ψ.2 p }
      have hemb : Function.Injective emb := fun ψ₁ ψ₂ h ↦ Subtype.ext <| AlgHom.ext fun a ↦
        DFunLike.congr_fun h a
      obtain ⟨_, hle⟩ := finite_and_natCard_algHom_le_of_span (L := L) hS
      exact (Nat.card_le_card_of_injective emb hemb).trans hle
    have : Finite (P →ₐ[k] L) := Finite.of_equiv _ (mvPolynomialAlgHomEquiv s).symm
    let _ : Fintype (P →ₐ[k] L) := Fintype.ofFinite _
    have : Finite (A →ₐ[k] L) := Algebra.FiniteType.finite_algHom
    have hcard_base : Nat.card (P →ₐ[k] L) = Nat.card L ^ s := by
      rw [Nat.card_congr (mvPolynomialAlgHomEquiv s), Nat.card_fun, Nat.card_fin]
    calc Nat.card (A →ₐ[k] L)
        = Nat.card (Σ φ : P →ₐ[k] L, {ψ : A →ₐ[k] L // ψ.comp g = φ}) :=
          Nat.card_congr (Equiv.sigmaFiberEquiv (fun ψ : A →ₐ[k] L ↦ ψ.comp g)).symm
      _ = ∑ φ : P →ₐ[k] L, Nat.card {ψ : A →ₐ[k] L // ψ.comp g = φ} := Nat.card_sigma
      _ ≤ ∑ _φ : P →ₐ[k] L, S.card := Finset.sum_le_sum fun φ _ ↦ hfib φ
      _ = Nat.card (P →ₐ[k] L) * S.card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ = S.card * (Nat.card L) ^ s := by rw [hcard_base, mul_comm]
      _ ≤ S.card * (Nat.card L) ^ d := by
          gcongr
          exact Nat.card_pos

/-- Point-count bound for an affine `k`-scheme locally of finite type over `Spec k`. -/
private lemma exists_numberOfRationalPoints_le_of_isAffine {k : Type} [Field k] {Z : Scheme.{0}}
    [IsAffine Z] (b : Z ⟶ Spec (.of k)) [LocallyOfFiniteType b] (d : ℕ)
    (hd : topologicalKrullDim Z ≤ d) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Finite L] [Algebra k L],
      b.numberOfRationalPoints L ≤ C * (Nat.card L) ^ d := by
  let φ := Spec.preimage (Z.isoSpec.inv ≫ b)
  let _ : Algebra k Γ(Z, ⊤) := φ.hom.toAlgebra
  have hb : Z.isoSpec.inv ≫ b = Spec.algebraMap k Γ(Z, ⊤) := (Spec.map_preimage _).symm
  have hft : Algebra.FiniteType k Γ(Z, ⊤) := by
    have : LocallyOfFiniteType (Spec.map φ) := by
      rw [Spec.map_preimage]
      infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  have hdim : ringKrullDim Γ(Z, ⊤) ≤ d := by
    have h1 : topologicalKrullDim Z = topologicalKrullDim (Spec Γ(Z, ⊤)) :=
      Z.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec] at h1
    exact h1 ▸ hd
  obtain ⟨C, hC⟩ := exists_card_algHom_le_of_finiteType (k := k) (A := Γ(Z, ⊤)) d hdim
  refine ⟨C, fun L _ _ _ ↦ ?_⟩
  have : Finite (Γ(Z, ⊤) →ₐ[k] L) := Algebra.FiniteType.finite_algHom
  let ι : {y : Spec (.of L) ⟶ Z // y ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k L))} →
      (Γ(Z, ⊤) →ₐ[k] L) :=
    fun y ↦ Spec.homEquivAlgHom ⟨y.val ≫ Z.isoSpec.hom, by
      rw [Category.assoc, ← hb, Iso.hom_inv_id_assoc, y.property]⟩
  have hi : Function.Injective ι := fun y₁ y₂ h ↦ by
    have h' := congrArg Subtype.val (Spec.homEquivAlgHom.injective h)
    exact Subtype.ext ((cancel_mono Z.isoSpec.hom).mp h')
  rw [Scheme.Hom.numberOfRationalPoints_def]
  exact (Nat.card_le_card_of_injective ι hi).trans (hC L)

/-- **General polynomial point-count bound.** If `f : Y ⟶ Spec k` is quasi-compact and locally of
finite type with `topologicalKrullDim Y ≤ d`, there is a constant `C` such that for every finite
field extension `L / k`, `f.numberOfRationalPoints L ≤ C * (Nat.card L) ^ d`. -/
theorem exists_numberOfRationalPoints_le {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) [QuasiCompact f] [LocallyOfFiniteType f] (d : ℕ)
    (hd : topologicalKrullDim Y ≤ d) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Finite L] [Algebra k L],
      f.numberOfRationalPoints L ≤ C * (Nat.card L) ^ d := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 : Y.OpenCover := Y.affineCover.finiteSubcover
  have hchart : ∀ i : 𝒰.I₀, ∃ C : ℕ, ∀ (L : Type) [Field L] [Finite L] [Algebra k L],
      (𝒰.f i ≫ f).numberOfRationalPoints L ≤ C * (Nat.card L) ^ d := fun i ↦
    exists_numberOfRationalPoints_le_of_isAffine (𝒰.f i ≫ f) d
      ((𝒰.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd)
  choose C hC using hchart
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite _
  refine ⟨∑ i : 𝒰.I₀, C i, fun L _ _ _ ↦ ?_⟩
  let g : (Σ i : 𝒰.I₀, {y : Spec (.of L) ⟶ 𝒰.X i //
      y ≫ 𝒰.f i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L))}) →
      {x : Spec (.of L) ⟶ Y // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L))} :=
    fun ⟨i, y⟩ ↦ ⟨y.val ≫ 𝒰.f i, by rw [Category.assoc, y.property]⟩
  have hg : Function.Surjective g := fun x ↦ by
    let i := 𝒰.idx (x.val default)
    have hx : Set.range x.val ⊆ Set.range (𝒰.f i) := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p default]
      exact 𝒰.covers _
    refine ⟨⟨i, ⟨IsOpenImmersion.lift (𝒰.f i) x.val hx, ?_⟩⟩, ?_⟩
    · rw [IsOpenImmersion.lift_fac_assoc, x.property]
    · exact Subtype.ext (IsOpenImmersion.lift_fac _ _ _)
  have : ∀ i : 𝒰.I₀, Finite {y : Spec (.of L) ⟶ 𝒰.X i //
      y ≫ 𝒰.f i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L))} := fun i ↦
    Scheme.Hom.finite_points (𝒰.f i ≫ f)
  rw [Scheme.Hom.numberOfRationalPoints_def]
  simp_rw [Scheme.Hom.numberOfRationalPoints_def] at hC
  calc Nat.card {x : Spec (.of L) ⟶ Y // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L))}
      ≤ Nat.card (Σ i : 𝒰.I₀, {y : Spec (.of L) ⟶ 𝒰.X i //
          y ≫ 𝒰.f i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L))}) :=
        Nat.card_le_card_of_surjective g hg
    _ = ∑ i : 𝒰.I₀, Nat.card {y : Spec (.of L) ⟶ 𝒰.X i //
          y ≫ 𝒰.f i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L))} := Nat.card_sigma
    _ ≤ ∑ i : 𝒰.I₀, C i * (Nat.card L) ^ d := Finset.sum_le_sum fun i _ ↦ hC i L
    _ = (∑ i : 𝒰.I₀, C i) * (Nat.card L) ^ d := (Finset.sum_mul _ _ _).symm

/-- **Abelian variety polynomial point-count bound.** For an abelian variety `B` over `k`, there is
a constant `C` such that for every finite field extension `L / k`,
`B.toOver.hom.numberOfRationalPoints L ≤ C * (Nat.card L) ^ (Module.finrank k B.TangentSpace)`. -/
theorem exists_numberOfRationalPoints_le_of_abelianVariety {k : Type} [Field k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Finite L] [Algebra k L],
      B.toOver.hom.numberOfRationalPoints L ≤
        C * (Nat.card L) ^ (Module.finrank k B.TangentSpace) :=
  exists_numberOfRationalPoints_le B.toOver.hom (Module.finrank k B.TangentSpace)
    B.finrank_tangentSpace_eq_dim.ge

/-- **Abelian variety Frobenius point-count bound.** Over a finite field `k`, there is a constant
`C` such that for all `r > 0`,
`B.toOver.hom.pointCount r ≤ C * (Nat.card k) ^ (r * Module.finrank k B.TangentSpace)`. -/
theorem exists_pointCount_le_of_abelianVariety {k : Type} [Field k] [Finite k]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k) :
    ∃ C : ℕ, ∀ r : ℕ, 0 < r →
      B.toOver.hom.pointCount r ≤
        C * (Nat.card k) ^ (r * Module.finrank k B.TangentSpace) := by
  obtain ⟨C, hC⟩ := exists_numberOfRationalPoints_le_of_abelianVariety B
  refine ⟨C, fun r hr ↦ ?_⟩
  have : NeZero r := ⟨hr.ne'⟩
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let E := FiniteField.Extension k (ringChar k) r
  have h1 : B.toOver.hom.pointCount r = B.toOver.hom.numberOfRationalPoints E := by
    convert B.toOver.hom.pointCount_eq_numberOfRationalPoints E
    exact (FiniteField.finrank_extension k (ringChar k) r).symm
  have h2 : Nat.card E = (Nat.card k) ^ r := FiniteField.natCard_extension k (ringChar k) r
  rw [h1]
  simpa [h2, ← pow_mul] using hC E

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
