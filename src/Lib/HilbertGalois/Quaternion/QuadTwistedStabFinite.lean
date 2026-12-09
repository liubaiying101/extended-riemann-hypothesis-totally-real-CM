module

public import Lib.HilbertGalois.Quaternion.QuadTwistedTrichotomy
import Lib.HilbertGalois.Quaternion.IndefTraceMatchCentralizer
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finiteness of twisted elliptic stabilizers

For a twisted elliptic `γ ∈ GL₂(F₀)`, `F₀ = F(√d)`, the group
`S = T_{γ,σ} ∩ g K₁(𝔫₀) g⁻¹` (`T_{γ,σ}` the twisted projective centralizer) is finite modulo
`Z_{K₁(𝔫₀)}`, i.e. `quadTwistedEllStabCard F d 𝔫 γ g ≠ 0`.

Proof: every `t ∈ T_{γ,σ}` satisfies `t N t⁻¹ = ± N` for the twisted norm `N = γ σ(γ)`
(`quadTwistedProjCentralizer_conj_norm`), so the centralizer of `N` in `S` has index at most `2`;
`N` is totally imaginary elliptic over `F₀` (`IsQuadTwistedElliptic.norm_elliptic`), so that
centralizer is finite modulo the centre by the untwisted statement `finite_gl2_toroidal_stab` over
`F₀`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

/-- Finiteness of `A / (Z ∩ A)` passes to subgroups of `A`. -/
theorem finite_quotient_subgroupOf_mono {G : Type*} [Group G] (Z : Subgroup G) {A T : Subgroup G}
    (h : A ≤ T) [Finite (T ⧸ Z.subgroupOf T)] : Finite (A ⧸ Z.subgroupOf A) := by
  have hT : Z.relIndex T ≠ 0 := Subgroup.index_ne_zero_iff_finite.mpr inferInstance
  have h2 : Z.relIndex A ≠ 0 := fun h0 ↦ hT (Subgroup.relIndex_eq_zero_of_le_right h h0)
  exact Subgroup.index_ne_zero_iff_finite.mp h2

/-- If `A ≤ S`, `A / (Z ∩ A)` and `S / A` are finite, then `S / (Z ∩ S)` is finite. -/
theorem finite_quotient_subgroupOf_of_tower {G : Type*} [Group G] (Z : Subgroup G)
    {A S : Subgroup G} (h : A ≤ S) [Finite (A ⧸ Z.subgroupOf A)] [Finite (S ⧸ A.subgroupOf S)] :
    Finite (S ⧸ Z.subgroupOf S) := by
  have h1 : (Z ⊓ A).relIndex A ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]; exact Subgroup.index_ne_zero_iff_finite.mpr inferInstance
  have h2 : A.relIndex S ≠ 0 := Subgroup.index_ne_zero_iff_finite.mpr inferInstance
  have h3 : (Z ⊓ A).relIndex S ≠ 0 := by
    rw [← Subgroup.relIndex_mul_relIndex (Z ⊓ A) A S inf_le_right h]; exact mul_ne_zero h1 h2
  exact Subgroup.index_ne_zero_iff_finite.mp
    (ne_zero_of_dvd_ne_zero h3 (Subgroup.relIndex_dvd_of_le_left S inf_le_left))

/-- Real embeddings of a totally real extension restrict to real embeddings of the base. -/
theorem realEmb_algebraMap_comap {K L : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    [Algebra K L] (τ : InfinitePlace L) (x : K) :
    realEmb τ (algebraMap K L x) = realEmb (τ.comap (algebraMap K L)) x := by
  apply Complex.ofReal_injective
  rw [realEmb, realEmb, InfinitePlace.embedding_of_isReal_apply,
    InfinitePlace.embedding_of_isReal_apply]
  have hc : τ.comap (algebraMap K L) = InfinitePlace.mk (τ.embedding.comp (algebraMap K L)) := by
    conv_lhs => rw [← InfinitePlace.mk_embedding τ]
    rw [InfinitePlace.comap_mk]
  rw [hc, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]
  rfl

private lemma scalar_comm_aux {K : Type*} [Field K] (a : Kˣ) (M : GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a * M =
      M * Matrix.GeneralLinearGroup.scalar (Fin 2) a := by
  apply Units.ext; ext i j
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

private lemma det_scalar_aux {K : Type*} [Field K] (a : Kˣ) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) a).det : K) = (a : K) * a := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  simp [Matrix.GeneralLinearGroup.coe_scalar]

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Every element of the twisted projective centralizer conjugates the twisted norm
`N = γ σ(γ)` to `± N`. -/
theorem quadTwistedProjCentralizer_conj_norm {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {γ t : GL (Fin 2) (quadExtField F d)} (ht : t ∈ quadTwistedProjCentralizer F d 𝔫 γ) :
    t * quadTwistedNormGL2 F d γ * t⁻¹ * (quadTwistedNormGL2 F d γ)⁻¹ = 1 ∨
      t * quadTwistedNormGL2 F d γ * t⁻¹ * (quadTwistedNormGL2 F d γ)⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
  have ht' : t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn (quadExtLevel F d 𝔫) := ht
  obtain ⟨⟨ε, hε⟩, -⟩ := ht'
  set N := quadTwistedNormGL2 F d γ with hN
  set u : (quadExtField F d)ˣ := ε * Units.map (quadExtGalAut F d).toRingHom.toMonoidHom ε with hu
  have e1 : t * γ * (quadSigmaGL2 F d t)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) 1 =
      1 * γ * (quadSigmaGL2 F d 1)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) ε := by
    have hε' : Matrix.GeneralLinearGroup.scalar (Fin 2) ε =
        t * γ * (quadSigmaGL2 F d t)⁻¹ * γ⁻¹ := hε
    rw [map_one, map_one, mul_one, one_mul, inv_one, mul_one, ← scalar_comm_aux, hε']
    group
  have h1 := quadTwistedNormGL2_twistedConj_scalar F hσ t γ 1
  have h2 := quadTwistedNormGL2_twistedConj_scalar F hσ 1 γ ε
  rw [e1, h2] at h1
  have key : t * N * t⁻¹ * N⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
    have h1' : N * Matrix.GeneralLinearGroup.scalar (Fin 2) u = t * N * t⁻¹ := by
      rw [hu, map_mul]
      simpa using h1
    rw [← h1', ← scalar_comm_aux, mul_inv_cancel_right]
  have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u).det : quadExtField F d) = 1 := by
    rw [← key, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_right_comm (Matrix.GeneralLinearGroup.det t), mul_inv_cancel, one_mul, mul_inv_cancel]
    rfl
  rw [det_scalar_aux] at hdet
  rw [key]
  rcases mul_self_eq_one_iff.mp hdet with h | h
  · left; rw [show u = 1 from Units.ext h, map_one]
  · right; rw [show u = -1 from Units.ext h]

variable [NumberField.IsTotallyReal F]

/-- The twisted norm of a twisted elliptic element is totally imaginary elliptic over `F₀`. -/
theorem IsQuadTwistedElliptic.norm_elliptic {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)] {γ : GL (Fin 2) (quadExtField F d)}
    (h : IsQuadTwistedElliptic F d γ) :
    IsTotallyImaginaryElliptic (quadTwistedNormGL2 F d γ) := by
  obtain ⟨t, D, ⟨ht, hD⟩, hell⟩ := h
  intro τ
  rw [← ht, ← hD, realEmb_algebraMap_comap, realEmb_algebraMap_comap]
  exact hell _

/-- **Finiteness of twisted elliptic stabilizers** modulo `Z_{K₁(𝔫₀)}`. -/
theorem finite_quadTwistedEllStab {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {γ : GL (Fin 2) (quadExtField F d)} (hγ : IsQuadTwistedElliptic F d γ)
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    Finite (↥(quadTwistedProjCentralizer F d 𝔫 γ ⊓
        ((K1 (quadExtLevel F d 𝔫)).map (MulAut.conj g).toMonoidHom).comap diagEmb) ⧸
      (gl2CenterUnitsIn (quadExtLevel F d 𝔫)).subgroupOf
        (quadTwistedProjCentralizer F d 𝔫 γ ⊓
          ((K1 (quadExtLevel F d 𝔫)).map (MulAut.conj g).toMonoidHom).comap diagEmb)) := by
  set N := quadTwistedNormGL2 F d γ with hN
  set C := ((K1 (quadExtLevel F d 𝔫)).map (MulAut.conj g).toMonoidHom).comap diagEmb with hC
  set S := quadTwistedProjCentralizer F d 𝔫 γ ⊓ C with hS
  set Z := gl2CenterUnitsIn (quadExtLevel F d 𝔫) with hZ
  let A : Subgroup (GL (Fin 2) (quadExtField F d)) := elemCentralizer N ⊓ S
  have hAS : A ≤ S := inf_le_right
  have hfinT : Finite (↥(elemCentralizer N ⊓ C) ⧸ Z.subgroupOf (elemCentralizer N ⊓ C)) :=
    finite_gl2_toroidal_stab (quadExtLevel F d 𝔫) hγ.norm_elliptic g
  have hfinA : Finite (A ⧸ Z.subgroupOf A) :=
    finite_quotient_subgroupOf_mono Z (inf_le_inf_left _ inf_le_right)
  let sgn : Set (GL (Fin 2) (quadExtField F d)) :=
    {1, Matrix.GeneralLinearGroup.scalar (Fin 2) (-1)}
  let f : S ⧸ A.subgroupOf S → sgn := Quotient.lift
    (fun t : S ↦ (⟨t.1 * N * t.1⁻¹ * N⁻¹,
      quadTwistedProjCentralizer_conj_norm F hσ 𝔫 t.2.1⟩ : sgn)) (by
      intro a b hab
      have hab' : (a⁻¹ * b : S).1 * N = N * (a⁻¹ * b : S).1 :=
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)).1
      rw [Subgroup.coe_mul, Subgroup.coe_inv] at hab'
      apply Subtype.ext
      change a.1 * N * a.1⁻¹ * N⁻¹ = b.1 * N * b.1⁻¹ * N⁻¹
      have : b.1 * N * b.1⁻¹ = a.1 * N * a.1⁻¹ := by
        calc b.1 * N * b.1⁻¹ = a.1 * (a.1⁻¹ * b.1 * N) * b.1⁻¹ := by group
          _ = a.1 * (N * (a.1⁻¹ * b.1)) * b.1⁻¹ := by rw [hab']
          _ = a.1 * N * a.1⁻¹ := by group
      rw [this])
  have hfinSA : Finite (S ⧸ A.subgroupOf S) := by
    refine Finite.of_injective f fun x y hxy ↦ ?_
    induction x using Quotient.inductionOn with | h a =>
    induction y using Quotient.inductionOn with | h b =>
    have h1 : a.1 * N * a.1⁻¹ * N⁻¹ = b.1 * N * b.1⁻¹ * N⁻¹ := congrArg Subtype.val hxy
    have h2 : a.1 * N * a.1⁻¹ = b.1 * N * b.1⁻¹ := mul_right_cancel h1
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr ⟨?_, ?_⟩))
    · change (a⁻¹ * b : S).1 * N = N * (a⁻¹ * b : S).1
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      calc a.1⁻¹ * b.1 * N = a.1⁻¹ * (b.1 * N * b.1⁻¹) * b.1 := by group
        _ = a.1⁻¹ * (a.1 * N * a.1⁻¹) * b.1 := by rw [h2]
        _ = N * (a.1⁻¹ * b.1) := by group
    · exact (a⁻¹ * b).2
  exact finite_quotient_subgroupOf_of_tower Z hAS

/-- The twisted elliptic stabilizer cardinality is nonzero. -/
theorem quadTwistedEllStabCard_ne_zero {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {γ : GL (Fin 2) (quadExtField F d)} (hγ : IsQuadTwistedElliptic F d γ)
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    quadTwistedEllStabCard F d 𝔫 γ g ≠ 0 := by
  have _ := finite_quadTwistedEllStab F hσ 𝔫 hγ g
  exact Nat.card_pos.ne'

end Lib.HilbertGalois
