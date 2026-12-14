module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisStarAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoGaloisStarMatrix
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne

/-!
# Opposite-Split-Place Coset Bijection (`w₂ = star w₁`)

Proves `carayolLevelCover_maxCompact_star_bijection`: at opposite split places `w₂ = star w₁` where
`𝒦` is maximal compact at `{w₁, star w₁}`, `h₁ L₁ * h₂ L₂` bijects onto `h₂ L₂' * h₁ L₁' * 𝒦`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule WithZero
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section StarBijection

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d]
  [IsCMField (cmCompositum F d)]

/-! ### Transport along an equality of places

The splitting `φ₂` at `(star w₁).below F` and the lines there are moved to `w₁.below F` by
`carayolAlgEquivCast` and `Equiv.cast`. Each fact about these casts is proved for two places `v'`,
`v` and an arbitrary `h : v' = v`, where `subst h` removes the cast. -/

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- Let `φ'` be `φ` moved to `v'` and `ψ'` be `ψ` moved to `v`. If `φ'.symm.trans ψ` preserves the
integral matrices at `v'`, then `φ.symm.trans ψ'` preserves the integral matrices at `v`. -/
private lemma units_map_trans_algEquivCast_mem {v' v : New.FinPlace F} (h : v' = v)
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (ψ : D.atFinPlace v' ≃ₐ[New.LocField v'] Matrix (Fin 2) (Fin 2) (New.LocField v'))
    (hψ : ∀ M ∈ New.localIntGL (Fin 2) v',
      Units.map ((carayolAlgEquivCast h.symm φ).symm.trans ψ).toMonoidHom M ∈
        New.localIntGL (Fin 2) v') :
    ∀ M ∈ New.localIntGL (Fin 2) v,
      Units.map (φ.symm.trans (carayolAlgEquivCast h ψ)).toMonoidHom M ∈
        New.localIntGL (Fin 2) v := by
  subst h; exact hψ

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- The formula `φ (star x⁻¹) = (det (φ x))⁻¹ • φ x` for the unit `x` that a splitting `ψ` at `v'`
attaches to a line `L`, after `x`, `ψ` and `L` are moved to `v`. -/
private lemma algEquiv_star_inv_cast {v' v : New.FinPlace F} (h : v' = v)
    (ψ : D.atFinPlace v' ≃ₐ[New.LocField v'] Matrix (Fin 2) (Fin 2) (New.LocField v'))
    (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (L : CarayolDim1Subspace v') :
    φ (star ((h ▸ Units.map ψ.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1)) :
        (D.atFinPlace v)ˣ)⁻¹).val) =
      (carayolScaleDetInv (Units.map ((carayolAlgEquivCast h ψ).symm.trans φ).toMonoidHom
        (New.transposeGL (New.basicCosetRep
          (Equiv.cast (congrArg CarayolDim1Subspace h) L).1)))).val := by
  subst h; exact carayol_phi_star_inv φ _

/-! ### Hecke elements, central scalars and similitude scales -/

/-- At a line `L`, the integral Hecke isogeny element is the central scalar times the coset
representative of `L`. -/
private lemma carayolHeckeIsogElem_dim1 {p f : ℕ} (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 _)) * (star (carayolHalfInt F d) - (b : 𝓞 _)))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 _)) (star (carayolHalfInt F d) - (b : 𝓞 _)))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (L : CarayolDim1Subspace (w.below F)) :
    carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ L.1 =
      carayolCentralScalar D (f := f) hp hdvd hcop * carayolSimilCosetElem w hstar φ L := by
  have hn0 : L.1 ≠ ⊥ := fun h ↦ by have := L.2; rw [h, finrank_bot] at this; omega
  have hn2 : L.1 ≠ ⊤ := fun h ↦ by
    have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
  simp only [carayolHeckeIsogElem, hn0, hn2, ↓reduceDIte]

/-- Central factors cancel in the quotient `(c₂ a · c₁ b)⁻¹ (c₁ x · c₂ y)`. -/
private lemma central_mul_inv_mul_cancel {G : Type*} [Group G] {c₁ c₂ : G}
    (hc₁ : ∀ g, g * c₁ = c₁ * g) (hc₂ : ∀ g, g * c₂ = c₂ * g) (a b x y : G) :
    (c₂ * a * (c₁ * b))⁻¹ * (c₁ * x * (c₂ * y)) = (a * b)⁻¹ * (x * y) := by
  have hL : c₂ * a * (c₁ * b) = (c₂ * c₁) * (a * b) := by
    rw [mul_assoc c₂, ← mul_assoc a, hc₁, mul_assoc c₁, ← mul_assoc c₂ c₁]
  have hR : c₁ * x * (c₂ * y) = (c₂ * c₁) * (x * y) := by
    rw [mul_assoc c₁, ← mul_assoc x, hc₂, mul_assoc c₂, ← mul_assoc c₁ c₂, hc₂ c₁]
  rw [hL, hR, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (c₂ * c₁)⁻¹ (c₂ * c₁), inv_mul_cancel,
    one_mul]

private lemma similScaleVal_one : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
  mul_left_cancel₀ (carayolSimilScaleVal_pos (1 : carayolSimilAdelic D d)).ne'
    (by simpa using (carayolSimilScaleVal_mul (1 : carayolSimilAdelic D d) 1).symm)

private lemma similScaleVal_inv_of_eq_one {g : carayolSimilAdelic D d}
    (hg : carayolSimilScaleVal g = 1) : carayolSimilScaleVal g⁻¹ = 1 := by
  have hm := carayolSimilScaleVal_mul g⁻¹ g
  rw [inv_mul_cancel, similScaleVal_one, hg, mul_one] at hm; exact hm.symm

/-- The split-place unit attached to a local unit `y` has similitude scale `1`. -/
private lemma similScaleVal_splitUnitElem {w : New.FinPlace (cmCompositum F d)} (hs : star w ≠ w)
    (y : (D.atFinPlace (w.below F))ˣ) :
    carayolSimilScaleVal (carayolSplitUnitElem w hs y) = 1 := by
  let E := cmCompositum F d
  have h1 := (carayolSplitUnitElem w hs y).property.choose_spec.choose_spec.2
  have h2 : (carayolSplitUnitElem w hs y).val.val *
        carayolStarAdelic (carayolSplitUnitElem w hs y).val.val =
      carayolCMInclAdelic D E
        (New.finAdeleIncl ℚ E ((1 : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
    rw [carayolSplitUnitElem, carayolSplitUnitRaw_mul_star w hs y]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolCMInclAdelic]
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) one_pos
    (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h1.symm.trans h2)))

/-! ### Local matrices of similitudes at a split place -/

/-- The matrix at `w` of a similitude `g ∈ G'(𝔸_f)`: evaluate `g` at `w` and apply the splitting
`φ` of `D` at `w.below F`. -/
private def carayolSimilMatAt (w : New.FinPlace (cmCompositum F d))
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) :
    carayolSimilAdelic D d →* GL (Fin 2) (New.LocField w) :=
  (Units.map (carayolSplitMatIso (F := F) (D := D) d w φ).toMonoidHom).comp
    ((Units.map (carayolEvalAtE D (cmCompositum F d) w).toMonoidHom).comp (Subgroup.subtype _))

private lemma carayolSimilMatAt_val (w : New.FinPlace (cmCompositum F d))
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) (g : carayolSimilAdelic D d) :
    (carayolSimilMatAt w φ g).val =
      carayolSplitMatIso (F := F) (D := D) d w φ
        (carayolEvalAtE D (cmCompositum F d) w g.val.val) := rfl

/-- Base change of invertible matrices from the completion at `w.below F` to the completion at
`w`. -/
private def carayolLocGLIncl (w : New.FinPlace (cmCompositum F d)) :
    GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
  Units.map (RingHom.mapMatrix (carayolLocFieldIncl d w)).toMonoidHom

omit [IsTotallyReal F] [IsCMField (cmCompositum F d)] in
private lemma carayolLocGLIncl_val (w : New.FinPlace (cmCompositum F d))
    (M : GL (Fin 2) (New.LocField (w.below F))) :
    (carayolLocGLIncl w M).val = M.val.map (carayolLocFieldIncl d w) := rfl

/-- At a split place `w`, base change from `w.below F` to `w` preserves integral matrices. -/
private lemma carayolLocGLIncl_mem_localIntGL {w : New.FinPlace (cmCompositum F d)}
    (hstar : star w ≠ w) {M : GL (Fin 2) (New.LocField (w.below F))}
    (hM : M ∈ New.localIntGL (Fin 2) (w.below F)) :
    carayolLocGLIncl w M ∈ New.localIntGL (Fin 2) w := by
  refine New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ?_, fun i j ↦ New.mem_LocInt.mpr ?_⟩
  · change Valued.v (carayolLocFieldIncl d w _) ≤ 1
    rw [v_carayolLocFieldIncl_of_isSplit hstar]; exact New.mem_LocInt.mp (hM.isIntMatrix i j)
  · change Valued.v (carayolLocFieldIncl d w _) ≤ 1
    rw [v_carayolLocFieldIncl_of_isSplit hstar]; exact New.mem_LocInt.mp (hM.isIntMatrix_inv i j)

/-- The matrix at `w` of the coset representative of a line `L` at `w` is the base change of the
basic coset matrix of `L`. -/
private lemma carayolSimilMatAt_cosetElem (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w)
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (L : CarayolDim1Subspace (w.below F)) :
    carayolSimilMatAt w φ (carayolSimilCosetElem w hstar φ L) =
      carayolLocGLIncl w (New.transposeGL (New.basicCosetRep L.1)) := Units.ext <| by
  rw [carayolSimilMatAt_val, carayolLocGLIncl_val, carayolSimilCosetElem,
    carayolSplitUnitElem_evalAtE_w, carayolSplitMatIso_localQuatIncl]
  ext i j; simp [φ.apply_symm_apply]

/-- The matrix at `w₁` of the coset representative of a line `L` at the conjugate place
`star w₁`. It is the base change of the determinant-normalised image, under `φ₂.symm.trans φ₁`, of
the basic coset matrix of `L`, with `φ₂` and `L` moved to `w₁.below F`. -/
private lemma carayolSimilMatAt_star_cosetElem (w₁ : New.FinPlace (cmCompositum F d))
    (hstar₂ : star (star w₁) ≠ star w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (φ₂ : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)))
    (L : CarayolDim1Subspace ((star w₁).below F)) :
    carayolSimilMatAt w₁ φ₁ (carayolSimilCosetElem (star w₁) hstar₂ φ₂ L) =
      carayolLocGLIncl w₁ (carayolScaleDetInv
        (Units.map ((carayolAlgEquivCast (star_place_below_eq w₁) φ₂).symm.trans φ₁).toMonoidHom
          (New.transposeGL (New.basicCosetRep
            (Equiv.cast (congrArg CarayolDim1Subspace (star_place_below_eq w₁)) L).1)))) :=
  Units.ext <| by
    rw [carayolSimilMatAt_val, carayolLocGLIncl_val, carayolSimilCosetElem,
      carayolSplitUnitElem_evalAt_star, carayolSplitMatIso_localQuatIncl, algEquiv_star_inv_cast]

/-- If the matrix of `g` at `w` is integral, then `g` and `g⁻¹` lie in the local order at `w`. -/
private lemma evalAtE_mem_localCarayolOrder_of_similMatAt_mem
    {w : New.FinPlace (cmCompositum F d)}
    {φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))}
    (hφ : ∀ z : carayolLocalAlg D (cmCompositum F d) w, z ∈ localCarayolOrder 𝒪 d w ↔
      ∀ i j, carayolSplitMatIso (F := F) (D := D) d w φ z i j ∈ New.LocInt w)
    {g : carayolSimilAdelic D d} (hg : carayolSimilMatAt w φ g ∈ New.localIntGL (Fin 2) w) :
    carayolEvalAtE D (cmCompositum F d) w g.val.val ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D (cmCompositum F d) w (g⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d w := by
  refine ⟨(hφ _).mpr fun i j ↦ ?_, (hφ _).mpr fun i j ↦ ?_⟩
  · rw [← carayolSimilMatAt_val]; exact New.mem_LocInt.mpr ((New.mem_intGL.mp hg).1 i j)
  · rw [← carayolSimilMatAt_val, map_inv]
    exact New.mem_LocInt.mpr ((New.mem_intGL.mp hg).2 i j)

/-- The opposite-split-place bijection for an arbitrary way of moving data from
`(star w₁).below F` to `w₁.below F`. Here `φ₂'` is any splitting of `D` at `w₁.below F` and `e` is
any bijection from the lines at `(star w₁).below F` to the lines at `w₁.below F`, subject to two
conditions. First, `φ₂'.symm.trans φ₁` and its inverse preserve the integral matrices. Second, the
matrix at `w₁` of the coset representative of a line `L` at `star w₁` is the base change of the
determinant-normalised image under `φ₂'.symm.trans φ₁` of the basic coset matrix of `e L`.
The proof uses `φ₂'` and `e` only through these conditions. -/
private lemma star_bijection_of_transport
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b_Q : ℕ → ℤ} {N₁ m_b s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {p₁ f₁ p₂ f₂ : ℕ} (hp₁ : p₁.Prime) {b₁ : ℤ}
    (hdvd₁ : (p₁ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₁ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₁ : 𝓞 _)))
    (hcop₁ : IsCoprime (carayolHalfInt F d - (b₁ : 𝓞 _)) (star (carayolHalfInt F d) - (b₁ : 𝓞 _)))
    (hp₂ : p₂.Prime) {b₂ : ℤ}
    (hdvd₂ : (p₂ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₂ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    (hcop₂ : IsCoprime (carayolHalfInt F d - (b₂ : 𝓞 _)) (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    [Fintype (CarayolDim1Subspace (w₁.below F))]
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w₁, z ∈ localCarayolOrder 𝒪 d w₁ ↔
      ∀ i j, carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ z i j ∈ New.LocInt w₁)
    (hstar₂ : star (star w₁) ≠ star w₁)
    (φ₂ : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)))
    (hK_in₁ : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w₁ → w' ≠ star w₁ →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val =
            carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) w₁ u.val.val ∈ localCarayolOrder 𝒪 d w₁ →
      carayolEvalAtE D (cmCompositum F d) w₁ (u⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d w₁ →
      u ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a)
    (φ₂' : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (e : CarayolDim1Subspace ((star w₁).below F) ≃ CarayolDim1Subspace (w₁.below F))
    (hψ_KM : ∀ M ∈ New.localIntGL (Fin 2) (w₁.below F),
      Units.map (φ₂'.symm.trans φ₁).toMonoidHom M ∈ New.localIntGL (Fin 2) (w₁.below F))
    (hψ_inv_KM : ∀ M ∈ New.localIntGL (Fin 2) (w₁.below F),
      Units.map (φ₁.symm.trans φ₂').toMonoidHom M ∈ New.localIntGL (Fin 2) (w₁.below F))
    (h_star : ∀ L : CarayolDim1Subspace ((star w₁).below F),
      carayolSimilMatAt w₁ φ₁ (carayolSimilCosetElem (star w₁) hstar₂ φ₂ L) =
        carayolLocGLIncl w₁ (carayolScaleDetInv
          (Units.map (φ₂'.symm.trans φ₁).toMonoidHom
            (New.transposeGL (New.basicCosetRep (e L).1))))) :
    let h₁ := fun L : CarayolDim1Subspace (w₁.below F) ↦
      carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ L.1
    let h₂ := fun L : CarayolDim1Subspace ((star w₁).below F) ↦
      carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ L.1
    ∃ σ : CarayolDim1Subspace (w₁.below F) × CarayolDim1Subspace ((star w₁).below F) ≃
        CarayolDim1Subspace ((star w₁).below F) × CarayolDim1Subspace (w₁.below F),
      ∀ p : CarayolDim1Subspace (w₁.below F) × CarayolDim1Subspace ((star w₁).below F),
        (h₂ (σ p).1 * h₁ (σ p).2)⁻¹ * (h₁ p.1 * h₂ p.2) ∈
          carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a := by
  classical
  let E := cmCompositum F d; let v := w₁.below F
  let 𝒦 := carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a
  let Dim1 := CarayolDim1Subspace v; let K_M := New.localIntGL (Fin 2) v
  obtain ⟨σ_mid, hσ_mid⟩ := carayol_star_local_matrix_bijection φ₁ φ₂' hψ_KM hψ_inv_KM
  let σ : Dim1 × CarayolDim1Subspace ((star w₁).below F) ≃
      CarayolDim1Subspace ((star w₁).below F) × Dim1 :=
    { toFun := fun p ↦ let r := σ_mid (p.1, e p.2); (e.symm r.1, r.2)
      invFun := fun r ↦ let s := σ_mid.symm (e r.1, r.2); (s.1, e.symm s.2)
      left_inv := fun ⟨p₁, p₂⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun ⟨r₁, r₂⟩ ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply] }
  refine ⟨σ, fun ⟨L₁, L₂⟩ ↦ ?_⟩
  let r := σ (L₁, L₂)
  let u₁ (L : Dim1) := carayolSimilCosetElem w₁ hstar₁ φ₁ L
  let u₂ (L : CarayolDim1Subspace ((star w₁).below F)) :=
    carayolSimilCosetElem (star w₁) hstar₂ φ₂ L
  let u_diff : carayolSimilAdelic D d := (u₂ r.1 * u₁ r.2)⁻¹ * (u₁ L₁ * u₂ L₂)
  -- the central scalars of the four Hecke elements cancel
  have hcan : (carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ r.1.1 *
        carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ r.2.1)⁻¹ *
      (carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ L₁.1 *
        carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ L₂.1) = u_diff := by
    rw [carayolHeckeIsogElem_dim1 hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ r.1,
      carayolHeckeIsogElem_dim1 hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ r.2,
      carayolHeckeIsogElem_dim1 hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ L₁,
      carayolHeckeIsogElem_dim1 hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ L₂]
    exact central_mul_inv_mul_cancel (carayolCentralScalar_comm D (f := f₁) hp₁ hdvd₁ hcop₁)
      (carayolCentralScalar_comm D (f := f₂) hp₂ hdvd₂ hcop₂) _ _ _ _
  rw [hcan]
  -- the matrix of `u_diff` at `w₁` is the base change of an integral matrix at `v`
  let A_L : Dim1 → GL (Fin 2) (New.LocField v) :=
    fun L ↦ New.transposeGL (New.basicCosetRep L.1)
  let Z : Dim1 → GL (Fin 2) (New.LocField v) :=
    fun L ↦ Units.map (φ₂'.symm.trans φ₁).toMonoidHom (A_L L)
  let toW₁ : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w₁) := carayolLocGLIncl w₁
  let eW : carayolSimilAdelic D d →* GL (Fin 2) (New.LocField w₁) := carayolSimilMatAt w₁ φ₁
  have heW_u1 (L : Dim1) : eW (u₁ L) = toW₁ (A_L L) := carayolSimilMatAt_cosetElem w₁ hstar₁ φ₁ L
  have heW_u2 (L : CarayolDim1Subspace ((star w₁).below F)) :
      eW (u₂ L) = toW₁ (carayolScaleDetInv (Z (e L))) := h_star L
  have hM_mem : (carayolScaleDetInv (Z (e r.1)) * A_L r.2)⁻¹ *
      (A_L L₁ * carayolScaleDetInv (Z (e L₂))) ∈ K_M := by
    have hr1 : e r.1 = (σ_mid (L₁, e L₂)).1 := by
      dsimp [r, σ]; exact Equiv.apply_symm_apply _ _
    have hr2 : r.2 = (σ_mid (L₁, e L₂)).2 := rfl
    rw [hr1, hr2]; exact hσ_mid L₁ (e L₂)
  have heW_mem : eW u_diff ∈ New.localIntGL (Fin 2) w₁ := by
    have heq : eW u_diff = toW₁ ((carayolScaleDetInv (Z (e r.1)) * A_L r.2)⁻¹ *
        (A_L L₁ * carayolScaleDetInv (Z (e L₂)))) := by
      dsimp only [u_diff]; simp only [map_mul, map_inv, heW_u1, heW_u2]
    rw [heq]; exact carayolLocGLIncl_mem_localIntGL hstar₁ hM_mem
  have hsc_diff : carayolSimilScaleVal u_diff = 1 := by
    have h1 (L : Dim1) : carayolSimilScaleVal (u₁ L) = 1 := similScaleVal_splitUnitElem hstar₁ _
    have h2 (L : CarayolDim1Subspace ((star w₁).below F)) : carayolSimilScaleVal (u₂ L) = 1 :=
      similScaleVal_splitUnitElem hstar₂ _
    dsimp only [u_diff]
    rw [carayolSimilScaleVal_mul,
      similScaleVal_inv_of_eq_one (by rw [carayolSimilScaleVal_mul, h2, h1, mul_one]),
      carayolSimilScaleVal_mul, h1, h2, mul_one, mul_one]
  -- `u_diff` is integral at `w₁` and trivial away from `w₁`, `star w₁`, so it lies in `𝒦`
  obtain ⟨h_mem, h_inv_mem⟩ := evalAtE_mem_localCarayolOrder_of_similMatAt_mem hφ₁_w heW_mem
  refine hK_in₁ u_diff hsc_diff (fun w' hw' hsw' ↦ ⟨1, 𝒦.one_mem, ?_⟩) h_mem h_inv_mem
  have hu₁_ne (L : Dim1) : carayolEvalAtE D E w' (u₁ L).val.val = 1 :=
    carayolSplitUnitElem_evalAtE_ne hstar₁ hw' hsw' _
  have hu₂_ne (L : CarayolDim1Subspace ((star w₁).below F)) :
      carayolEvalAtE D E w' (u₂ L).val.val = 1 :=
    carayolSplitUnitElem_evalAtE_ne hstar₂ hsw' (by rw [star_star]; exact hw') _
  have hi {z : carayolSimilAdelic D d} (hz : carayolEvalAtE D E w' z.val.val = 1) :
      carayolEvalAtE D E w' (z⁻¹ : carayolSimilAdelic D d).val.val = 1 := by
    have hm := congrArg (carayolEvalAtE D E w') (show (z⁻¹ : _).val.val * z.val.val = 1 from by
      rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one])
    rwa [map_mul, map_one, hz, mul_one] at hm
  dsimp only [u_diff]
  rw [Subgroup.coe_mul, Units.val_mul, map_mul,
    hi (by rw [Subgroup.coe_mul, Units.val_mul, map_mul, hu₂_ne, hu₁_ne, mul_one]),
    Subgroup.coe_mul, Units.val_mul, map_mul, hu₁_ne, hu₂_ne, mul_one, Subgroup.coe_one,
    Units.val_one, map_one, one_mul]

/-- Opposite-split-place cross-square bijection (`w₂ = star w₁`) modulo `𝒦`. -/
theorem carayolLevelCover_maxCompact_star_bijection
    {α : (carayolAlg D (cmCompositum F d))ˣ} {Q : Finset ℕ} {b_Q : ℕ → ℤ} {N₁ m_b s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {p₁ f₁ p₂ f₂ : ℕ} (hp₁ : p₁.Prime) {b₁ : ℤ}
    (hdvd₁ : (p₁ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₁ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₁ : 𝓞 _)))
    (hcop₁ : IsCoprime (carayolHalfInt F d - (b₁ : 𝓞 _)) (star (carayolHalfInt F d) - (b₁ : 𝓞 _)))
    (hp₂ : p₂.Prime) {b₂ : ℤ}
    (hdvd₂ : (p₂ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₂ : 𝓞 _)) * (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    (hcop₂ : IsCoprime (carayolHalfInt F d - (b₂ : 𝓞 _)) (star (carayolHalfInt F d) - (b₂ : 𝓞 _)))
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (hw₁_q : w₁.q = (w₁.below F).q) [Fintype (CarayolDim1Subspace (w₁.below F))]
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)] Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w₁,
      z ∈ localCarayolOrder 𝒪 d w₁ ↔ ∀ i j, carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ z i j ∈ New.LocInt w₁)
    (hstar₂ : star (star w₁) ≠ star w₁) [Fintype (CarayolDim1Subspace ((star w₁).below F))]
    (φ₂ : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)))
    (hφ₂_w : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w₁),
      z ∈ localCarayolOrder 𝒪 d (star w₁) ↔
        ∀ i j, carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₂ z i j ∈ New.LocInt (star w₁))
    (hK_in₁ : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ w₁ → w' ≠ star w₁ →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val =
            carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) w₁ u.val.val ∈ localCarayolOrder 𝒪 d w₁ →
      carayolEvalAtE D (cmCompositum F d) w₁ (u⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w₁ →
      u ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a)
    (hK_out₁ : ∀ k ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
      carayolEvalAtE D (cmCompositum F d) w₁ k.val.val ∈ localCarayolOrder 𝒪 d w₁ ∧
      carayolEvalAtE D (cmCompositum F d) w₁ (k⁻¹ : carayolSimilAdelic D d).val.val ∈ localCarayolOrder 𝒪 d w₁)
    (hK_in₂ : ∀ u : carayolSimilAdelic D d, carayolSimilScaleVal u = 1 →
      (∀ w' : New.FinPlace (cmCompositum F d), w' ≠ star w₁ → w' ≠ star (star w₁) →
        ∃ k₀ ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
          carayolEvalAtE D (cmCompositum F d) w' u.val.val =
            carayolEvalAtE D (cmCompositum F d) w' k₀.val.val) →
      carayolEvalAtE D (cmCompositum F d) (star w₁) u.val.val ∈ localCarayolOrder 𝒪 d (star w₁) →
      carayolEvalAtE D (cmCompositum F d) (star w₁) (u⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d (star w₁) →
      u ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a)
    (hK_out₂ : ∀ k ∈ carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a,
      carayolEvalAtE D (cmCompositum F d) (star w₁) k.val.val ∈ localCarayolOrder 𝒪 d (star w₁) ∧
      carayolEvalAtE D (cmCompositum F d) (star w₁) (k⁻¹ : carayolSimilAdelic D d).val.val ∈
        localCarayolOrder 𝒪 d (star w₁)) :
    let h₁ := fun L : CarayolDim1Subspace (w₁.below F) ↦
      carayolHeckeIsogElem (f := f₁) hp₁ hdvd₁ hcop₁ w₁ hstar₁ φ₁ L.1
    let h₂ := fun L : CarayolDim1Subspace ((star w₁).below F) ↦
      carayolHeckeIsogElem (f := f₂) hp₂ hdvd₂ hcop₂ (star w₁) hstar₂ φ₂ L.1
    ∃ σ : CarayolDim1Subspace (w₁.below F) × CarayolDim1Subspace ((star w₁).below F) ≃
        CarayolDim1Subspace ((star w₁).below F) × CarayolDim1Subspace (w₁.below F),
      ∀ p : CarayolDim1Subspace (w₁.below F) × CarayolDim1Subspace ((star w₁).below F),
        (h₂ (σ p).1 * h₁ (σ p).2)⁻¹ * (h₁ p.1 * h₂ p.2) ∈
          carayolExtraLevelStab 𝒪 d α Q b_Q N₁ m_b s a := by
  let _ := hw₁_q
  -- move `φ₂` and the lines at `(star w₁).below F` to `w₁.below F` along `star_place_below_eq`
  exact star_bijection_of_transport hp₁ hdvd₁ hcop₁ hp₂ hdvd₂ hcop₂ w₁ hstar₁ φ₁ hφ₁_w hstar₂ φ₂
    hK_in₁ (carayolAlgEquivCast (star_place_below_eq w₁) φ₂)
    (Equiv.cast (congrArg CarayolDim1Subspace (star_place_below_eq w₁)))
    (carayol_algEquiv_KM_of_star (fun hs y ↦ similScaleVal_splitUnitElem hs y) rfl hstar₁ hstar₂
      φ₁ hφ₁_w φ₂ hφ₂_w hK_in₂ hK_out₁ (star_place_below_eq w₁))
    (units_map_trans_algEquivCast_mem (star_place_below_eq w₁) φ₁ φ₂
      (carayol_algEquiv_KM_of_star (fun hs y ↦ similScaleVal_splitUnitElem hs y)
        (star_star w₁).symm hstar₂ hstar₁ φ₂ hφ₂_w φ₁ hφ₁_w hK_in₁ hK_out₂
        (star_place_below_eq w₁).symm))
    (carayolSimilMatAt_star_cosetElem w₁ hstar₂ φ₁ φ₂)

end StarBijection

end Lib.HilbertGalois.Carayol
