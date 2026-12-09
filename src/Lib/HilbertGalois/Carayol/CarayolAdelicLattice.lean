module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.General.NumberTheory.EmbeddingsAndDifferent
import Lib.HilbertGalois.Carayol.CarayolOrderCommensurable
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Full-rank discreteness of the Carayol period lattice `Λ_{z, g} ⊆ ℂ^{4g}`

Re-exports `CarayolAdelicLatticeBase` and `CarayolOrderCommensurable` and proves
`carayolPeriodLattice_isFullRank`: `carayolPeriodLattice 𝒪 d e₀ sgn z g` is a discrete full-rank
`ℤ`-lattice (`New.IsFullRankLattice`) in `carayolTangentSpace F`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section PeriodLatticeFullRank

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private def carayolRealEmbRat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    carayolAlg D (cmCompositum F d) →ₗ[ℚ] carayolComplexMatrix F where
  toFun := carayolRealEmb F d e₀
  map_add' x y := by
    ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
    · simp only [carayolRealEmb, hτ, ↓reduceIte, Pi.add_apply, Matrix.add_apply]
      rw [(splitQuatToMat_hom_and_trace d e₀).2.1 x y]; rfl
    · simp only [carayolRealEmb, hτ, ↓reduceIte, Pi.add_apply, Matrix.add_apply, ramQuatToMat]
      fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' q x := by
    have hq (τ : InfinitePlace F) (y : cmCompositum F d) :
        cmEmbAt F d τ ((q : cmCompositum F d) * y) = (q : ℂ) * cmEmbAt F d τ y := by
      rw [map_mul, map_ratCast]
    ext τ i j; open scoped Classical in by_cases hτ : τ = τ₀
    · simp only [carayolRealEmb, hτ, ↓reduceIte, Pi.smul_apply, Matrix.smul_apply,
        RingHom.id_apply, splitQuatToMat, Rat.smul_def, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, hq,
        Matrix.add_apply, smul_eq_mul]
      ring
    · simp only [carayolRealEmb, hτ, ↓reduceIte, Pi.smul_apply, Matrix.smul_apply,
        RingHom.id_apply, ramQuatToMat, Rat.smul_def, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, hq]
      fin_cases i <;> fin_cases j <;> simp <;> ring

private def carayolTangentEquiv (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1) (z : UpperHalfPlane) :
    carayolComplexMatrix F ≃ₗ[ℝ] carayolTangentSpace F where
  toFun X τ i j := carayolTangentMap τ₀ sgn z X τ i j
  invFun W τ := carayolTangentInvMap τ₀ sgn z (fun τ' ↦ Matrix.of (W τ')) τ
  left_inv X := (carayolTangentMap_intertwines τ₀ sgn hsgn z).1 X
  right_inv W := by ext τ i j; exact congrFun (congrFun (congrFun
    ((carayolTangentMap_intertwines τ₀ sgn hsgn z).2.1 (fun τ' ↦ Matrix.of (W τ'))) τ) i) j
  map_add' X Y := by ext τ i j; exact congrFun (congrFun (congrFun
    ((carayolTangentMap_intertwines τ₀ sgn hsgn z).2.2.1 X Y) τ) i) j
  map_smul' r X := by ext τ i j; exact congrFun (congrFun (congrFun
    ((carayolTangentMap_intertwines τ₀ sgn hsgn z).2.2.2.1 r X) τ) i) j

private lemma cmEmbAt_span_top (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] :
    Submodule.span ℝ (Set.range (fun y : cmCompositum F d ↦
      fun τ : InfinitePlace F ↦ cmEmbAt F d τ y)) = ⊤ := by
  classical
  let E := cmCompositum F d
  have hd : (0 : ℝ) < d :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := Fact.out (p := d % 4 = 3); omega))
  have hplace : ∀ w : InfinitePlace E, ∃ τ : InfinitePlace F, InfinitePlace.mk (cmEmbAt F d τ) = w := by
    intro w
    let τ : InfinitePlace F := InfinitePlace.mk (w.embedding.comp (algebraMap F E))
    have hφ : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap F E)) :=
      ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun c ↦ by
        change starRingEnd ℂ (w.embedding (algebraMap F E c)) = _
        rw [← Complex.star_def, ← New.map_star_complex, cmCompositum_star_algebraMap]; rfl
    have hbase (c : F) : w.embedding (algebraMap F E c) = (Lib.HilbertModularForms.realEmb τ c : ℂ) := by
      change w.embedding (algebraMap F E c) =
        (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal τ) c : ℂ)
      rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hφ]; rfl
    have hsq : (w.embedding (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by
      rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
    have him : 2 * (w.embedding (sqrtNegDGen F d)).re * (w.embedding (sqrtNegDGen F d)).im = 0 := by
      have h := congrArg Complex.im hsq
      simp only [sq, Complex.mul_im, Complex.neg_im, Complex.natCast_im, neg_zero] at h; linarith
    have hre_sq : (w.embedding (sqrtNegDGen F d)).re ^ 2 - (w.embedding (sqrtNegDGen F d)).im ^ 2 = -(d : ℝ) := by
      have h := congrArg Complex.re hsq
      simp only [sq, Complex.mul_re, Complex.neg_re, Complex.natCast_re] at h; linarith
    have hre0 : (w.embedding (sqrtNegDGen F d)).re = 0 := by
      rcases mul_eq_zero.mp him with h1 | h2 <;> [linarith; nlinarith [sq_nonneg (w.embedding (sqrtNegDGen F d)).re]]
    have him_sq : (w.embedding (sqrtNegDGen F d)).im ^ 2 = (Real.sqrt d) ^ 2 := by
      rw [hre0, zero_pow two_ne_zero, zero_sub] at hre_sq; rw [Real.sq_sqrt hd.le]; linarith
    have hspec := cmEmbAt_spec (F := F) d τ
    refine ⟨τ, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_eq | him_eq
    · have hw_eq : w.embedding = cmEmbAt F d τ := by
        ext y; rw [cmRealPart_add_cmImagPart d y, map_add, map_mul, map_add, map_mul,
          hbase, hbase, hspec.1, hspec.1, hspec.2.1,
          show w.embedding (sqrtNegDGen F d) = Complex.I * (Real.sqrt d : ℂ) from
            Complex.ext (by simp [hre0]) (by simp [him_eq])]
      rw [← hw_eq, InfinitePlace.mk_embedding]
    · have hw_eq : w.embedding = ComplexEmbedding.conjugate (cmEmbAt F d τ) := by
        ext y; rw [cmRealPart_add_cmImagPart d y, map_add, map_mul, hbase, hbase]
        change _ = (starRingEnd ℂ) (cmEmbAt F d τ (algebraMap F (cmCompositum F d) (cmRealPart d y) +
          algebraMap F (cmCompositum F d) (cmImagPart d y) * sqrtNegDGen F d))
        rw [map_add, map_mul, hspec.1, hspec.1, hspec.2.1, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal,
          show w.embedding (sqrtNegDGen F d) = -(Complex.I * (Real.sqrt d : ℂ)) from
            Complex.ext (by simp [hre0]) (by simp [him_eq])]
        ring
      rw [← InfinitePlace.mk_embedding w, hw_eq, InfinitePlace.mk_conjugate_eq]
  have hinj : Function.Injective (fun τ : InfinitePlace F ↦ InfinitePlace.mk (cmEmbAt F d τ)) := by
    intro τ₁ τ₂ h
    apply InfinitePlace.ext; intro c
    have hnorm := congrArg (fun w : InfinitePlace E ↦ w (algebraMap F E c)) h
    change ‖cmEmbAt F d τ₁ (algebraMap F E c)‖ = ‖cmEmbAt F d τ₂ (algebraMap F E c)‖ at hnorm
    rw [(cmEmbAt_spec (F := F) d τ₁).1, (cmEmbAt_spec (F := F) d τ₂).1] at hnorm
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
      ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₁),
      ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ₂)]
    exact hnorm
  let e : InfinitePlace F ≃ {w : InfinitePlace E // InfinitePlace.IsComplex w} :=
    Equiv.ofBijective (fun τ ↦ ⟨InfinitePlace.mk (cmEmbAt F d τ), IsTotallyComplex.isComplex _⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨w, _⟩ ↦ let ⟨τ, hτ⟩ := hplace w; ⟨τ, Subtype.ext hτ⟩⟩
  let sgnC (τ : InfinitePlace F) : ℂ ≃ₗ[ℝ] ℂ :=
    if (e τ).1.embedding = cmEmbAt F d τ then LinearEquiv.refl ℝ ℂ else Complex.conjCLE.toLinearEquiv
  let ψ : mixedEmbedding.mixedSpace E →ₗ[ℝ] (InfinitePlace F → ℂ) :=
    { toFun m τ := sgnC τ (m.2 (e τ))
      map_add' _ _ := by ext τ; simp
      map_smul' _ _ := by ext τ; exact map_smul (sgnC τ) _ _ }
  have hψ_surj : Function.Surjective ψ := fun v ↦
    ⟨(0, fun w ↦ (sgnC (e.symm w)).symm (v (e.symm w))), by ext τ; simp [ψ]⟩
  have hψ_mixed (y : E) : ψ (mixedEmbedding E y) = fun τ ↦ cmEmbAt F d τ y := by
    ext τ; dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, mixedEmbedding.mixedEmbedding_apply_isComplex]
    by_cases h : (e τ).1.embedding = cmEmbAt F d τ
    · simp [sgnC, h]
    · have hconj : (e τ).1.embedding = ComplexEmbedding.conjugate (cmEmbAt F d τ) :=
        (InfinitePlace.embedding_mk_eq (cmEmbAt F d τ)).resolve_left h
      simp [sgnC, hconj]
  rw [eq_top_iff]; intro v _
  obtain ⟨m, rfl⟩ := hψ_surj v
  have hm : m ∈ Submodule.span ℝ (Set.range (mixedEmbedding.latticeBasis E)) :=
    (mixedEmbedding.latticeBasis E).span_eq ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ ψ x ∈ Submodule.span ℝ _) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact smul_mem _ r ha) hm
  rintro _ ⟨i, rfl⟩; rw [mixedEmbedding.latticeBasis_apply, hψ_mixed]
  exact Submodule.subset_span ⟨_, rfl⟩

private lemma carayolRealEmb_span_top {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    Submodule.span ℝ (Set.range (carayolRealEmb F d e₀)) = ⊤ := by
  classical
  let E := cmCompositum F d
  let q : Fin 4 → carayolAlg D E :=
    ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  let matBasis (τ : InfinitePlace F) (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
    carayolRealEmb F d e₀ (q k) τ
  have hsmul (y : E) (k : Fin 4) (τ : InfinitePlace F) :
      carayolRealEmb F d e₀ (y • q k) τ = cmEmbAt F d τ y • matBasis τ k := by
    fin_cases k <;> by_cases hτ : τ = τ₀ <;>
      simp [matBasis, q, carayolRealEmb, hτ, splitQuatToMat, ramQuatToMat, smul_eq_mul] <;> ring_nf
  have hmat_span : ∀ τ : InfinitePlace F, Submodule.span ℂ (Set.range (matBasis τ)) = ⊤ := by
    intro τ; let S := Submodule.span ℂ (Set.range (matBasis τ))
    rw [eq_top_iff]; intro M _; by_cases hτ : τ = τ₀
    · subst hτ
      let q₀ : Fin 4 → D.atInfPlace τ :=
        ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
      have hreal (A : Matrix (Fin 2) (Fin 2) ℝ) : A.map (algebraMap ℝ ℂ) ∈ S := by
        let x : D.atInfPlace τ := e₀.symm A
        have hx : x = x.re • q₀ 0 + x.imI • q₀ 1 + x.imJ • q₀ 2 + x.imK • q₀ 3 := by ext <;> simp [q₀]
        have hA : A = x.re • e₀ (q₀ 0) + x.imI • e₀ (q₀ 1) + x.imJ • e₀ (q₀ 2) + x.imK • e₀ (q₀ 3) := by
          simpa [x, map_add, map_smul] using congrArg e₀ hx
        have hmat (k : Fin 4) : (e₀ (q₀ k)).map (algebraMap ℝ ℂ) = matBasis τ k := by
          fin_cases k <;> simp [matBasis, q, q₀, carayolRealEmb, splitQuatToMat]
        have haddR (A B : Matrix (Fin 2) (Fin 2) ℝ) :
            (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := by ext i j; simp
        have hsmulR (r : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
            (r • B).map (algebraMap ℝ ℂ) = (r : ℂ) • B.map (algebraMap ℝ ℂ) := by ext i j; simp
        rw [hA, haddR, haddR, haddR, hsmulR, hsmulR, hsmulR, hsmulR, hmat 0, hmat 1, hmat 2, hmat 3]
        exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
          (S.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))) (S.smul_mem _ (Submodule.subset_span ⟨3, rfl⟩))
      rw [show M = (M.map Complex.re).map (algebraMap ℝ ℂ) +
          Complex.I • (M.map Complex.im).map (algebraMap ℝ ℂ) by ext i j; apply Complex.ext <;> simp]
      exact S.add_mem (hreal _) (S.smul_mem _ (hreal _))
    · obtain ⟨ha, hb⟩ := realEmb_a_b_neg_of_not_split (hindef.2 τ hτ)
      have hsa : (Real.sqrt (-Lib.HilbertModularForms.realEmb τ D.a) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr ha)).ne'
      have hsb : (Real.sqrt (-Lib.HilbertModularForms.realEmb τ D.b) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hb)).ne'
      let sa : ℂ := (Real.sqrt (-Lib.HilbertModularForms.realEmb τ D.a) : ℂ)
      let sb : ℂ := (Real.sqrt (-Lib.HilbertModularForms.realEmb τ D.b) : ℂ)
      rw [show M = ((M 0 0 + M 1 1) / 2) • matBasis τ 0 +
          ((M 0 0 - M 1 1) / (2 * Complex.I * sa)) • matBasis τ 1 +
          ((M 0 1 - M 1 0) / (2 * sb)) • matBasis τ 2 +
          ((M 0 1 + M 1 0) / (2 * Complex.I * sa * sb)) • matBasis τ 3 by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matBasis, q, carayolRealEmb, hτ, ramQuatToMat, sa, sb] <;>
          field_simp [hsa, hsb, Complex.I_ne_zero] <;> ring]
      exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
        (S.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))) (S.smul_mem _ (Submodule.subset_span ⟨3, rfl⟩))
  rw [eq_top_iff]; intro X _
  have hX : ∀ τ : InfinitePlace F, ∃ c : Fin 4 → ℂ, X τ = ∑ k : Fin 4, c k • matBasis τ k := fun τ ↦
    let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmat_span τ ▸ Submodule.mem_top)
    ⟨c, hc.symm⟩
  choose c hc using hX
  have hXeq : X = ∑ k : Fin 4, (fun τ ↦ c τ k • matBasis τ k) := by ext τ i j; simp [hc τ, Finset.sum_apply]
  rw [hXeq]; refine Submodule.sum_mem _ fun k _ ↦ ?_
  let Φ : (InfinitePlace F → ℂ) →ₗ[ℝ] carayolComplexMatrix F :=
    { toFun v τ := v τ • matBasis τ k
      map_add' _ _ := by ext τ i j; simp; ring
      map_smul' r v := by ext τ i j; simp [Complex.real_smul]; ring }
  have hv_mem : (fun τ ↦ c τ k) ∈ Submodule.span ℝ (Set.range (fun y : E ↦
      fun τ : InfinitePlace F ↦ cmEmbAt F d τ y)) := cmEmbAt_span_top (F := F) d ▸ Submodule.mem_top
  change Φ (fun τ ↦ c τ k) ∈ Submodule.span ℝ (Set.range (carayolRealEmb F d e₀))
  refine Submodule.span_induction (p := fun v _ ↦ Φ v ∈ Submodule.span ℝ _) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact smul_mem _ r ha) hv_mem
  rintro _ ⟨y, rfl⟩
  rw [show Φ (fun τ ↦ cmEmbAt F d τ y) = carayolRealEmb F d e₀ (y • q k) by ext τ i j; simp [Φ, hsmul y k τ]]
  exact Submodule.subset_span ⟨y • q k, rfl⟩

omit [NumberField.IsTotallyReal F] in
private lemma carayolOrder_finite_free {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] :
    let O_sub : Submodule ℤ (carayolAlg D (cmCompositum F d)) :=
      (carayolOrder 𝒪 d).toAddSubgroup.toIntSubmodule
    Module.Finite ℤ O_sub ∧ Module.Free ℤ O_sub := by
  classical
  let E := cmCompositum F d; let B := carayolAlg D E
  let O_sub : Submodule ℤ B := (carayolOrder 𝒪 d).toAddSubgroup.toIntSubmodule
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
  let bE := RingOfIntegers.basis E
  let T : Finset B := (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 E))).biUnion
    fun i ↦ s.image fun y ↦ ((bE i : E) • quatMap (algebraMap F E) y)
  let M : Submodule ℤ B := Submodule.span ℤ (T : Set B)
  have h_mem_M : ∀ (r : 𝓞 E) (g : D.Carrier), g ∈ 𝒪.carrier → (r : E) • quatMap (algebraMap F E) g ∈ M := by
    intro r g hg; obtain ⟨c, rfl⟩ := hs_span g hg; rw [map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun y _ ↦ ?_
    have hsmul : quatMap (algebraMap F E) ((c y : F) • (y : D.Carrier)) =
        algebraMap F E (c y : F) • quatMap (algebraMap F E) y.1 := by
      rcases y.1 with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap, Algebra.smul_def]
    rw [hsmul, smul_smul]
    let a : 𝓞 E := r * algebraMap (𝓞 F) (𝓞 E) (c y)
    have ha_eq : (a : E) = (r : E) * algebraMap F E (c y : F) := rfl
    rw [← ha_eq, ← bE.sum_repr a]; push_cast; rw [Finset.sum_smul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩)))
  have h_mul_M : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx y hy; revert y hy
    refine Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ M, x * y ∈ M) ?_ (by simp)
      (fun _ _ _ _ ha hb y hy ↦ by rw [add_mul]; exact M.add_mem (ha y hy) (hb y hy))
      (fun n _ _ ha y hy ↦ by rw [smul_mul_assoc]; exact M.smul_mem n (ha y hy)) hx
    intro x hxT y hy
    refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ M) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact M.add_mem ha hb)
      (fun n _ _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem n ha) hy
    intro y hyT
    obtain ⟨i₁, -, h₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hxT)
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨i₂, -, h₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hyT)
    obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp h₂
    have hprod : ((bE i₁ : E) • quatMap (algebraMap F E) g₁) *
        ((bE i₂ : E) • quatMap (algebraMap F E) g₂) =
        ((bE i₁ * bE i₂ : 𝓞 E) : E) • quatMap (algebraMap F E) (g₁ * g₂) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul]; simp
    rw [hprod]; exact h_mem_M (bE i₁ * bE i₂) (g₁ * g₂) (𝒪.carrier.mul_mem (hs_mem g₁ hg₁) (hs_mem g₂ hg₂))
  have h_le : O_sub ≤ M := by
    intro x hx; change x ∈ carayolOrder 𝒪 d at hx
    induction hx using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨r, rfl⟩ | ⟨g, hg, rfl⟩
      · have h1 : (⟨(r : E), 0, 0, 0⟩ : B) = (r : E) • quatMap (algebraMap F E) 1 := by
          rw [map_one]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
            simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
              QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
          · exact (mul_one _).symm
          all_goals exact (mul_zero _).symm
        dsimp only; rw [h1]; exact h_mem_M r 1 𝒪.carrier.one_mem
      · rw [show quatMap (algebraMap F E) g = ((1 : 𝓞 E) : E) • quatMap (algebraMap F E) g by simp]
        exact h_mem_M 1 g hg
    | zero => exact M.zero_mem
    | one => rw [show (1 : B) = ((1 : 𝓞 E) : E) • quatMap (algebraMap F E) 1 by simp]; exact h_mem_M 1 1 𝒪.carrier.one_mem
    | add _ _ _ _ ha hb => exact M.add_mem ha hb
    | neg _ _ ha => exact M.neg_mem ha
    | mul _ _ _ _ ha hb => exact h_mul_M _ ha _ hb
  have hM_fin : Module.Finite ℤ M := Module.Finite.of_fg (Submodule.fg_span T.finite_toSet)
  have hO_fin : Module.Finite ℤ O_sub :=
    Module.Finite.of_injective (Submodule.inclusion h_le) (Submodule.inclusion_injective h_le)
  have _ : HasUniqueDiv B := .of_module_rat _
  have hO_tf : Module.IsTorsionFree ℤ O_sub :=
    Function.Injective.moduleIsTorsionFree O_sub.subtype (Submodule.subtype_injective _) fun _ _ ↦ rfl
  exact ⟨hO_fin, Module.free_of_finite_type_torsion_free'⟩

/-- `carayolPeriodLattice 𝒪 d e₀ sgn z g` is a full-rank discrete `ℤ`-lattice in
`carayolTangentSpace F` (`New.IsFullRankLattice`). -/
theorem carayolPeriodLattice_isFullRank {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (sgn : InfinitePlace F → ℝ) (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (z : UpperHalfPlane) (g : D.QuatAdelic) :
    New.IsFullRankLattice (carayolPeriodLattice 𝒪 d e₀ sgn z g) := by
  classical
  let E := cmCompositum F d; let B := carayolAlg D E
  let O_sub : Submodule ℤ B := (carayolOrder 𝒪 d).toAddSubgroup.toIntSubmodule
  obtain ⟨hO_fin, hO_free⟩ := carayolOrder_finite_free 𝒪 d
  have _ := hO_fin; have _ := hO_free
  let bO := Module.Free.chooseBasis ℤ O_sub
  let v : Module.Free.ChooseBasisIndex ℤ O_sub → B := fun i ↦ (bO i : B)
  have hv_linQ : LinearIndependent ℚ v :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (bO.linearIndependent.map' O_sub.subtype (Submodule.ker_subtype _))
  have hv_spanZ : Submodule.span ℤ (Set.range v) = O_sub := by
    have h1 : Set.range v = O_sub.subtype '' Set.range bO := by ext x; simp [v]
    rw [h1, ← Submodule.map_span, bO.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hv_spanQ : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [← Submodule.span_span_of_tower ℤ, hv_spanZ]; exact carayolOrder_span_rat 𝒪 d
  let bQ : Module.Basis (Module.Free.ChooseBasisIndex ℤ O_sub) ℚ B := Module.Basis.mk hv_linQ hv_spanQ.ge
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ O_sub) = 8 * Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_basis bQ, carayolAlg_finrank_rat D E (cmCompositum_finrank_eq_two F hd)]
  have hfinrank_tan : Module.finrank ℝ (carayolTangentSpace F) = 8 * Module.finrank ℚ F := by
    have hcard_inf : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
    rw [← Module.finrank_mul_finrank ℝ ℂ (carayolTangentSpace F), Complex.finrank_real_complex]
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, Fintype.card_fin, hcard_inf]; ring
  let T_equiv := carayolTangentEquiv τ₀ sgn hsgn z
  let f_rat : B →ₗ[ℚ] carayolTangentSpace F :=
    (T_equiv.toLinearMap.restrictScalars ℚ).comp (carayolRealEmbRat d e₀)
  have hf_span_top : Submodule.span ℝ (Set.range f_rat) = ⊤ := by
    have h1 : Set.range f_rat = (T_equiv : carayolComplexMatrix F →ₗ[ℝ] carayolTangentSpace F) ''
        Set.range (carayolRealEmb F d e₀) := Set.ext fun y ↦
      ⟨fun ⟨x, hx⟩ ↦ ⟨carayolRealEmb F d e₀ x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
    rw [h1, ← Submodule.map_span, carayolRealEmb_span_top hindef d e₀, Submodule.map_top, LinearEquiv.range]
  let w : Module.Free.ChooseBasisIndex ℤ O_sub → carayolTangentSpace F := f_rat ∘ v
  have hw_span : ⊤ ≤ Submodule.span ℝ (Set.range w) := by
    rw [← hf_span_top, Submodule.span_le]; rintro _ ⟨x, rfl⟩
    refine Submodule.span_induction (p := fun z _ ↦ f_rat z ∈ Submodule.span ℝ (Set.range w))
      (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun q z _ ha ↦ by rw [map_smul, ← IsScalarTower.algebraMap_smul ℝ q]; exact Submodule.smul_mem _ _ ha)
      (hv_spanQ ▸ Submodule.mem_top : x ∈ Submodule.span ℚ (Set.range v))
  let b_tan : Module.Basis (Module.Free.ChooseBasisIndex ℤ O_sub) ℝ (carayolTangentSpace F) :=
    basisOfTopLeSpanOfCardEqFinrank w hw_span (hcard.trans hfinrank_tan.symm)
  let L_O : Submodule ℤ (carayolTangentSpace F) := O_sub.map (f_rat.restrictScalars ℤ)
  have hLO_eq : L_O = Submodule.span ℤ (Set.range b_tan) := by
    rw [show Set.range b_tan = (f_rat.restrictScalars ℤ) '' Set.range v by
      ext y; simp [b_tan, w, coe_basisOfTopLeSpanOfCardEqFinrank], ← Submodule.map_span, hv_spanZ]
  have hLO_disc : DiscreteTopology L_O := by rw [hLO_eq]; infer_instance
  have hLO_span : Submodule.span ℝ (L_O : Set (carayolTangentSpace F)) = ⊤ := by rw [hLO_eq]; exact ZSpan.span_top b_tan
  let L_g := carayolPeriodLattice 𝒪 d e₀ sgn z g
  have hLg_eq : L_g = (carayolRatLattice 𝒪 d g).map (f_rat.restrictScalars ℤ) := by
    dsimp only [L_g, carayolPeriodLattice]
    rw [show carayolPeriodMap d e₀ sgn z = ⇑(f_rat.restrictScalars ℤ) from rfl, ← Submodule.map_span, Submodule.span_eq]
  obtain ⟨m₁, m₂, hm₁, hm₂, h1, h2⟩ := carayolRatLattice_commensurable_order 𝒪 d g
  have hm₁_ne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  have hm₂_ne : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
  have hLg_disc : DiscreteTopology L_g := by
    let φ : L_g → L_O := fun ⟨x, hx⟩ ↦ ⟨(m₂ : ℤ) • x, by
      rw [hLg_eq] at hx; obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨(m₂ : ℤ) • y, h2 y hy, map_zsmul _ _ _⟩⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk ((continuous_const_smul (m₂ : ℤ)).comp continuous_subtypeVal) _
    have hφ_inj : Function.Injective φ := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦ by
      have h' : (m₂ : ℤ) • x₁ = (m₂ : ℤ) • x₂ := congrArg Subtype.val h
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at h'
      exact Subtype.ext (smul_right_injective _ hm₂_ne h')
    exact DiscreteTopology.of_continuous_injective hφ_cont hφ_inj
  have hLg_lat : IsZLattice ℝ L_g := ⟨by
    rw [eq_top_iff, ← hLO_span]; refine Submodule.span_le.mpr fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact (Submodule.smul_mem_iff _ hm₁_ne).mp <| Submodule.subset_span <| hLg_eq ▸
      Submodule.mem_map.mpr ⟨(m₁ : ℤ) • y, h1 y hy,
        by rw [map_zsmul (f_rat.restrictScalars ℤ), ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]⟩⟩
  exact {}

end PeriodLatticeFullRank

end Lib.HilbertGalois.Carayol
