module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelClosure
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
import Lib.HilbertModularForms.Geometry.Engine.RMArcReduction
import Lib.HilbertModularForms.Geometry.Engine.RMCutOutComplex
import Lib.HilbertModularForms.Geometry.Engine.RMGoodReductionOne
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordShift
import Lib.HilbertModularForms.Geometry.Engine.RMPeakValuation
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannMaps
import Lib.HilbertModularForms.Geometry.Engine.RMStalkClosure
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Smooth-Fiber Open Locus `smoothFiberOpen` and Membership in `openAbelianLocus`

Defines the Zariski-open `smoothFiberOpen π := (π '' π.smoothLocusᶜ)ᶜ ⊆ S` for a proper locally
finitely presented morphism `π : A ⟶ S`, and proves that every cut-out peak point of
`RMLevelClosure` — in particular every complex point and every good-reduction arc — lands in
`openAbelianLocus C ι (smoothFiberOpen z)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The maximal Zariski-open subset of `S` whose fibres under a proper locally finitely presented
morphism `π : A ⟶ S` lie entirely inside `π.smoothLocus`. -/
def smoothFiberOpen {A S : Scheme.{0}} (π : A ⟶ S) [IsProper π]
    [LocallyOfFinitePresentation π] : S.Opens :=
  ⟨(π '' (π.smoothLocus : Set A)ᶜ)ᶜ,
    (π.isClosedMap _ π.smoothLocus.is_open'.isClosed_compl).isOpen_compl⟩

theorem mem_smoothFiberOpen_iff {A S : Scheme.{0}} (π : A ⟶ S) [IsProper π]
    [LocallyOfFinitePresentation π] (z : S) :
    z ∈ smoothFiberOpen π ↔ ∀ a : A, π a = z → a ∈ π.smoothLocus := by
  simp only [smoothFiberOpen, TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff, Set.mem_image,
    not_exists, not_and]
  exact ⟨fun h a ha ↦ by_contra fun hn ↦ h a hn ha, fun h a ha hpi ↦ ha (h a hpi)⟩

theorem smooth_morphismRestrict_smoothFiberOpen {A S : Scheme.{0}} (π : A ⟶ S) [IsProper π]
    [LocallyOfFinitePresentation π] :
    Smooth (π ∣_ smoothFiberOpen π) := by
  let U := smoothFiberOpen π
  have hle : π ⁻¹ᵁ U ≤ π.smoothLocus := fun _ hx ↦ (mem_smoothFiberOpen_iff π _).1 hx _ rfl
  have htop : ((π ⁻¹ᵁ U).ι ≫ π).smoothLocus = ⊤ := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]; exact fun x _ ↦ hle x.2
  have hsm : Smooth ((π ∣_ U) ≫ U.ι) := by
    rw [(isPullback_morphismRestrict π U).w, ← Scheme.Hom.smoothLocus_eq_top_iff]; exact htop
  have hp : IsPullback (𝟙 _) (π ∣_ U) ((π ∣_ U) ≫ U.ι) U.ι :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk (Category.id_comp _) (fun c ↦ c.fst)
      (fun _ ↦ Category.comp_id _) (fun c ↦ (cancel_mono U.ι).1 ((Category.assoc _ _ _).trans c.condition))
      (fun _ m hm _ ↦ (Category.comp_id m).symm.trans hm))
  exact MorphismProperty.of_isPullback hp hsm

private def rmIntActionHom : 𝓞 F →+* (RMComplexSpace F →L[ℂ] RMComplexSpace F) :=
  { toFun := rmIntAction, map_one' := by ext z w; simp [rmIntAction],
    map_mul' := fun a b ↦ by ext z w; simp [rmIntAction, map_mul, mul_assoc],
    map_zero' := by ext z w; simp [rmIntAction], map_add' := fun a b ↦ by ext z w; simp [rmIntAction, map_add, add_mul] }

private lemma isCutOutAt_comp_specMap {J I K₀ k : Type} [Finite J] [Field K₀] [Field k]
    (φ : K₀ →+* k) {S : Scheme.{0}} {r i : ℕ} {σ : ℕ → ℕ}
    {P : I → LineBundle S J} (hP : ∀ a : I, (P a).IsLinearSystem)
    {t₀ : Spec (CommRingCat.of K₀) ⟶ S} {Z₀ : Set (J → K₀)}
    (hZ₀ : IsCutOutAt r i σ P t₀ Z₀) :
    IsCutOutAt r i σ P (specMap φ ≫ t₀) ((fun v j ↦ φ (v j)) '' Z₀) := by
  classical
  let : Algebra K₀ k := φ.toAlgebra
  let b := Module.Free.chooseBasis K₀ k; let ιb := Module.Free.ChooseBasisIndex K₀ k
  intro l hl c
  have hl₀ : ∀ a : I, LandsIn t₀ ((P a).opens (l a)) := fun a ↦ by
    have hm : t₀ ((specMap φ) (IsLocalRing.closedPoint k)) ∈ (P a).opens (l a) :=
      landsIn_iff_mem.1 (hl a)
    rw [Subsingleton.elim ((specMap φ) (IsLocalRing.closedPoint k)) (IsLocalRing.closedPoint K₀)] at hm
    exact landsIn_iff_mem.2 hm
  obtain ⟨_, h_rank, h_vanish⟩ := hZ₀ l hl₀ c
  let I₀ : Ideal (MvPolynomial J K₀) := ⨅ v ∈ {v ∈ Z₀ | v c ≠ 0}, RingHom.ker (MvPolynomial.eval fun j ↦ v j / v c)
  let Z : Set (J → k) := (fun v j ↦ φ (v j)) '' Z₀
  let I₁ : Ideal (MvPolynomial J k) := ⨅ v ∈ {v ∈ Z | v c ≠ 0}, RingHom.ker (MvPolynomial.eval fun j ↦ v j / v c)
  have h_eval_map (x : J → K₀) (f : MvPolynomial J K₀) :
      MvPolynomial.eval (fun j ↦ φ (x j)) (f.map φ) = φ (MvPolynomial.eval x f) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [map_mul, map_prod, map_pow]
  have hI₀_le : I₀.map (MvPolynomial.map φ) ≤ I₁ := by
    rw [Ideal.map_le_iff_le_comap]; intro f hf
    rw [Ideal.mem_comap, Submodule.mem_iInf _]; intro v; rw [Submodule.mem_iInf _]
    rintro ⟨⟨v₀, hv₀, rfl⟩, hvc⟩
    have hf₀ := RingHom.mem_ker.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf v₀) ⟨hv₀, fun h ↦ hvc (by simp [h])⟩)
    rw [RingHom.mem_ker]; simp only [← map_div₀, h_eval_map _ f, hf₀, map_zero]
  have h_sum_repr (S : Finset ιb) (x : k) (hx : (b.repr x).support ⊆ S) : x = ∑ α ∈ S, (b.repr x α) • b α := by
    have h0 := (b.linearCombination_repr x).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h0
    exact h0.trans (Finset.sum_subset hx fun α _ hα ↦ by simp [Finsupp.notMem_support_iff.1 hα])
  have decomp (g : MvPolynomial J k) : ∃ S : Finset ιb, ∃ comp : ιb → MvPolynomial J K₀,
      g = ∑ α ∈ S, MvPolynomial.C (b α) * (comp α).map φ ∧
      (∀ d, g ∈ MvPolynomial.homogeneousSubmodule J k d → ∀ α, comp α ∈ MvPolynomial.homogeneousSubmodule J K₀ d) ∧
      ∀ x : J → K₀, MvPolynomial.eval (fun j ↦ φ (x j)) g = ∑ α ∈ S, MvPolynomial.eval x (comp α) • b α := by
    let S : Finset ιb := g.support.biUnion (fun m ↦ (b.repr (g.coeff m)).support)
    let comp (α : ιb) : MvPolynomial J K₀ := ∑ m ∈ g.support, MvPolynomial.monomial m (b.repr (g.coeff m) α)
    have h_eq : g = ∑ α ∈ S, MvPolynomial.C (b α) * (comp α).map φ := by
      ext m
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, comp,
        MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ne_eq]
      by_cases hm : g.coeff m = 0
      · simp [hm]
      · simp only [hm, not_false_eq_true, ↓reduceIte, mul_comm (b _), ← RingHom.algebraMap_toAlgebra φ, ← Algebra.smul_def]
        exact h_sum_repr S _ (Finset.subset_biUnion_of_mem (fun m ↦ (b.repr (g.coeff m)).support) (MvPolynomial.mem_support_iff.2 hm))
    refine ⟨S, comp, h_eq, fun d hg α ↦ Submodule.sum_mem _ fun m hm ↦ ?_, fun x ↦ ?_⟩
    · refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [Finsupp.degree_eq_weight_one]; exact hg (MvPolynomial.mem_support_iff.1 (by simpa using hm))
    · conv_lhs => rw [h_eq]; simp only [map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [h_eval_map, mul_comm, ← RingHom.algebraMap_toAlgebra φ, ← Algebra.smul_def]
  have h_decomp_mem {S : Finset ιb} (h : ιb → MvPolynomial J K₀)
      (h_mem : ∑ α ∈ S, MvPolynomial.C (b α) * (h α).map φ ∈ I₁) : ∀ α ∈ S, h α ∈ I₀ := by
    intro α hα; rw [Submodule.mem_iInf _]; intro v₀; rw [Submodule.mem_iInf _]; rintro ⟨hv₀, hv₀c⟩
    have hev := RingHom.mem_ker.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h_mem _) ⟨⟨v₀, hv₀, rfl⟩, by simp [hv₀c]⟩)
    simp only [map_sum, map_mul, MvPolynomial.eval_C, ← map_div₀, h_eval_map] at hev
    exact linearIndependent_iff'.1 b.linearIndependent S _
      (by simpa only [mul_comm (b _), ← RingHom.algebraMap_toAlgebra φ, ← Algebra.smul_def] using hev) α hα
  have h_lin_comb {S : Finset ιb} {n : ℕ} (c : ιb → Fin n → K₀) (f : Fin n → MvPolynomial J K₀) :
      ∑ β, MvPolynomial.C (∑ α ∈ S, c α β • b α) * (f β).map φ = ∑ α ∈ S, MvPolynomial.C (b α) * (∑ β, c α β • f β).map φ := by
    calc ∑ β, MvPolynomial.C (∑ α ∈ S, c α β • b α) * (f β).map φ
        = ∑ β, ∑ α ∈ S, MvPolynomial.C (b α) * (MvPolynomial.C (φ (c α β)) * (f β).map φ) :=
          Finset.sum_congr rfl fun β _ ↦ by
            simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [Finset.sum_comm]; simp [map_sum, Algebra.smul_def, Finset.mul_sum]
  refine ⟨by rw [Submodule.mem_iInf _]; intro v; rw [Submodule.mem_iInf _]; intro ⟨_, hvc⟩; simp [RingHom.mem_ker, hvc],
      fun j ↦ ?_, fun j hj g hg ↦ ?_⟩
  · let V₀ := imageMod I₀ (MvPolynomial.homogeneousSubmodule J K₀ (r ^ j))
    let V₁ := imageMod I₁ (MvPolynomial.homogeneousSubmodule J k (r ^ j))
    let : Fintype J := Fintype.ofFinite J
    have : Finite {d : J →₀ ℕ | Finsupp.degree d = r ^ j} :=
      ((Finset.univ : Finset J).finsuppAntidiag (r ^ j)).finite_toSet.subset fun d hd ↦
        Finset.mem_finsuppAntidiag.2 ⟨by simpa [Finsupp.degree_eq_sum] using hd, Finset.subset_univ _⟩
    have : Module.Finite K₀ (MvPolynomial.homogeneousSubmodule J K₀ (r ^ j)) := by
      rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
      exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport K₀ _)
    have : Module.Finite K₀ V₀ := Module.Finite.map _ _
    let e₀ := Module.finBasisOfFinrankEq K₀ V₀ (h_rank j)
    choose f₀ hf₀_mem hf₀_eq using fun β : Fin (σ j) ↦ (e₀ β).2
    let v₁ (β : Fin (σ j)) : V₁ := ⟨Ideal.Quotient.mkₐ k I₁ ((f₀ β).map φ), Submodule.mem_map_of_mem ((hf₀_mem β).map φ)⟩
    have hv₁_indep : LinearIndependent k v₁ := by
      rw [Fintype.linearIndependent_iff]; intro d hd β
      have h_mem : ∑ γ : Fin (σ j), MvPolynomial.C (d γ) * (f₀ γ).map φ ∈ I₁ := by
        have h0 := congrArg Subtype.val hd
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, v₁] at h0
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k I₁]
        simpa only [map_sum, Algebra.smul_def, ← (Ideal.Quotient.mkₐ k I₁).commutes, ← MvPolynomial.C_eq_algebraMap, map_mul] using h0
      let Sd : Finset ιb := Finset.univ.biUnion fun γ ↦ (b.repr (d γ)).support
      have hd_eq (γ : Fin (σ j)) : d γ = ∑ α ∈ Sd, b.repr (d γ) α • b α :=
        h_sum_repr Sd _ (Finset.subset_biUnion_of_mem (fun γ ↦ (b.repr (d γ)).support) (Finset.mem_univ γ))
      have h_mem' : ∑ α ∈ Sd, MvPolynomial.C (b α) * (∑ γ, b.repr (d γ) α • f₀ γ).map φ ∈ I₁ := by
        rw [← h_lin_comb]; simpa only [← hd_eq] using h_mem
      have h_zero (α : ιb) (hα : α ∈ Sd) (γ : Fin (σ j)) : b.repr (d γ) α = 0 := by
        have hI := h_decomp_mem _ h_mem' α hα
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K₀ I₀, map_sum] at hI
        simp_rw [map_smul, ← AlgHom.toLinearMap_apply, hf₀_eq] at hI
        exact (Fintype.linearIndependent_iff.1 e₀.linearIndependent) _
          (Subtype.ext (by simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hI)) γ
      rw [hd_eq β, Finset.sum_eq_zero fun α hα ↦ by simp [h_zero α hα β]]
    have hv₁_span : Submodule.span k (Set.range v₁) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨_, g, hg, rfl⟩ _; obtain ⟨S, comp, hg_eq, hcomp_hom, _⟩ := decomp g
      let c (α : ιb) (β : Fin (σ j)) : K₀ := e₀.repr ⟨Ideal.Quotient.mkₐ K₀ I₀ (comp α), Submodule.mem_map_of_mem (hcomp_hom (r ^ j) hg α)⟩ β
      have hc (α : ιb) : comp α - ∑ β, c α β • f₀ β ∈ I₀ := by
        have h0 := congrArg Subtype.val (e₀.sum_repr ⟨Ideal.Quotient.mkₐ K₀ I₀ (comp α), Submodule.mem_map_of_mem (hcomp_hom (r ^ j) hg α)⟩)
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K₀ I₀, map_sub, map_sum]
        simp_rw [map_smul, ← AlgHom.toLinearMap_apply, hf₀_eq]
        exact sub_eq_zero.2 (by simpa only [c, Submodule.coe_sum, SetLike.val_smul, AlgHom.toLinearMap_apply] using h0.symm)
      have h_diff : g - ∑ β, (∑ α ∈ S, c α β • b α) • (f₀ β).map φ ∈ I₁ := by
        have h_sum_eq : g - ∑ β, (∑ α ∈ S, c α β • b α) • (f₀ β).map φ =
            ∑ α ∈ S, MvPolynomial.C (b α) * (comp α - ∑ β, c α β • f₀ β).map φ := by
          conv_lhs => rw [hg_eq]; arg 2; arg 2; ext β; rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
          rw [h_lin_comb, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by simp [map_sub, mul_sub]
        rw [h_sum_eq]; exact Ideal.sum_mem _ fun α _ ↦ Ideal.mul_mem_left _ _ (hI₀_le (Ideal.mem_map_of_mem _ (hc α)))
      have hv_eq : (⟨(Ideal.Quotient.mkₐ k I₁).toLinearMap g, Submodule.mem_map_of_mem hg⟩ : V₁) =
          ∑ β, (∑ α ∈ S, c α β • b α) • v₁ β := by
        ext; simp only [Submodule.coe_sum, SetLike.val_smul, v₁, AlgHom.toLinearMap_apply]
        simp_rw [← map_smul]; rw [← map_sum]; simp only [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq.2 h_diff
      rw [hv_eq]; exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
    simpa [V₁, I₁] using Module.finrank_eq_card_basis (Module.Basis.mk hv₁_indep hv₁_span.ge)
  · obtain ⟨S, comp, hg_eq, hcomp_hom, heval_eq⟩ := decomp g
    have h_iff_I₀ : g ∈ I₁ ↔ ∀ α ∈ S, comp α ∈ I₀ := ⟨fun h ↦ h_decomp_mem comp (hg_eq ▸ h),
      fun h ↦ hg_eq ▸ Ideal.sum_mem _ fun α hα ↦ Ideal.mul_mem_left _ _ (hI₀_le (Ideal.mem_map_of_mem _ (h α hα)))⟩
    rw [h_iff_I₀, show (∀ α ∈ S, comp α ∈ I₀) ↔ ∀ α ∈ S, ∀ a : I, MvPolynomial.eval
      (fun j ↦ (P a).transition (l a) j (CommRingCat.of K₀) t₀) (comp α) = 0 from
      forall₂_congr fun α _ ↦ h_vanish j hj (comp α) (hcomp_hom (r ^ j) hg α)]
    have h_tr (a : I) (j' : J) : (P a).transition (l a) j' (CommRingCat.of k) (specMap φ ≫ t₀) =
        φ ((P a).transition (l a) j' (CommRingCat.of K₀) t₀) :=
      (hP a).isRegularOn_transition (l a) j' (CommRingCat.ofHom φ) t₀ (hl₀ a)
    simp_rw [h_tr, heval_eq]
    exact ⟨fun h a ↦ Finset.sum_eq_zero fun α hα ↦ by simp [h α hα a],
      fun h α hα a ↦ linearIndependent_iff'.1 b.linearIndependent S _ (h a) α hα⟩

theorem mem_openAbelianLocus_of_isCutOutAt_and_peak (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (C : RMLevelClosure P he hn hr (by omega) i ιO)
    {τ₀ : HilbertHalfSpace F} (hτ₀ : IsDenseFamily fun _ : Unit ↦ (C.point τ₀).left)
    {A : Scheme.{0}} [IsReduced A] {z : A ⟶ C.scheme.left} [LocallyOfFinitePresentation z]
    {N : LineBundle A (RMLevelIndex P e (r * r * n))} (h_emb : N.IsProjEmbedding z)
    {x₀ : RMComplexSpace F → (Spec (CommRingCat.of ℂ) ⟶ A)} (hx₀_dense : IsDenseFamily x₀)
    (h_over : ∀ v : RMComplexSpace F, x₀ v ≫ z = (C.point τ₀).left)
    (h_coords : ∀ v : RMComplexSpace F,
      N.IsHomogeneousCoords (x₀ v) (fun s ↦ rmLevelThetaCoord P e n r τ₀ s v))
    {k : Type} [Field k] [IsAlgClosed k] {t : Spec (CommRingCat.of k) ⟶ C.scheme.left}
    {Z : Set (RMLevelIndex P e (r * r * n) → k)}
    (hZ : IsCutOutAt r i (rmThetaRank P e n r) (levelCoordBundle C) t Z)
    (hpeak : t (IsLocalRing.closedPoint k) ∈
      peakChartsOpen (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
        (levelCoordBundle C)) :
    haveI : IsProper z := h_emb.isProper
    t (IsLocalRing.closedPoint k) ∈
      openAbelianLocus C (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
        (smoothFiberOpen z) := by
  have : IsProper z := h_emb.isProper
  refine ⟨hpeak, (mem_smoothFiberOpen_iff z _).2 ?_⟩
  let p : C.scheme.left := t (IsLocalRing.closedPoint k)
  refine mem_smoothLocus_of_smooth_pullback_stalk z p ?_
  have : IsReduced C.scheme.left := C.isSeparatingFamily.1
  have : IsLocallyNoetherian C.scheme.left := (rmLevelClosure_proper_and_noetherian P he hn hr (by omega) i ιO C).2
  obtain ⟨ψ, hψ, -, hSp_red, hSp_noeth, hψ_dense⟩ := exists_unique_stalk_lift_of_single_dense hτ₀ p
  have : IsReduced (Spec (C.scheme.left.presheaf.stalk p)) := hSp_red
  have : IsLocallyNoetherian (Spec (C.scheme.left.presheaf.stalk p)) := hSp_noeth
  let s : Spec (C.scheme.left.presheaf.stalk p) ⟶ C.scheme.left := C.scheme.left.fromSpecStalk p
  let A_p : Over (Spec (C.scheme.left.presheaf.stalk p)) := Over.mk (pullback.snd z s)
  let e_p : Unit → RMComplexSpace F → (Over.mk (Spec.map ψ) ⟶ A_p) :=
    fun _ v ↦ Over.homMk (pullback.lift (x₀ v) (Spec.map ψ) ((h_over v).trans hψ.symm)) (pullback.lift_snd _ _ _)
  have h_fib := rmIsCutOutAt_range_levelTheta P he hn hr τ₀ (by omega) i (N := levelCoordBundle C)
    (isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega) i ιO C τ₀)
  obtain ⟨hN_p, h_flat, he_coords, he_fibre, h_reduced, he_sep⟩ :=
    isFlatClosure_pullback_stalk_of_isCutOutAt hτ₀ (isLinearSystem_rmLevelCoordBundle P he hn hr (by omega) i ιO C)
      (by omega) h_deg h_fib h_emb hx₀_dense h_over h_coords hZ hψ
  have : Flat A_p.hom := h_flat; have : IsProper A_p.hom := hN_p.isProper; have : IsReduced A_p.left := he_sep.1
  have he_pairs : IsSeparatingFamily fun q : (Unit × RMComplexSpace F) × RMComplexSpace F ↦
      (CartesianMonoidalCategory.lift (e_p q.1.1 q.2) (e_p q.1.1 q.1.2)).left :=
    he_sep.prod (y := fun q : Unit × RMComplexSpace F ↦ e_p q.1 q.2) (e := fun q ↦ e_p q.1)
      hψ_dense he_sep.1 fun q ↦ (he_fibre q.1).right
  let ι := rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))
  let c_p (ω : RMLevelIndex P e (r ^ i * (r * r * n))) := (levelCoordBundle C ω).pull s
  have hc_p (ω) : (c_p ω).IsLinearSystem := (isLinearSystem_rmLevelCoordBundle P he hn hr (by omega) i ιO C ω).pull s
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero _ hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  obtain ⟨ι_hom, hι_eq, -⟩ := exists_addMonoidHom_rmLevelIndexMap P e (Nat.dvd_mul_left _ _) hM0
  have hι0 : ι 0 = 0 := by dsimp [ι]; rw [← hι_eq, map_zero]
  have hx0 (u : Unit) : (c_p (ι 0)).IsHomogeneousCoords (Spec.map ψ) (fun w ↦ rmLevelThetaCoord P e n r τ₀ w 0) := by
    rw [IsHomogeneousCoords.pull_iff, hψ, hι0]
    simpa [rmLevelLift_zero] using isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega) i ιO C τ₀ 0
  have hη_sep : IsSeparatingFamily fun _ : Unit ↦ (CartesianMonoidalCategory.toUnit (Over.mk (Spec.map ψ))).left :=
    ⟨hSp_red, hψ_dense⟩
  obtain ⟨o, ho, -⟩ := hη_sep.exists_map_of_coords (hc_p 0) hN_p
    (fun _ ↦ by simpa [ι, hι0] using hx0 ()) (fun _ ↦ he_coords () 0)
  have hT_p : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : C.scheme.left.presheaf.stalk p) := by simpa using hT.map (Spec.preimage (s ≫ C.scheme.hom)).hom
  have h_index (t' : Spec (C.scheme.left.presheaf.stalk p)) (s' : RMLevelIndex P e (r * r * n)) :
      ∃ o' : RMLevelIndex P e (r * r * n), RMIsNonvanishingIndex ι c_p t' o' ∧
        RMIsNonvanishingIndex ι c_p t' (-o') ∧ RMIsNonvanishingIndex ι c_p t' (s' - o') := by
    obtain ⟨o', ho'⟩ := (mem_peakChartsOpen_iff ι (levelCoordBundle C) p).1 hpeak s'
    have hspec : s t' ⤳ p := by
      simpa [s, Scheme.fromSpecStalk_closedPoint] using
        ((PrimeSpectrum.le_iff_specializes t' (IsLocalRing.closedPoint (C.scheme.left.presheaf.stalk p))).mp
          (IsLocalRing.le_maximalIdeal t'.isPrime.ne_top)).map s.continuous
    refine ⟨o', fun l k h ↦ hspec.mem_open (LineBundle.opens ..).isOpen (ho' l k (Or.inl h)),
      fun l k h ↦ hspec.mem_open (LineBundle.opens ..).isOpen (ho' l k (Or.inr (Or.inl h))),
      fun l k h ↦ hspec.mem_open (LineBundle.opens ..).isOpen (ho' l k (Or.inr (Or.inr h)))⟩
  obtain ⟨⟨add, h_add⟩, h_act⟩ := exists_rm_add_and_intAction P he hn hr hr3 hpad
    (𝟙 (Spec (C.scheme.left.presheaf.stalk p))) hT_p hc_p hx0 h_index hN_p he_coords he_pairs ho
  choose f hf using h_act
  obtain ⟨hAb, -, -, -, -⟩ := New.exists_isAbelianScheme id hψ_dense (fun _ ↦ he_fibre ()) he_sep h_reduced
    (F := fun _ ↦ rmIntActionHom) (fun d _ w ↦ hf d () w) add o h_add ho
  exact hAb.toSmooth

theorem rmLevelComplexPoint_mem_openAbelianLocus (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (C : RMLevelClosure P he hn hr (by omega) i ιO)
    {τ₀ : HilbertHalfSpace F} (hτ₀ : IsDenseFamily fun _ : Unit ↦ (C.point τ₀).left)
    {A : Scheme.{0}} [IsReduced A] {z : A ⟶ C.scheme.left} [LocallyOfFinitePresentation z]
    {N : LineBundle A (RMLevelIndex P e (r * r * n))} (h_emb : N.IsProjEmbedding z)
    {x₀ : RMComplexSpace F → (Spec (CommRingCat.of ℂ) ⟶ A)} (hx₀_dense : IsDenseFamily x₀)
    (h_over : ∀ v : RMComplexSpace F, x₀ v ≫ z = (C.point τ₀).left)
    (h_coords : ∀ v : RMComplexSpace F,
      N.IsHomogeneousCoords (x₀ v) (fun s ↦ rmLevelThetaCoord P e n r τ₀ s v))
    (τ : HilbertHalfSpace F) :
    haveI : IsProper z := h_emb.isProper
    (C.point τ).left (IsLocalRing.closedPoint ℂ) ∈
      openAbelianLocus C (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
        (smoothFiberOpen z) := by
  have hZ := rmIsCutOutAt_range_levelTheta P he hn hr τ (by omega) i (N := levelCoordBundle C)
    (isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega) i ιO C τ)
  refine mem_openAbelianLocus_of_isCutOutAt_and_peak P he hn hr hr3 hpad i h_deg ιO hT C hτ₀
    h_emb hx₀_dense h_over h_coords hZ ?_
  rw [mem_peakChartsOpen_iff]; intro s
  have hval_one : ∀ x : ℂ, x ≠ 0 → (1 : Valuation ℂ NNReal) x = 1 := fun x hx ↦
    le_antisymm (Valuation.one_apply_le_one x) ((by simp [hx] : (1 : NNReal) = (1 : Valuation ℂ NNReal) (x * x⁻¹)).trans_le
      ((map_mul _ _ _).trans_le ((mul_le_mul_of_nonneg_left (Valuation.one_apply_le_one _) zero_le).trans_eq (mul_one _))))
  obtain ⟨o, ho⟩ := exists_forall_valuation_rmLevelThetaCoord_zero_le P he hn hr τ hr3
    (rmHasGoodReduction_one P he hn hr τ (by omega)) (hval_one _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')) s
  refine ⟨o, fun l k hk ↦ landsIn_iff_mem.1 ?_⟩
  let ω := rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) l
  refine ((isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega) i ιO C τ ω k).1).mpr (Ne.isUnit ?_)
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero _ hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_law := valuation_rmLevelThetaCoord_levelLift P he hn hr τ (1 : Valuation ℂ NNReal) (dvd_mul_left _ _) hM0 l k
  obtain ⟨t₀, ht₀⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ (by omega) 0
  have h1 : (1 : Valuation ℂ NNReal) (rmLevelThetaCoord P e n r τ (l + k) 0) = 1 := le_antisymm (Valuation.one_apply_le_one _)
    ((hval_one _ ht₀).symm.trans_le (ho (l + k) (by simpa [List.mem_cons, List.mem_singleton] using hk) t₀))
  have h2 : (1 : Valuation ℂ NNReal) (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω) / 2))) = 1 := hval_one _ (Complex.exp_ne_zero _)
  rw [h1, h2, one_mul] at h_law; simpa using h_law

theorem rmGoodReductionArc_landsIn_openAbelianLocus (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (C : RMLevelClosure P he hn hr (by omega) i ιO)
    {τ₀ : HilbertHalfSpace F} (hτ₀ : IsDenseFamily fun _ : Unit ↦ (C.point τ₀).left)
    {A : Scheme.{0}} [IsReduced A] {z : A ⟶ C.scheme.left} [LocallyOfFinitePresentation z]
    {N : LineBundle A (RMLevelIndex P e (r * r * n))} (h_emb : N.IsProjEmbedding z)
    {x₀ : RMComplexSpace F → (Spec (CommRingCat.of ℂ) ⟶ A)} (hx₀_dense : IsDenseFamily x₀)
    (h_over : ∀ v : RMComplexSpace F, x₀ v ≫ z = (C.point τ₀).left)
    (h_coords : ∀ v : RMComplexSpace F,
      N.IsHomogeneousCoords (x₀ v) (fun s ↦ rmLevelThetaCoord P e n r τ₀ s v))
    (τ : HilbertHalfSpace F) {v : Valuation ℂ NNReal}
    (G : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) v r)
    (hvT : v (Nat.card (RMLevelIndex P e (r * r * n))) = 1)
    {α : Spec (CommRingCat.of v.valuationSubring) ⟶ C.scheme.left}
    (hα : specMap v.valuationSubring.subtype ≫ α = (C.point τ).left) :
    haveI : IsProper z := h_emb.isProper
    LandsIn α (openAbelianLocus C (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
      (smoothFiberOpen z)) := by
  have hx (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
      (levelCoordBundle C ω).IsHomogeneousCoords (specMap v.valuationSubring.subtype ≫ α)
        (fun s ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
    rw [hα]; exact isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega) i ιO C τ ω
  obtain ⟨⟨Z₀, hZ₀⟩, h_peak_arc⟩ := exists_rmIsCutOutAt_and_peak_of_hasGoodReduction P he hn hr τ hr3 i
    G hvT (fun ω ↦ isLinearSystem_rmLevelCoordBundle P he hn hr (by omega) i ιO C ω) hx
  let K₀ := IsLocalRing.ResidueField v.valuationSubring; let k := AlgebraicClosure K₀
  let φ : K₀ →+* k := algebraMap K₀ k
  let t₀ : Spec (CommRingCat.of K₀) ⟶ C.scheme.left := specMap (IsLocalRing.residue v.valuationSubring) ≫ α
  have hZ := isCutOutAt_comp_specMap φ (isLinearSystem_rmLevelCoordBundle P he hn hr (by omega) i ιO C) hZ₀
  have hcp : (specMap (IsLocalRing.residue v.valuationSubring)) (IsLocalRing.closedPoint K₀) = IsLocalRing.closedPoint v.valuationSubring :=
    IsLocalRing.comap_closedPoint (IsLocalRing.residue v.valuationSubring)
  have hpt : (specMap φ ≫ t₀) (IsLocalRing.closedPoint k) = α (IsLocalRing.closedPoint v.valuationSubring) := by
    change t₀ ((specMap φ) (IsLocalRing.closedPoint k)) = _
    rw [Subsingleton.elim ((specMap φ) (IsLocalRing.closedPoint k)) (IsLocalRing.closedPoint K₀)]; exact congrArg α hcp
  have hpeak : (specMap φ ≫ t₀) (IsLocalRing.closedPoint k) ∈
      peakChartsOpen (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))) (levelCoordBundle C) := by
    rw [mem_peakChartsOpen_iff]; intro s; obtain ⟨o, ho⟩ := h_peak_arc s
    refine ⟨o, fun l k' hk' ↦ ?_⟩
    have hm := landsIn_iff_mem.1 (ho l k' hk')
    change α ((specMap (IsLocalRing.residue v.valuationSubring)) (IsLocalRing.closedPoint K₀)) ∈ _ at hm
    rwa [hcp, ← hpt] at hm
  have hmem := mem_openAbelianLocus_of_isCutOutAt_and_peak P he hn hr hr3 hpad i h_deg ιO hT C hτ₀
    h_emb hx₀_dense h_over h_coords hZ hpeak
  rw [hpt] at hmem; exact landsIn_iff_mem.2 hmem

end Lib.HilbertModularForms.Geometry.Engine
