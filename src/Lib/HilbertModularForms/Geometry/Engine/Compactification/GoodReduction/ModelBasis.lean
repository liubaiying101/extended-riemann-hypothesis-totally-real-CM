module

public import Lib.AlgebraicGeometry.AbelianScheme.SpecialFiberReduction
public import Lib.General.Geometry.DenseComplexPoints
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import Lib.AlgebraicGeometry.AbelianScheme.PicardLift
import Lib.AlgebraicGeometry.AbelianScheme.TorsionReduction
import Lib.General.Geometry.SerreTheorem
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Integral Unimodular Basis for Tensor Powers on DVR Abelian Models

Provides the base-change linear-independence and DVR basis-reduction helpers for `ModelMetric`:
1. `linearIndependent_pullSections`: flat field base change preserves `H⁰` linear independence.
2. `exists_linearEquiv_of_picClass_eq`: Picard-class equality induces an `H⁰` isomorphism.
3. `exists_unimodular_basis_pow`: given `ℂ`-linearly independent sections `F₀ : Fin d → (ℒ.pow a).H0 V'`,
   iteratively divides out uniformizer relations on the special fiber until obtaining `F'` whose
   reductions are `ResidueField V'`-linearly independent and whose evaluation matrix at `d`
   valuation-ring points has nonzero determinant.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  IsLocalRing NumberField Over TauCeti.AlgebraicGeometry TopologicalSpace
open Lib.AlgebraicGeometry.AbelianScheme Lib.HilbertModularForms
  New New.LineBundle New.Variety
open scoped nonZeroDivisors NumberField NNReal TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Pullback of global sections along a flat base change between fields preserves linear
independence. -/
theorem linearIndependent_pullSections {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {X_K : Over (Spec (.of K))} [IsIntegral X_K.left] [IsProper X_K.hom]
    {X_L : Over (Spec (.of L))} {p : X_L.left ⟶ X_K.left}
    (h_pb : IsPullback p X_L.hom X_K.hom (Spec.map (CommRingCat.ofHom φ)))
    {κ α : Type} {M_K : LineBundle X_K.left κ} {M_L : LineBundle X_L.left κ}
    (e : M_L = M_K.pull p) {s : α → M_K.H0 K} (hs : LinearIndependent K s) :
    LinearIndependent L (fun i ↦ pullSections φ h_pb.w e (s i)) := by
  classical
  subst e
  let η : X_K.left := genericPoint X_K.left
  let R_η := X_K.left.residueField η
  let ζ : Spec (.of R_η) ⟶ X_K.left := X_K.left.fromSpecResidueField η
  have hdom : IsDominant ζ := ⟨by
    rw [DenseRange, dense_iff_closure_eq, Scheme.range_fromSpecResidueField]
    exact genericPoint_closure X_K.left⟩
  have : IsSchemeTheoreticallyDominant ζ := .of_isDominant ζ
  have : QuasiCompact (ζ ≫ X_K.hom) := inferInstance
  have : QuasiCompact ζ := QuasiCompact.of_comp ζ X_K.hom
  obtain ⟨i, hi⟩ := M_K.exists_landsIn ζ
  let : Algebra K R_η := (Spec.preimage (ζ ≫ X_K.hom)).hom.toAlgebra
  let : Algebra K L := φ.toAlgebra
  let B := L ⊗[K] R_η
  let incL : L →+* B := (Algebra.TensorProduct.includeLeft (R := K) (S := L) (A := L) (B := R_η)).toRingHom
  let incR : R_η →+* B := (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R_η)).toRingHom
  have hcomp_base : (Spec.map (CommRingCat.ofHom incR) ≫ ζ) ≫ X_K.hom =
      Spec.map (CommRingCat.ofHom incL) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [Category.assoc, ← Spec.map_preimage (ζ ≫ X_K.hom), ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2; ext k
    change (1 : L) ⊗ₜ[K] (algebraMap K R_η k) = (φ k) ⊗ₜ[K] (1 : R_η)
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  let ξ : Spec (.of B) ⟶ X_L.left :=
    h_pb.lift (Spec.map (CommRingCat.ofHom incR) ≫ ζ) (Spec.map (CommRingCat.ofHom incL)) hcomp_base
  have hξ_p : ξ ≫ p = Spec.map (CommRingCat.ofHom incR) ≫ ζ := h_pb.lift_fst _ _ _
  have hξ_hom : ξ ≫ X_L.hom = Spec.map (CommRingCat.ofHom incL) := h_pb.lift_snd _ _ _
  let ev : M_K.H0 K →ₗ[K] R_η :=
    { toFun := fun u ↦ u.val i (.of R_η) ζ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by rw [H0_smul, Algebra.smul_def]; rfl }
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero _).2
    (eq_zero_of_apply_eq_zero_of_dominant ζ hi)
  have hev_pull (u : M_K.H0 K) :
      (pullSections φ h_pb.w rfl u).val i (.of B) ξ = (1 : L) ⊗ₜ[K] ev u := by
    rw [pullSections_apply_coe]
    change u.val i (.of B) (ξ ≫ p) = incR (ev u)
    rw [hξ_p, (H0.isSection_val u).1 i (CommRingCat.ofHom incR) ζ hi]; rfl
  have hev_smul (c : L) (t : (M_K.pull p).H0 L) :
      (c • t).val i (.of B) ξ = incL c * t.val i (.of B) ξ := by
    rw [H0_smul, hξ_hom, Spec.preimage_map]; rfl
  rw [linearIndependent_iff']
  intro t c hc k₀ hk₀
  have hsum : ∑ k ∈ t, c k ⊗ₜ[K] ev (s k) = 0 := by
    let evL : (M_K.pull p).H0 L →+ B :=
      { toFun := fun g ↦ g.val i (.of B) ξ
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have h0 := congrArg evL hc
    rw [map_sum, map_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (c k) ⊗ₜ[K] ev (s k) = (c k • (pullSections φ h_pb.w rfl) (s k)).val i (.of B) ξ
    rw [hev_smul, hev_pull]
    symm
    change (c k ⊗ₜ[K] (1 : R_η)) * ((1 : L) ⊗ₜ[K] ev (s k)) = c k ⊗ₜ[K] ev (s k)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hli_ev : LinearIndependent K (fun k : t ↦ ev (s k)) :=
    (hs.map' ev (LinearMap.ker_eq_bot.mpr hev_inj)).comp Subtype.val Subtype.coe_injective
  let b_ext := Module.Basis.extend hli_ev.linearIndepOn_id
  let idx (k : α) (hk : k ∈ t) : hli_ev.linearIndepOn_id.extend (Set.subset_univ _) :=
    ⟨ev (s k), Module.Basis.subset_extend hli_ev.linearIndepOn_id ⟨⟨k, hk⟩, rfl⟩⟩
  let coord : R_η →ₗ[K] K := b_ext.coord (idx k₀ hk₀)
  have h_proj := congrArg (fun z : B ↦ (TensorProduct.rid K L) (LinearMap.lTensor L coord z)) hsum
  rw [map_zero, map_sum, map_sum] at h_proj
  have h_term (k : α) (hk : k ∈ t) :
      TensorProduct.rid K L (LinearMap.lTensor L coord (c k ⊗ₜ[K] ev (s k))) =
        if k = k₀ then c k else 0 := by
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    have h_ev_b : ev (s k) = b_ext (idx k hk) :=
      (Module.Basis.extend_apply_self hli_ev.linearIndepOn_id (idx k hk)).symm
    split_ifs with hkk
    · subst hkk
      have h1 : coord (ev (s k)) = 1 := by
        rw [h_ev_b]; dsimp only [coord]
        rw [show idx k hk = idx k hk₀ from rfl, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same]
      rw [h1, Algebra.smul_def, map_one, one_mul]
    · have h0 : coord (ev (s k)) = 0 := by
        have hne : idx k hk ≠ idx k₀ hk₀ := fun heq ↦
          hkk (hs.injective (hev_inj (congrArg Subtype.val heq)))
        rw [h_ev_b]; dsimp only [coord]
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
      rw [h0, zero_smul]
  rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq'] at h_proj
  simp only [hk₀, ↓reduceIte] at h_proj
  exact h_proj

/-- Equality of Picard classes over a field induces a linear equivalence on global sections that
lifts the identity. -/
theorem exists_linearEquiv_of_picClass_eq {K : Type} [Field K]
    (A : Over (Spec (.of K))) [IsProper A.hom] {α κ : Type}
    (M : LineBundle A.left α) (N : LineBundle A.left κ)
    [Module.Finite K (N.H0 K)] (h_cls : M.picClass = N.picClass) :
    ∃ (e : M.H0 K ≃ₗ[K] N.H0 K), IsSectionLift N M (𝟙 A.left) e := by
  have h1 : N.picClass = M.picClass.pull (𝟙 A : A ⟶ A).left := by simpa using h_cls.symm
  have h2 : M.picClass = N.picClass.pull (𝟙 A : A ⟶ A).left := by simpa using h_cls
  obtain ⟨Φ, hΦ⟩ := exists_isSectionLift (𝟙 A) h1
  obtain ⟨Ψ, hΨ⟩ := exists_isSectionLift (𝟙 A) h2
  have h_surj : Function.Surjective (Φ ∘ₗ Ψ) :=
    LinearMap.surjective_of_injective (hΦ.injective.comp hΨ.injective)
  exact ⟨LinearEquiv.ofBijective Φ ⟨hΦ.injective, fun y ↦
    let ⟨x, hx⟩ := h_surj y; ⟨Ψ x, hx⟩⟩, hΦ⟩

private lemma exists_finite_affine_cover_le {X : Scheme.{0}} [CompactSpace X] {κ : Type}
    (ℳ : LineBundle X κ) :
    ∃ (N : ℕ) (V : Fin N → X.Opens) (_ : IsOpenCover V)
      (_ : ∀ α, IsAffineOpen (V α)) (chart : Fin N → κ), ∀ α, V α ≤ ℳ.opens (chart α) := by
  have h_pt : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ IsAffineOpen W ∧ ∃ j : κ, W ≤ ℳ.opens j := by
    intro x
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (ℳ.cover ▸ Opens.mem_top x)
    obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hWj⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hj (ℳ.opens j).isOpen
    exact ⟨W, hxW, hW_aff, j, hWj⟩
  choose W_pt hx_pt hW_aff chart_pt hW_le using h_pt
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ (W_pt x : Set X)) (fun x ↦ (W_pt x).isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx_pt x⟩
  let eqv : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  exact ⟨s.card, fun α ↦ W_pt (eqv α).1, eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨eqv.symm ⟨y, hy⟩, by simpa using hxy⟩,
    fun α ↦ hW_aff (eqv α).1, fun α ↦ chart_pt (eqv α).1, fun α ↦ hW_le (eqv α).1⟩

open scoped CategoryTheory.MonObj in
/-- Given a `ℂ`-linearly independent `d`-tuple of sections on `𝒜 / Spec V'` extending to `A_ℂ`,
produce `F' : Fin d → (ℒ.pow a).H0 V'` whose special-fiber reductions are `ResidueField V'`-linearly
independent and whose evaluation matrix at `d` valuation-ring points has nonzero determinant. -/
theorem exists_unimodular_basis_pow
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (𝒜 : AbelianScheme (Spec (.of V'))) {m_cov a : ℕ}
    (ℒ : New.LineBundle 𝒜.toScheme (Fin m_cov))
    (v : Valuation ℂ NNReal) (ψ' : V' →+* v.valuationSubring) [IsLocalHom ψ']
    (ι' : E' →+* ℂ) (hψ'_eq : ∀ x, (ψ' x : ℂ) = ι' (algebraMap V' E' x))
    {A_ℂ : Over (Spec (.of ℂ))} {p_ℂ : A_ℂ.left ⟶ 𝒜.toScheme}
    (hp_ℂ : p_ℂ ≫ 𝒜.toOver.hom = A_ℂ.hom ≫ Spec.map (CommRingCat.ofHom (v.valuationSubring.subtype.comp ψ')))
    {Z : Type} {pt_ℂ : Z → (Spec (.of ℂ) ⟶ A_ℂ.left)}
    (h_pt_w : ∀ z, pt_ℂ z ≫ A_ℂ.hom = 𝟙 (Spec (.of ℂ))) (h_sep : IsSeparatingFamily pt_ℂ)
    {d : ℕ} (F₀ : Fin d → (ℒ.pow a).H0 V')
    (hF₀_li : LinearIndependent ℂ (fun i ↦ pullSections (v.valuationSubring.subtype.comp ψ') hp_ℂ rfl (F₀ i))) :
    ∃ (F' : Fin d → (ℒ.pow a).H0 V')
      (j_pt : Fin d → Fin m_cov)
      (P_pt : Fin d → (Over.mk (Spec.map (CommRingCat.ofHom ψ')) ⟶ 𝒜.toOver)),
      (∀ l, New.LandsIn (P_pt l).left (ℒ.opens (j_pt l))) ∧
      Matrix.det (fun i l ↦ (F' i).val (fun _ ↦ j_pt l) (.of v.valuationSubring) (P_pt l).left) ≠ 0 ∧
      LinearIndependent (ResidueField V') (fun i ↦ pullSpecial 𝒜.toOver (ℒ.pow a) (F' i)) := by
  let R_v := v.valuationSubring
  let : GrpObj 𝒜.toOver := 𝒜.grpObj
  let s_pt (j : Fin m_cov) (P : Over.mk (Spec.map (CommRingCat.ofHom ψ')) ⟶ 𝒜.toOver) : Prop :=
    New.LandsIn P.left (ℒ.opens j)
  let vec (P : Σ j, { Q : Over.mk (Spec.map (CommRingCat.ofHom ψ')) ⟶ 𝒜.toOver // s_pt j Q }) :
      Fin d → ℂ := fun i ↦ ((F₀ i).val (fun _ ↦ P.1) (.of R_v) P.2.1.left : ℂ)
  have h_lands_pow (j : Fin m_cov) {S : Scheme.{0}} {t : S ⟶ 𝒜.toScheme}
      (ht : New.LandsIn t (ℒ.opens j)) : New.LandsIn t ((ℒ.pow a).opens fun _ ↦ j) :=
    (landsIn_iInf t).2 fun _ ↦ ht
  have h_span : Submodule.span ℂ (Set.range vec) = ⊤ := by
    rw [Submodule.eq_top_iff']; by_contra h_ne
    have hlt : Submodule.span ℂ (Set.range vec) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ h_ne (fun x ↦ htop ▸ Submodule.mem_top)
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := (Submodule.span ℂ (Set.range vec)).exists_le_ker_of_lt_top hlt
    let c : Fin d → ℂ := fun i ↦ φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := fun hc0 ↦ hφ_ne <| LinearMap.ext fun x ↦ by
      rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℂ) by ext k; by_cases hk : k = i <;> simp [hk],
        map_smul, show φ (Pi.single i 1) = c i from rfl, hc0, Pi.zero_apply, smul_zero]
    let S_ℂ : ((ℒ.pow a).pull p_ℂ).H0 ℂ :=
      ∑ i : Fin d, c i • pullSections (R_v.subtype.comp ψ') hp_ℂ rfl (F₀ i)
    have hS0 : S_ℂ = 0 := H0_ext fun {idx} h₁ h₂ ↦ h_sep.pointFn_ext h₁ h₂ fun z hz ↦ by
      let P_ℂ : Over.mk (Spec.map (CommRingCat.ofHom (R_v.subtype.comp ψ'))) ⟶ 𝒜.toOver :=
        Over.homMk (pt_ℂ z ≫ p_ℂ) (by
          change (pt_ℂ z ≫ p_ℂ) ≫ 𝒜.toOver.hom = _
          rw [Category.assoc, hp_ℂ, ← Category.assoc, h_pt_w z, Category.id_comp]; rfl)
      let P_tilde := extendValEquiv 𝒜 R_v ψ' P_ℂ
      obtain ⟨j_z, hj_z⟩ := ℒ.exists_landsIn P_tilde.left
      have h_res_pt : specMap R_v.subtype ≫ P_tilde.left = pt_ℂ z ≫ p_ℂ :=
        congrArg Over.Hom.left ((extendValEquiv 𝒜 R_v ψ').symm_apply_apply P_ℂ)
      have hj_ℂ : New.LandsIn (pt_ℂ z) (((ℒ.pow a).pull p_ℂ).opens fun _ ↦ j_z) := by
        change New.LandsIn (pt_ℂ z ≫ p_ℂ) ((ℒ.pow a).opens fun _ ↦ j_z)
        rw [← h_res_pt]; exact (h_lands_pow j_z hj_z).comp _
      have hval_jz : S_ℂ.val (fun _ ↦ j_z) (.of ℂ) (pt_ℂ z) = 0 := by
        have hker := hφ_ker (Submodule.subset_span ⟨⟨j_z, ⟨P_tilde, hj_z⟩⟩, rfl⟩)
        rw [LinearMap.mem_ker] at hker
        have h_phi_eq : φ (vec ⟨j_z, ⟨P_tilde, hj_z⟩⟩) =
            ∑ i : Fin d, c i * ((F₀ i).val (fun _ ↦ j_z) (.of R_v) P_tilde.left : ℂ) := by
          conv_lhs => rw [← Finset.univ_sum_single (vec ⟨j_z, ⟨P_tilde, hj_z⟩⟩), map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show Pi.single i (vec ⟨j_z, ⟨P_tilde, hj_z⟩⟩ i) =
              (vec ⟨j_z, ⟨P_tilde, hj_z⟩⟩ i) • Pi.single i (1 : ℂ) by
              ext k; by_cases hk : k = i <;> simp [hk],
            map_smul, smul_eq_mul, mul_comm]
        have h_eval (i : Fin d) :
            (pullSections (R_v.subtype.comp ψ') hp_ℂ rfl (F₀ i)).val (fun _ ↦ j_z) (.of ℂ) (pt_ℂ z) =
              ((F₀ i).val (fun _ ↦ j_z) (.of R_v) P_tilde.left : ℂ) := by
          rw [pullSections_apply_coe]; change (F₀ i).val (fun _ ↦ j_z) (.of ℂ) (pt_ℂ z ≫ p_ℂ) = _
          rw [← h_res_pt]
          exact (H0.isSection_val (F₀ i)).1 (fun _ ↦ j_z) (CommRingCat.ofHom R_v.subtype)
            P_tilde.left (h_lands_pow j_z hj_z)
        have h_smul_pt (i : Fin d) :
            (c i • pullSections (R_v.subtype.comp ψ') hp_ℂ rfl (F₀ i)).val (fun _ ↦ j_z) (.of ℂ) (pt_ℂ z) =
              c i * ((F₀ i).val (fun _ ↦ j_z) (.of R_v) P_tilde.left : ℂ) := by
          rw [H0_smul, h_pt_w z, Spec.preimage_id, h_eval]; rfl
        let ev_jz : ((ℒ.pow a).pull p_ℂ).H0 ℂ →+ ℂ :=
          { toFun := fun g ↦ g.val (fun _ ↦ j_z) (.of ℂ) (pt_ℂ z)
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        change ev_jz S_ℂ = 0
        dsimp only [S_ℂ]
        rw [map_sum]
        change ∑ i : Fin d, (c i • pullSections (R_v.subtype.comp ψ') hp_ℂ rfl (F₀ i)).val
          (fun _ ↦ j_z) (.of ℂ) (pt_ℂ z) = 0
        rw [Finset.sum_congr rfl fun i _ ↦ h_smul_pt i, ← h_phi_eq]; exact hker
      rw [(H0.isSection_val S_ℂ).2 idx (fun _ ↦ j_z) (.of ℂ) (pt_ℂ z) hz hj_ℂ, hval_jz, mul_zero]; rfl
    have hc0 := linearIndependent_iff'.mp hF₀_li Finset.univ c (by simpa [S_ℂ] using hS0)
    exact hc_ne (funext fun i ↦ hc0 i (Finset.mem_univ i))
  let hli0 : LinearIndepOn ℂ id (∅ : Set (Fin d → ℂ)) := linearIndepOn_empty ℂ id
  let b_mat := Module.Basis.extendLe hli0 (Set.empty_subset (Set.range vec)) h_span.ge
  have hcard_eq : Fintype.card (hli0.extend (Set.empty_subset (Set.range vec))) = d := by
    have : Module.Finite ℂ (Fin d → ℂ) := inferInstance
    rw [← Module.finrank_eq_card_basis b_mat, Module.finrank_fin_fun]
  let eqv := (Fintype.equivFinOfCardEq hcard_eq).symm
  let b_fin : Module.Basis (Fin d) ℂ (Fin d → ℂ) := b_mat.reindex eqv.symm
  have hmem_vec (l : Fin d) : b_fin l ∈ Set.range vec := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.extendLe_apply_self]
    exact hli0.extend_subset (Set.empty_subset (Set.range vec)) (eqv l).2
  let pick (l : Fin d) := (hmem_vec l).choose
  have hpick (l : Fin d) : vec (pick l) = b_fin l := (hmem_vec l).choose_spec
  let j_pt (l : Fin d) : Fin m_cov := (pick l).1
  let P_pt (l : Fin d) : Over.mk (Spec.map (CommRingCat.ofHom ψ')) ⟶ 𝒜.toOver := (pick l).2.1
  have hP_pt (l : Fin d) : New.LandsIn (P_pt l).left (ℒ.opens (j_pt l)) := (pick l).2.2
  have hdet0 : Matrix.det (fun i l ↦ (F₀ i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left) ≠ 0 := by
    intro h0
    have h0_ℂ : (Matrix.of fun i l ↦
        ((F₀ i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left : ℂ)).det = 0 := by
      change (Matrix.map (Matrix.of fun i l ↦ (F₀ i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left)
        R_v.subtype).det = 0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
        show (Matrix.of fun i l ↦ (F₀ i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left).det = 0 from h0,
        map_zero]
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0_ℂ
    have hcomb : ∑ l : Fin d, c l • b_fin l = 0 := by
      ext i
      have h_rw (l : Fin d) : b_fin l i = ((F₀ i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left : ℂ) :=
        congrFun (hpick l).symm i
      rw [Finset.sum_apply]
      change ∑ l : Fin d, c l * b_fin l i = 0
      simp only [h_rw]
      have hc0i := congrFun hc0 i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply] at hc0i
      rw [← hc0i]
      refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    exact hc_ne (funext fun l ↦ (linearIndependent_iff'.mp b_fin.linearIndependent) Finset.univ c
      hcomb l (Finset.mem_univ l))
  have : CompactSpace 𝒜.toScheme := QuasiCompact.compactSpace_of_compactSpace 𝒜.toOver.hom
  have := abelianScheme_isIntegral_specialFiber 𝒜
  obtain ⟨N_cov, V_cov, hV_cov, hV_aff, chart, h_le⟩ := exists_finite_affine_cover_le (ℒ.pow a)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V'
  have hϖ_nz : (ψ' ϖ : ℂ) ≠ 0 := by
    rw [hψ'_eq]
    exact (map_ne_zero ι').mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero))
  have hq_lt : v (ψ' ϖ : ℂ) < 1 := by
    refine lt_of_le_of_ne (ψ' ϖ).2 fun heq ↦ hϖ.not_isUnit (isUnit_of_map_unit ψ' ϖ ?_)
    have hinv_mem : (ψ' ϖ : ℂ)⁻¹ ∈ R_v := by
      change v (ψ' ϖ : ℂ)⁻¹ ≤ 1; rw [map_inv₀, heq, inv_one]
    exact IsUnit.of_mul_eq_one ⟨(ψ' ϖ : ℂ)⁻¹, hinv_mem⟩ (Subtype.ext (mul_inv_cancel₀ hϖ_nz))
  have h_ind : ∀ (n : ℕ) (F : Fin d → (ℒ.pow a).H0 V'),
      v (ψ' ϖ : ℂ) ^ n <
        v ((Matrix.det (fun i l ↦ (F i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left) : R_v) : ℂ) →
      ∃ F' : Fin d → (ℒ.pow a).H0 V',
        Matrix.det (fun i l ↦ (F' i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left) ≠ 0 ∧
        LinearIndependent (ResidueField V') (fun i ↦ pullSpecial 𝒜.toOver (ℒ.pow a) (F' i)) := by
    intro n; induction n with
    | zero =>
      intro F hF; exfalso
      have hle : v ((Matrix.det (fun i l ↦ (F i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left) : R_v) : ℂ) ≤ 1 :=
        (Matrix.det (fun i l ↦ (F i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left) : R_v).2
      rw [pow_zero] at hF; exact not_lt_of_ge hle hF
    | succ m ih =>
      intro F hF
      by_cases hli : LinearIndependent (ResidueField V') (fun i ↦ pullSpecial 𝒜.toOver (ℒ.pow a) (F i))
      · refine ⟨F, ?_, hli⟩
        intro h0; rw [h0, ZeroMemClass.coe_zero, map_zero] at hF; exact not_lt_of_ge zero_le hF
      · rw [linearIndependent_iff'] at hli; push Not at hli
        obtain ⟨t, c, hc_sum, i₀, hi₀t, hi₀_ne⟩ := hli
        let c' : Fin d → ResidueField V' := fun i ↦ if i ∈ t then c i / c i₀ else 0
        have hc'_sum : ∑ i : Fin d, c' i • pullSpecial 𝒜.toOver (ℒ.pow a) (F i) = 0 := by
          have h2 := congrArg ((c i₀)⁻¹ • ·) hc_sum
          rw [smul_zero, Finset.smul_sum] at h2; rw [← h2]
          refine (Finset.sum_subset (Finset.subset_univ t) fun i _ hi ↦ ?_).symm.trans ?_
          · change (if i ∈ t then c i / c i₀ else 0) • pullSpecial 𝒜.toOver (ℒ.pow a) (F i) = 0
            simp only [hi, ↓reduceIte]; exact zero_smul _ _
          · exact Finset.sum_congr rfl fun i hi ↦ by
              simp only [c', hi, ↓reduceIte, smul_smul, div_eq_mul_inv, mul_comm]
        have hc'_i₀ : c' i₀ = 1 := by simp [c', hi₀t, div_self hi₀_ne]
        choose a_raw ha_raw using fun i ↦ IsLocalRing.residue_surjective (R := V') (c' i)
        let a_lift : Fin d → V' := fun i ↦ if i = i₀ then 1 else a_raw i
        have ha_res (i : Fin d) : IsLocalRing.residue V' (a_lift i) = c' i := by
          by_cases h : i = i₀ <;> simp [a_lift, h, hc'_i₀, ha_raw]
        let S : (ℒ.pow a).H0 V' := ∑ i : Fin d, a_lift i • F i
        have hS_sp : pullSpecial 𝒜.toOver (ℒ.pow a) S = 0 := by
          simp only [S, map_sum, map_smulₛₗ]; simpa [ha_res] using hc'_sum
        obtain ⟨G', hG'⟩ := exists_div_uniformizer_of_specialFiber_eq_zero V' E' 𝒜.toOver (ℒ.pow a)
          hϖ hV_cov hV_aff chart h_le S hS_sp
        let F' : Fin d → (ℒ.pow a).H0 V' := Function.update F i₀ G'
        let M : Matrix (Fin d) (Fin d) R_v := fun i l ↦ (F i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left
        let M' : Matrix (Fin d) (Fin d) R_v := fun i l ↦ (F' i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left
        have h_row (l : Fin d) : (ψ' ϖ) * M' i₀ l = ∑ i : Fin d, (ψ' (a_lift i)) * M i l := by
          have hP_w : (P_pt l).left ≫ 𝒜.toOver.hom = Spec.map (CommRingCat.ofHom ψ') := (P_pt l).w
          have h_smul_pt (x : V') (H : (ℒ.pow a).H0 V') :
              (x • H).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left =
                ψ' x * H.val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left := by
            rw [H0_smul, hP_w, Spec.preimage_map]; rfl
          let ev_R : (ℒ.pow a).H0 V' →+ R_v :=
            { toFun := fun H ↦ H.val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
          have hG'_ev := congrArg ev_R hG'
          change (ϖ • G').val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left = ev_R S at hG'_ev
          rw [h_smul_pt ϖ G', map_sum] at hG'_ev
          simp only [M', F', Function.update_self]; rw [hG'_ev]
          exact Finset.sum_congr rfl fun i _ ↦ h_smul_pt (a_lift i) (F i)
        have hdet_eq : ψ' ϖ * M'.det = M.det := by
          have h_upd : M'.updateRow i₀ (ψ' ϖ • M' i₀) = M.updateRow i₀ (∑ i : Fin d, ψ' (a_lift i) • M i) := by
            refine Matrix.ext fun i l ↦ ?_
            by_cases hi : i = i₀
            · subst hi; simp [Matrix.updateRow_self, h_row]
            · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
              simp only [M', M, F', Function.update_of_ne hi]
          have h1 := congrArg Matrix.det h_upd
          have h_self : M'.updateRow i₀ (M' i₀) = M' :=
            Matrix.ext fun i l ↦ by by_cases hi : i = i₀ <;> simp [hi]
          rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_sum,
            show a_lift i₀ = 1 from by simp [a_lift], map_one, h_self, one_smul] at h1
          exact h1
        have hF' : v (ψ' ϖ : ℂ) ^ m < v (M'.det : ℂ) := by
          have hv_eq : v (ψ' ϖ : ℂ) * v (M'.det : ℂ) = v (M.det : ℂ) := by
            rw [← map_mul]; exact congrArg (fun x : R_v ↦ v (x : ℂ)) hdet_eq
          rw [pow_succ', ← hv_eq] at hF
          exact lt_of_mul_lt_mul_left hF zero_le
        exact ih F' hF'
  have hdet_v_pos : 0 < v ((Matrix.det (fun i l ↦ (F₀ i).val (fun _ ↦ j_pt l) (.of R_v) (P_pt l).left) : R_v) : ℂ) :=
    v.pos_iff.mpr (fun h ↦ hdet0 (Subtype.ext h))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hdet_v_pos hq_lt
  obtain ⟨F', hF'_det, hF'_li⟩ := h_ind n F₀ hn
  exact ⟨F', j_pt, P_pt, hP_pt, hF'_det, hF'_li⟩

end Lib.HilbertModularForms.Geometry.Engine
