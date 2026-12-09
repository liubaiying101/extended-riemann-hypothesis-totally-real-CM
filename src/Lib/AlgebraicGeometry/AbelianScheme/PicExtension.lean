module

public import Lib.AlgebraicGeometry.AbelianScheme.PicardLift
public import Lib.AlgebraicGeometry.AbelianScheme.SpecialFiberReduction
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.LineBundlePow
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.Dictionary
public import Lib.Shimura.ThetaGroup
public import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
public import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma

/-!
# Denominator Clearing and Nonvanishing Special-Fiber Reduction over a DVR

Provides Part 4 of the DVR abelian-scheme Picard infrastructure (and re-exports Parts 1–3 from
`PicardLift.lean`):
- `exists_clear_denominators_ne_zero_specialFiber`: clear denominators of `s : (ℳ.pull ι_gen).H0 E'`
  (`s ≠ 0`) to `sV : ℳ.H0 V'` with `pullSections sV = c • s` (`c ≠ 0`) and `pullSections_k sV ≠ 0`;
- `exists_point_ne_zero_of_specialFiber_ne_zero`: nonvanishing of `s_k ≠ 0` at a point `x : X_k`;
- `pullSections_specialFiber_field_ext_ne_zero`: nonvanishing after field extension `k_v / κ(V')`;
- `exists_clear_denominators_pow_ne_zero_specialFiber`: specialization to `ℒ.pow a` on an abelian
  scheme `𝒜 / Spec V'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing Opposite TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open New.Variety

namespace Lib.AlgebraicGeometry.AbelianScheme

section SpecialFiberReduction

theorem exists_clear_denominators_ne_zero_specialFiber
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (X : Over (Spec (.of V'))) [Flat X.hom]
    [IsIntegral X.left] [IsNoetherian X.left]
    [IsReduced (specialFiber V' X.hom).left] [Nonempty (specialFiber V' X.hom).left]
    {κ : Type} (ℳ : New.LineBundle X.left κ)
    {s : (ℳ.pull (genericFiberι V' E' X.hom)).H0 E'} (hs : s ≠ 0) :
    ∃ (c : E') (sV : ℳ.H0 V'), c ≠ 0 ∧
      pullGeneric X ℳ sV = c • s ∧ pullSpecial X ℳ sV ≠ 0 := by
  let ι_gen := genericFiberι V' E' X.hom
  have : IsOpenImmersion ι_gen := isOpenImmersion_genericFiberι V' E' X.hom
  let ι_k := specialFiberι V' X.hom
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V'
  let r_top : Γ(X.left, ⊤) := X.hom.appTop ((Scheme.ΓSpecIso (.of V')).inv ϖ)
  have h_range : ι_gen.opensRange = X.left.basicOpen r_top :=
    Opens.ext ((Scheme.Hom.coe_opensRange ι_gen).trans
      (range_genericFiberι_eq_basicOpen V' E' X.hom hϖ))
  have hr_ne : r_top ≠ 0 := by
    by_contra hr0; apply hs; refine H0_ext fun {j} _ _ B t ht ↦ ?_
    have h_mem : ι_gen.opensRange = ⊥ := by rw [h_range, hr0, Scheme.basicOpen_zero]
    have hnt : IsEmpty (Spec B) := ⟨fun z ↦ by
      have : ι_gen (t z) ∈ (⊥ : X.left.Opens) := h_mem ▸ Set.mem_range_self (t z)
      exact this⟩
    have : Subsingleton B := by
      by_contra h_nt; rw [not_subsingleton_iff_nontrivial] at h_nt
      obtain ⟨m, hm⟩ := Ideal.exists_maximal B
      exact hnt.false ⟨m, hm.isPrime⟩
    exact Subsingleton.elim _ _
  have h_cov_pt : ∀ x : X.left, ∃ W : X.left.Opens, x ∈ W ∧ IsAffineOpen W ∧ ∃ j : κ, W ≤ ℳ.opens j := by
    intro x
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (ℳ.cover ▸ Opens.mem_top x)
    obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hWj⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open hj (ℳ.opens j).isOpen
    exact ⟨W, hxW, hW_aff, j, hWj⟩
  choose W_pt hx_pt hW_aff chart_pt hW_le using h_cov_pt
  obtain ⟨fin_pts, h_fin⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X.left ↦ (W_pt x : Set X.left)) (fun x ↦ (W_pt x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx_pt x⟩)
  let eqv : Fin fin_pts.card ≃ fin_pts := (Fintype.equivFinOfCardEq (Fintype.card_coe fin_pts)).symm
  let V : Fin fin_pts.card → X.left.Opens := fun α ↦ W_pt (eqv α).1
  let hV_aff : ∀ α, IsAffineOpen (V α) := fun α ↦ hW_aff (eqv α).1
  let chart : Fin fin_pts.card → κ := fun α ↦ chart_pt (eqv α).1
  let h_le : ∀ α, V α ≤ ℳ.opens (chart α) := fun α ↦ hW_le (eqv α).1
  have hV_cov : TopologicalSpace.IsOpenCover V := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (h_fin (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨eqv.symm ⟨y, hy⟩, by simpa [V] using hxy⟩
  obtain ⟨K₀, sV₀, hsV₀⟩ := exists_clear_denominators_initial V' E' X ℳ hϖ s hV_cov hV_aff chart h_le
  let y₀ : (specialFiber V' X.hom).left := Classical.arbitrary _
  obtain ⟨α₀, hα₀⟩ := Opens.mem_iSup.mp (hV_cov ▸ Opens.mem_top (ι_k y₀))
  let R₀ := Γ(X.left, V α₀)
  have : Nonempty (V α₀) := ⟨⟨ι_k y₀, hα₀⟩⟩
  have : IsDomain R₀ := (X.left.germToFunctionField_injective (V α₀)).isDomain
  have : IsNoetherianRing R₀ := IsLocallyNoetherian.component_noetherian ⟨V α₀, hV_aff α₀⟩
  let r₀ : R₀ := X.left.presheaf.map (homOfLE le_top : V α₀ ⟶ ⊤).op r_top
  have hr₀_not_unit : ¬ IsUnit r₀ := by
    intro h_unit
    obtain ⟨p₀, hp₀⟩ : ι_k y₀ ∈ Set.range (hV_aff α₀).fromSpec := by
      rw [(hV_aff α₀).range_fromSpec]; exact hα₀
    have hp₀_bas : p₀ ∈ PrimeSpectrum.basicOpen r₀ :=
      fun hr₀_mem ↦ p₀.isPrime.ne_top (p₀.asIdeal.eq_top_of_isUnit_mem hr₀_mem h_unit)
    have hy₀_bas : ι_k y₀ ∈ X.left.basicOpen r₀ := by
      rw [← (hV_aff α₀).fromSpec_image_basicOpen r₀]
      exact ⟨p₀, hp₀_bas, hp₀⟩
    have hy₀_gen : ι_k y₀ ∈ Set.range ι_gen := by
      rw [← Scheme.Hom.coe_opensRange, h_range]
      exact (X.left.basicOpen_res r_top (homOfLE le_top : V α₀ ⟶ ⊤).op ▸ inf_le_right :
        X.left.basicOpen r₀ ≤ X.left.basicOpen r_top) hy₀_bas
    rw [range_genericFiberι_of_isDiscreteValuationRing V' E' X.hom] at hy₀_gen
    exact hy₀_gen ((range_specialFiberι V' X.hom).subset ⟨y₀, rfl⟩)
  have h_span_ne_top : Ideal.span {r₀} ≠ ⊤ := (Ideal.span_singleton_eq_top).not.mpr hr₀_not_unit
  obtain ⟨u₀, hu₀⟩ := ((New.LineBundle.H0.isSection_val sV₀).1 (chart α₀)).exists_ofSection
  let u₀_α : R₀ := X.left.presheaf.map (homOfLE (h_le α₀)).op u₀
  have hu₀_ne : u₀_α ≠ 0 := by
    intro h0; apply hs
    have : IsSchemeTheoreticallyDominant ι_gen :=
      isSchemeTheoreticallyDominant_genericFiberι V' E' (IsFractionRing.injective V' E') X.hom
    have h_nonempty : (ι_gen ⁻¹ᵁ V α₀ : Set (genericFiber V' E' X.hom).left).Nonempty := by
      have h_ne : ((V α₀ : Set X.left) ∩ X.left.basicOpen r_top).Nonempty :=
        nonempty_preirreducible_inter (V α₀).isOpen (X.left.basicOpen r_top).isOpen
          ⟨ι_k y₀, hα₀⟩ (by
            by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
            exact hr_ne ((basicOpen_eq_bot_iff r_top).mp (Opens.ext h_empty)))
      obtain ⟨z, hzV, hzR⟩ := h_ne
      obtain ⟨w, rfl⟩ : z ∈ Set.range ι_gen := by rwa [← Scheme.Hom.coe_opensRange, h_range]
      exact ⟨w, hzV⟩
    have : Nonempty (genericFiber V' E' X.hom).left := ⟨h_nonempty.some⟩
    have : IsIntegral (genericFiber V' E' X.hom).left := isIntegral_of_isOpenImmersion ι_gen
    have h_s0 : ∀ (B : CommRingCat) (t : Spec B ⟶ (genericFiber V' E' X.hom).left),
        New.LandsIn t (ι_gen ⁻¹ᵁ V α₀) → s.val (chart α₀) B t = 0 := by
      intro B t ht
      have h_val := congrArg (fun x ↦ x.val (chart α₀) B t) hsV₀
      rw [H0_smul (X := genericFiber V' E' X.hom), pullGeneric, pullSections_apply_coe] at h_val
      change sV₀.val (chart α₀) B (t ≫ ι_gen) = _ at h_val
      have h_lhs : sV₀.val (chart α₀) B (t ≫ ι_gen) = 0 := by
        rw [← hu₀ B (t ≫ ι_gen) ((New.landsIn_preimage.1 ht).mono (h_le α₀)),
          ← New.PointFn.ofSection_map (X := X.left) u₀ (homOfLE (h_le α₀)).op (New.landsIn_preimage.1 ht)]
        change New.PointFn.ofSection u₀_α B (t ≫ ι_gen) = 0
        rw [h0, New.PointFn.ofSection_eq (New.landsIn_preimage.1 ht), map_zero]
      rw [h_lhs] at h_val
      have hc0 : (algebraMap V' E' ϖ) ^ K₀ ≠ 0 :=
        pow_ne_zero K₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero))
      have hc_unit : IsUnit ((Spec.preimage (t ≫ (genericFiber V' E' X.hom).hom)).hom ((algebraMap V' E' ϖ) ^ K₀)) :=
        (Ne.isUnit hc0).map _
      exact hc_unit.mul_right_eq_zero.mp h_val.symm
    refine H0_ext fun {j} _ _ B t ht ↦ ?_
    by_cases hj_ne : (ι_gen ⁻¹ᵁ ℳ.opens j : Set (genericFiber V' E' X.hom).left).Nonempty
    · obtain ⟨σ_j, hσ_j⟩ := ((New.LineBundle.H0.isSection_val s).1 j).exists_ofSection
      let W_j := ι_gen ⁻¹ᵁ V α₀ ⊓ ι_gen ⁻¹ᵁ ℳ.opens j
      have hWj_ne : (W_j : Set (genericFiber V' E' X.hom).left).Nonempty :=
        nonempty_preirreducible_inter (ι_gen ⁻¹ᵁ V α₀).isOpen (ι_gen ⁻¹ᵁ ℳ.opens j).isOpen h_nonempty hj_ne
      obtain ⟨z₀, hz₀⟩ := hWj_ne
      obtain ⟨_, ⟨A₀, hA₀_aff, rfl⟩, hxA₀, hA₀_le⟩ :=
        (genericFiber V' E' X.hom).left.isBasis_affineOpens.exists_subset_of_mem_open hz₀ W_j.isOpen
      let R_A := Γ((genericFiber V' E' X.hom).left, A₀)
      have : Nonempty A₀ := ⟨⟨_, hxA₀⟩⟩
      let i_A : A₀ ⟶ (ℳ.pull (genericFiberι V' E' X.hom)).opens j :=
        homOfLE (hA₀_le.trans inf_le_right)
      let σ_A : R_A := (genericFiber V' E' X.hom).left.presheaf.map i_A.op σ_j
      have hσ_nil : σ_A ∈ nilradical R_A := by
        rw [nilradical_eq_sInf, Ideal.mem_sInf]
        rintro p hp
        have : p.IsPrime := hp
        let κp := p.ResidueField
        let t_p : Spec (.of κp) ⟶ (genericFiber V' E' X.hom).left :=
          Spec.map (CommRingCat.ofHom (algebraMap R_A κp)) ≫ hA₀_aff.fromSpec
        have ht_p : New.LandsIn t_p A₀ := New.landsIn_fromSpec hA₀_aff _
        have h_val0 : New.PointFn.ofSection σ_A (.of κp) t_p = 0 := by
          have h_map := New.PointFn.ofSection_map (X := (genericFiber V' E' X.hom).left) σ_j i_A.op ht_p
          change New.PointFn.ofSection σ_A (.of κp) t_p = New.PointFn.ofSection σ_j (.of κp) t_p at h_map
          rw [h_map, hσ_j _ _ (ht_p.mono (hA₀_le.trans inf_le_right)),
            s.prop.1.2 j (chart α₀) _ _ (ht_p.mono (hA₀_le.trans inf_le_right))
              ((ht_p.mono (hA₀_le.trans inf_le_left)).mono (ι_gen.preimage_mono (h_le α₀))),
            h_s0 _ _ (ht_p.mono (hA₀_le.trans inf_le_left)), mul_zero]
        rw [New.PointFn.ofSection_map_fromSpec hA₀_aff] at h_val0
        change algebraMap (R_A ⧸ p) p.ResidueField (Ideal.Quotient.mk p σ_A) = 0 at h_val0
        exact Ideal.Quotient.eq_zero_iff_mem.mp ((injective_iff_map_eq_zero _).mp
          (IsFractionRing.injective (R_A ⧸ p) p.ResidueField) _ h_val0)
      have hσA_zero : σ_A = 0 := (mem_nilradical.mp hσ_nil).eq_zero
      have hσ_zero : σ_j = 0 := AlgebraicGeometry.map_injective_of_isIntegral
        (genericFiber V' E' X.hom).left i_A (hσA_zero.trans (map_zero _).symm)
      rw [← hσ_j B t ht, hσ_zero, New.PointFn.ofSection_eq ht, map_zero]; rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hj_ne
      have hnt : IsEmpty (Spec B) := ⟨fun z ↦ by
        have : t z ∈ (∅ : Set (genericFiber V' E' X.hom).left) :=
          hj_ne ▸ (ht (Set.mem_univ z))
        exact this⟩
      have : Subsingleton B := by
        by_contra h_nt; rw [not_subsingleton_iff_nontrivial] at h_nt
        obtain ⟨m, hm⟩ := Ideal.exists_maximal B
        exact hnt.false ⟨m, hm.isPrime⟩
      exact Subsingleton.elim _ _
  have h_inf := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {r₀}) h_span_ne_top
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, u₀_α ∉ (Ideal.span {r₀}) ^ n := by
    by_contra h_all; push Not at h_all
    exact hu₀_ne (Ideal.mem_bot.mp (h_inf ▸ Ideal.mem_iInf.mpr h_all))
  have h_descent : ∀ (n : ℕ) (c : E') (sV : ℳ.H0 V') (u : Γ(X.left, ℳ.opens (chart α₀))),
      c ≠ 0 → pullGeneric X ℳ sV = c • s →
      (∀ B t, New.LandsIn t (ℳ.opens (chart α₀)) →
        New.PointFn.ofSection u B t = sV.val (chart α₀) B t) →
      X.left.presheaf.map (homOfLE (h_le α₀)).op u ∉ (Ideal.span {r₀}) ^ n →
      ∃ (c' : E') (sV' : ℳ.H0 V'), c' ≠ 0 ∧
        pullGeneric X ℳ sV' = c' • s ∧ pullSpecial X ℳ sV' ≠ 0 := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ _ h_not; exfalso; apply h_not; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro c sV u hc hsV hu_eq h_not
      by_cases h_nonzero : pullSpecial X ℳ sV ≠ 0
      · exact ⟨c, sV, hc, hsV, h_nonzero⟩
      · rw [not_not] at h_nonzero
        obtain ⟨s', hs'⟩ := exists_div_uniformizer_of_specialFiber_eq_zero V' E' X ℳ hϖ
          hV_cov hV_aff chart h_le sV h_nonzero
        obtain ⟨u', hu'⟩ := ((New.LineBundle.H0.isSection_val s').1 (chart α₀)).exists_ofSection
        have hϖ_E : algebraMap V' E' ϖ ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
        have hs'_gen : pullGeneric X ℳ s' = ((algebraMap V' E' ϖ)⁻¹ * c) • s := by
          have := congrArg (fun x ↦ (algebraMap V' E' ϖ)⁻¹ • x)
            ((map_smulₛₗ (pullGeneric X ℳ) ϖ s').symm.trans (by rw [hs', hsV]))
          rw [smul_smul, smul_smul, inv_mul_cancel₀ hϖ_E, one_smul] at this
          exact this
        have h_mul_eq : r₀ * X.left.presheaf.map (homOfLE (h_le α₀)).op u' =
            X.left.presheaf.map (homOfLE (h_le α₀)).op u := by
          have h_nil : r₀ * X.left.presheaf.map (homOfLE (h_le α₀)).op u' -
              X.left.presheaf.map (homOfLE (h_le α₀)).op u ∈ nilradical R₀ := by
            rw [nilradical_eq_sInf, Ideal.mem_sInf]
            rintro p hp
            have : p.IsPrime := hp
            let κp := p.ResidueField
            let t_p : Spec (.of κp) ⟶ X.left :=
              Spec.map (CommRingCat.ofHom (algebraMap R₀ κp)) ≫ (hV_aff α₀).fromSpec
            have ht_p : New.LandsIn t_p (V α₀) := New.landsIn_fromSpec (hV_aff α₀) _
            have h_val : New.PointFn.ofSection
                (r₀ * X.left.presheaf.map (homOfLE (h_le α₀)).op u' -
                  X.left.presheaf.map (homOfLE (h_le α₀)).op u) (.of κp) t_p = 0 := by
              dsimp only [r₀]
              simp only [map_sub, map_mul, Pi.sub_apply, Pi.mul_apply]
              rw [New.PointFn.ofSection_map (X := X.left) r_top (homOfLE le_top : V α₀ ⟶ ⊤).op ht_p,
                New.PointFn.ofSection_map (X := X.left) u' (homOfLE (h_le α₀)).op ht_p,
                New.PointFn.ofSection_map (X := X.left) u (homOfLE (h_le α₀)).op ht_p,
                hu' _ _ (ht_p.mono (h_le α₀)), hu_eq _ _ (ht_p.mono (h_le α₀))]
              have h_s := congrArg (fun x ↦ x.val (chart α₀) (.of κp) t_p) hs'
              rw [H0_smul (X := X)] at h_s
              have h_rtop : New.PointFn.ofSection r_top (.of κp) t_p =
                  (Spec.preimage (t_p ≫ X.hom)).hom ϖ := by
                change New.PointFn.ofSection (X.hom.appTop _) _ _ = _
                rw [New.PointFn.ofSection_appTop]
                conv_lhs => rw [← Spec.map_preimage (t_p ≫ X.hom)]
                exact New.PointFn.ofSection_ΓSpecIso_inv (B := .of V') _ ϖ
              rw [h_rtop, h_s, sub_self]
            rw [New.PointFn.ofSection_map_fromSpec (hV_aff α₀)] at h_val
            change algebraMap (R₀ ⧸ p) p.ResidueField (Ideal.Quotient.mk p _) = 0 at h_val
            exact Ideal.Quotient.eq_zero_iff_mem.mp ((injective_iff_map_eq_zero _).mp
              (IsFractionRing.injective (R₀ ⧸ p) p.ResidueField) _ h_val)
          have h0_sub := (mem_nilradical.mp h_nil).eq_zero
          exact sub_eq_zero.mp h0_sub
        refine ih ((algebraMap V' E' ϖ)⁻¹ * c) s' u' (mul_ne_zero (inv_ne_zero hϖ_E) hc) hs'_gen
          (fun B t ht ↦ hu' B t ht) ?_
        intro h_mem; apply h_not; rw [← h_mul_eq, pow_succ']
        exact Ideal.mul_mem_mul (Ideal.subset_span rfl) h_mem
  refine h_descent n₀ ((algebraMap V' E' ϖ) ^ K₀) sV₀ u₀ ?_ hsV₀ (fun B t ht ↦ hu₀ B t ht) hn₀
  exact pow_ne_zero K₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero))

lemma exists_point_ne_zero_of_specialFiber_ne_zero
    (V' : Type) [CommRing V'] [IsLocalRing V']
    (X : Over (Spec (.of V'))) [IsReduced (specialFiber V' X.hom).left]
    {κ : Type} (ℳ : New.LineBundle X.left κ)
    {s_k : (ℳ.pull (specialFiberι V' X.hom)).H0 (ResidueField V')} (hs_k : s_k ≠ 0) :
    ∃ (j : κ) (x : (specialFiber V' X.hom).left),
      x ∈ specialFiberι V' X.hom ⁻¹ᵁ ℳ.opens j ∧
      s_k.val j (.of ((specialFiber V' X.hom).left.residueField x))
        ((specialFiber V' X.hom).left.fromSpecResidueField x) ≠ 0 := by
  by_contra h_all; push Not at h_all
  apply hs_k; refine H0_ext fun {j} _ _ B t ht ↦ ?_
  obtain ⟨σ, hσ⟩ := ((New.LineBundle.H0.isSection_val s_k).1 j).exists_ofSection
  rw [← hσ B t ht]
  let X_k := (specialFiber V' X.hom).left
  let U := specialFiberι V' X.hom ⁻¹ᵁ ℳ.opens j
  have hσ0 : σ = 0 := by
    apply X_k.IsSheaf.section_ext
    intro x hx
    obtain ⟨_, ⟨W, hW_aff, rfl⟩, hxW, hWU⟩ :=
      X_k.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    let R_W := Γ(X_k, W)
    let σ_W : R_W := X_k.presheaf.map (homOfLE hWU).op σ
    have h_nil : σ_W ∈ nilradical R_W := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      rintro p hp
      let p' : PrimeSpectrum R_W := ⟨p, hp⟩
      let y := hW_aff.fromSpec p'
      have hyW : y ∈ W := by change y ∈ (W : Set X_k); rw [← hW_aff.range_fromSpec]; exact Set.mem_range_self p'
      have hyU : y ∈ U := hWU hyW
      let t_y := X_k.fromSpecResidueField y
      have htW : New.LandsIn t_y W := by
        rw [New.landsIn_iff_mem]
        have h_ty : t_y (closedPoint (X_k.residueField y)) = y :=
          X_k.fromSpecResidueField_apply y _
        exact h_ty.symm ▸ hyW
      have hy_val := h_all j y hyU
      change s_k.val j (X_k.residueField y) t_y = 0 at hy_val
      rw [← hσ _ _ (htW.mono hWU),
        ← New.PointFn.ofSection_map (X := X_k) σ (homOfLE hWU).op htW,
        New.PointFn.ofSection_eq htW] at hy_val
      have h_eq : Spec.map (New.PointFn.evalSection t_y htW) ≫ hW_aff.fromSpec = t_y :=
        New.PointFn.map_evalSection_fromSpec hW_aff htW
      have h_pt := congrArg (fun f : Spec (X_k.residueField y) ⟶ X_k ↦
        f (closedPoint (X_k.residueField y))) h_eq
      have : AlgebraicGeometry.IsOpenImmersion hW_aff.fromSpec :=
        IsAffineOpen.isOpenImmersion_fromSpec hW_aff
      have h_comap : PrimeSpectrum.comap (New.PointFn.evalSection t_y htW).hom
          (closedPoint (X_k.residueField y)) = p' := by
        apply hW_aff.fromSpec.isOpenEmbedding.injective
        have h_ty : t_y (closedPoint (X_k.residueField y)) = hW_aff.fromSpec p' :=
          X_k.fromSpecResidueField_apply y _
        exact h_pt.trans h_ty
      have hp_eq : Ideal.comap (New.PointFn.evalSection t_y htW).hom
          (closedPoint (X_k.residueField y)).asIdeal = p :=
        congrArg PrimeSpectrum.asIdeal h_comap
      rw [← hp_eq]
      exact (Ideal.mem_comap.mpr (by rw [hy_val]; exact Ideal.zero_mem _))
    have h_zero : σ_W = 0 := (mem_nilradical.mp h_nil).eq_zero
    exact ⟨W, hWU, hxW, h_zero.trans (map_zero _).symm⟩
  rw [hσ0, New.PointFn.ofSection_eq ht, map_zero]; rfl

lemma pullSections_specialFiber_field_ext_ne_zero
    (V' k_v : Type) [CommRing V'] [IsLocalRing V'] [Field k_v]
    (φ : ResidueField V' →+* k_v)
    (X : Over (Spec (.of V'))) [Flat (specialFiber V' X.hom).hom]
    {Y : Over (Spec (.of k_v))} {f : Y.left ⟶ (specialFiber V' X.hom).left}
    (h_pb : IsPullback f Y.hom (specialFiber V' X.hom).hom (Spec.map (CommRingCat.ofHom φ)))
    {κ : Type} {ℳ : New.LineBundle X.left κ}
    {s_k : (ℳ.pull (specialFiberι V' X.hom)).H0 (ResidueField V')} (hs_k : s_k ≠ 0) :
    pullSections (X := specialFiber V' X.hom) (X' := Y) φ h_pb.w rfl s_k ≠ 0 := by
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom φ)) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr φ.injective
  have : IsSchemeTheoreticallyDominant f := by rw [← h_pb.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact f := MorphismProperty.of_isPullback h_pb.flip inferInstance
  exact (map_ne_zero_iff _ (isSectionLift_pullSections (X := specialFiber V' X.hom) (X' := Y)
    φ h_pb.w rfl).injective).mpr hs_k

private lemma exists_clear_denominators_of_eq
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (X : Over (Spec (.of V'))) [Flat X.hom]
    [IsIntegral X.left] [IsNoetherian X.left]
    [IsReduced (specialFiber V' X.hom).left] [Nonempty (specialFiber V' X.hom).left]
    {κ : Type} (ℳ : New.LineBundle X.left κ)
    {M_gen : New.LineBundle (genericFiber V' E' X.hom).left κ}
    (e_gen : M_gen = ℳ.pull (genericFiberι V' E' X.hom))
    {M_k : New.LineBundle (specialFiber V' X.hom).left κ}
    (e_k : M_k = ℳ.pull (specialFiberι V' X.hom))
    {s : M_gen.H0 E'} (hs : s ≠ 0) :
    ∃ (c : E') (sV : ℳ.H0 V'), c ≠ 0 ∧
      pullSections (X := X) (X' := genericFiber V' E' X.hom)
        (algebraMap V' E') (isPullback_genericFiber V' E' X.hom).w e_gen sV = c • s ∧
      pullSections (X := X) (X' := specialFiber V' X.hom)
        (IsLocalRing.residue V') (isPullback_specialFiber V' X.hom).w e_k sV ≠ 0 := by
  subst e_gen; subst e_k
  exact exists_clear_denominators_ne_zero_specialFiber V' E' X ℳ hs

theorem exists_clear_denominators_pow_ne_zero_specialFiber
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (𝒜 : AbelianScheme (Spec (.of V'))) {m a : ℕ} (ℒ : New.LineBundle 𝒜.toScheme (Fin m))
    {s : ((ℒ.pull (genericFiberι V' E' 𝒜.toOver.hom)).pow a).H0 E'} (hs : s ≠ 0) :
    ∃ (c : E') (sV : (ℒ.pow a).H0 V'), c ≠ 0 ∧
      pullSections (X := 𝒜.toOver) (X' := genericFiber V' E' 𝒜.toOver.hom)
        (algebraMap V' E') (isPullback_genericFiber V' E' 𝒜.toOver.hom).w
        (lineBundle_pull_pow ℒ (genericFiberι V' E' 𝒜.toOver.hom) a).symm sV = c • s ∧
      pullSections (X := 𝒜.toOver) (X' := specialFiber V' 𝒜.toOver.hom)
        (IsLocalRing.residue V') (isPullback_specialFiber V' 𝒜.toOver.hom).w
        (lineBundle_pull_pow ℒ (specialFiberι V' 𝒜.toOver.hom) a).symm sV ≠ 0 :=
  have := abelianScheme_isIntegral 𝒜
  have := abelianScheme_isNoetherian 𝒜
  have := abelianScheme_isIntegral_specialFiber 𝒜
  exists_clear_denominators_of_eq V' E' 𝒜.toOver (ℒ.pow a)
    (lineBundle_pull_pow ℒ (genericFiberι V' E' 𝒜.toOver.hom) a).symm
    (lineBundle_pull_pow ℒ (specialFiberι V' 𝒜.toOver.hom) a).symm hs

end SpecialFiberReduction

end Lib.AlgebraicGeometry.AbelianScheme
