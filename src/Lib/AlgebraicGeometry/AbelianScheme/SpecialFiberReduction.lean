module

public import Lib.Shimura.ThetaGroup
public import TauCeti.AlgebraicGeometry.Fibers
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme

/-!
# Local Denominator-Clearing Helpers over a DVR

Helper lemmas for `Lib.AlgebraicGeometry.AbelianScheme.PicExtension`:
- Identification of `Set.range (genericFiberι V' E' X.hom)` with `X.left.basicOpen r_top` for a uniformizer `ϖ`;
- Gluing compatible local regular functions into a global section `H0 V'`;
- Clearing denominators initially by a power of `ϖ` and dividing out `ϖ` when vanishing on `X_k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing Opposite TopologicalSpace
  TauCeti TauCeti.AlgebraicGeometry
open New.Variety

namespace Lib.AlgebraicGeometry.AbelianScheme

noncomputable def pullGeneric {V' E' : Type} [CommRing V'] [CommRing E'] [Algebra V' E']
    (X : Over (Spec (.of V'))) {κ : Type} (ℳ : New.LineBundle X.left κ) :
    ℳ.H0 V' →ₛₗ[algebraMap V' E'] (ℳ.pull (genericFiberι V' E' X.hom)).H0 E' :=
  pullSections (X := X) (X' := genericFiber V' E' X.hom)
    (algebraMap V' E') (isPullback_genericFiber V' E' X.hom).w rfl

noncomputable def pullSpecial {V' : Type} [CommRing V'] [IsLocalRing V']
    (X : Over (Spec (.of V'))) {κ : Type} (ℳ : New.LineBundle X.left κ) :
    ℳ.H0 V' →ₛₗ[IsLocalRing.residue V'] (ℳ.pull (specialFiberι V' X.hom)).H0 (ResidueField V') :=
  pullSections (X := X) (X' := specialFiber V' X.hom)
    (IsLocalRing.residue V') (isPullback_specialFiber V' X.hom).w rfl

lemma range_genericFiberι_eq_basicOpen
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {X : Scheme.{0}} (toBase : X ⟶ Spec (.of V')) {ϖ : V'} (hϖ : Irreducible ϖ) :
    Set.range (genericFiberι V' E' toBase) =
      (X.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of V')).inv ϖ)) : Set X) := by
  have hϖ_mem : ϖ ∈ maximalIdeal V' :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ ▸
      Ideal.subset_span (Set.mem_singleton ϖ)
  rw [range_genericFiberι_of_isDiscreteValuationRing V' E' toBase]
  ext x
  exact (toBase.base_eq_closedPoint_iff_mem_zeroLocus hϖ_mem hϖ.ne_zero x).not.trans <| by
    rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe, not_not]

private lemma isRegularOn_mul_pointFn {X : Scheme.{0}} {U V : X.Opens} {f g : New.PointFn X}
    (hf : f.IsRegularOn U) (hg : g.IsRegularOn V) : (f * g).IsRegularOn (U ⊓ V) :=
  fun _ _ φ t ht ↦ by
    obtain ⟨htU, htV⟩ := New.landsIn_inf.1 ht
    simp only [Pi.mul_apply, map_mul, hf φ t htU, hg φ t htV]

lemma exists_H0_of_local_sections
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (X : Over (Spec (.of V'))) [Flat X.hom] {κ : Type} (ℳ : New.LineBundle X.left κ)
    {N : ℕ} {V : Fin N → X.left.Opens} (hV : TopologicalSpace.IsOpenCover V) (chart : Fin N → κ)
    (h_le : ∀ α, V α ≤ ℳ.opens (chart α))
    (g : Fin N → New.PointFn X.left) (hg_reg : ∀ α, (g α).IsRegularOn (V α))
    (t_gen : (ℳ.pull (genericFiberι V' E' X.hom)).H0 E')
    (hg_gen : ∀ (α : Fin N) (B : CommRingCat) (t : Spec B ⟶ (genericFiber V' E' X.hom).left),
      New.LandsIn t (genericFiberι V' E' X.hom ⁻¹ᵁ V α) →
        g α B (t ≫ genericFiberι V' E' X.hom) = t_gen.val (chart α) B t) :
    ∃ sV : ℳ.H0 V', pullGeneric X ℳ sV = t_gen := by
  let ι_gen := genericFiberι V' E' X.hom
  have : IsOpenImmersion ι_gen := isOpenImmersion_genericFiberι V' E' X.hom
  have : IsSchemeTheoreticallyDominant ι_gen :=
    isSchemeTheoreticallyDominant_genericFiberι V' E' (IsFractionRing.injective V' E') X.hom
  have hV_pre : TopologicalSpace.IsOpenCover (fun α : Fin N ↦ ι_gen ⁻¹ᵁ V α) := by
    rw [TopologicalSpace.IsOpenCover]; exact ι_gen.iSup_preimage_eq_top hV
  have h_glue (j : κ) : ∃ h_j : Γ(X.left, ℳ.opens j), ∀ (α : Fin N) (B : CommRingCat) (t : Spec B ⟶ X.left),
      New.LandsIn t (ℳ.opens j) → New.LandsIn t (V α) →
        New.PointFn.ofSection h_j B t = (ℳ.transition j (chart α) * g α) B t := by
    have h_res := New.PointFn.exists_ofSection_glue (𝟙 X.left) (U := ℳ.opens j) hV
      (fun α ↦ ℳ.transition j (chart α) * g α)
      (fun α ↦ (isRegularOn_mul_pointFn (ℳ.regular j (chart α)) (hg_reg α)).mono fun _ hx ↦
        ⟨⟨hx.1, h_le α hx.2⟩, hx.2⟩)
      fun α β B t s hts ht_j htα htβ ↦ by
        rw [Category.comp_id] at hts ht_j; subst hts
        have h_regL : (ℳ.transition j (chart α) * g α).IsRegularOn (ℳ.opens j ⊓ V α ⊓ V β) :=
          (isRegularOn_mul_pointFn (ℳ.regular j (chart α)) (hg_reg α)).mono fun _ hx ↦
            ⟨⟨hx.1.1, h_le α hx.1.2⟩, hx.1.2⟩
        have h_regR : (ℳ.transition j (chart β) * g β).IsRegularOn (ℳ.opens j ⊓ V α ⊓ V β) :=
          (isRegularOn_mul_pointFn (ℳ.regular j (chart β)) (hg_reg β)).mono fun _ hx ↦
            ⟨⟨hx.1.1, h_le β hx.2⟩, hx.2⟩
        refine h_regL.ext_of_dominant ι_gen h_regR (ℳ.pull ι_gen) (fun k C u hu _ ↦ ?_)
          B s (New.landsIn_inf.2 ⟨New.landsIn_inf.2 ⟨ht_j, htα⟩, htβ⟩)
        rw [New.landsIn_inf, New.landsIn_inf] at hu
        obtain ⟨⟨hu_j, huα⟩, huβ⟩ := hu
        change ℳ.transition j (chart α) C (u ≫ ι_gen) * g α C (u ≫ ι_gen) =
          ℳ.transition j (chart β) C (u ≫ ι_gen) * g β C (u ≫ ι_gen)
        rw [hg_gen α C u huα, hg_gen β C u huβ]
        have hcoc := t_gen.prop.1.2 j
        exact (hcoc (chart α) C u (New.landsIn_preimage.2 hu_j)
          (New.landsIn_preimage.2 (huα.mono (h_le α)))).symm.trans
          (hcoc (chart β) C u (New.landsIn_preimage.2 hu_j)
            (New.landsIn_preimage.2 (huβ.mono (h_le β))))
    simpa using h_res
  choose h gh using h_glue
  let sV : ℳ.H0 V' :=
    ⟨fun j ↦ New.PointFn.ofSection (h j),
      ⟨fun j ↦ New.PointFn.isRegularOn_ofSection _, fun i j B t hi hj ↦ by
        have h_regL : (New.PointFn.ofSection (h i)).IsRegularOn (ℳ.opens i ⊓ ℳ.opens j) :=
          (New.PointFn.isRegularOn_ofSection _).mono inf_le_left
        have h_regR : (ℳ.transition i j * New.PointFn.ofSection (h j)).IsRegularOn (ℳ.opens i ⊓ ℳ.opens j) :=
          (isRegularOn_mul_pointFn (ℳ.regular i j) (New.PointFn.isRegularOn_ofSection _)).mono
            (le_inf le_rfl inf_le_right)
        refine h_regL.ext_of_dominant_of_isOpenCover ι_gen h_regR hV_pre (fun α C u hu huα ↦ ?_)
          B t (New.landsIn_inf.2 ⟨hi, hj⟩)
        obtain ⟨hui, huj⟩ := New.landsIn_inf.1 hu
        have huα' : New.LandsIn (u ≫ ι_gen) (V α) := New.landsIn_preimage.1 huα
        dsimp only [Pi.mul_apply]
        rw [gh i α C (u ≫ ι_gen) hui huα', gh j α C (u ≫ ι_gen) huj huα',
          Pi.mul_apply, Pi.mul_apply, hg_gen α C u huα]
        calc ℳ.transition i (chart α) C (u ≫ ι_gen) * t_gen.val (chart α) C u
            = (ℳ.transition i j C (u ≫ ι_gen) * ℳ.transition j (chart α) C (u ≫ ι_gen)) *
                t_gen.val (chart α) C u := by
              rw [ℳ.transition_trans i j (chart α) C (u ≫ ι_gen) hui huj (huα'.mono (h_le α))]
          _ = ℳ.transition i j C (u ≫ ι_gen) *
                (ℳ.transition j (chart α) * g α) C (u ≫ ι_gen) := by
              change _ = _ * (ℳ.transition j (chart α) C (u ≫ ι_gen) * g α C (u ≫ ι_gen))
              rw [hg_gen α C u huα, mul_assoc]⟩,
      fun j B t hnt ↦ New.PointFn.ofSection_eq_zero hnt (h j)⟩
  refine ⟨sV, H0_ext fun {j} h₁ h₂ B t ht ↦ ?_⟩
  refine h₁.ext_of_dominant_of_isOpenCover (𝟙 _) h₂ hV_pre (fun α C u hu huα ↦ ?_) B t ht
  rw [Category.comp_id] at hu ⊢
  rw [pullGeneric, pullSections_apply_coe]
  change (New.PointFn.ofSection (h j)) C (u ≫ ι_gen) = _
  rw [gh j α C (u ≫ ι_gen) (New.landsIn_preimage.1 hu) (New.landsIn_preimage.1 huα)]
  change ℳ.transition j (chart α) C (u ≫ ι_gen) * g α C (u ≫ ι_gen) = _
  rw [hg_gen α C u huα]
  exact (t_gen.prop.1.2 j (chart α) C u hu ((New.landsIn_preimage.1 huα).mono (h_le α))).symm

lemma exists_clear_denominators_initial
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (X : Over (Spec (.of V'))) [Flat X.hom]
    {κ : Type} (ℳ : New.LineBundle X.left κ)
    {ϖ : V'} (hϖ : Irreducible ϖ)
    (s : (ℳ.pull (genericFiberι V' E' X.hom)).H0 E')
    {N : ℕ} {V : Fin N → X.left.Opens} (hV : TopologicalSpace.IsOpenCover V)
    (hV_aff : ∀ α, IsAffineOpen (V α)) (chart : Fin N → κ) (h_le : ∀ α, V α ≤ ℳ.opens (chart α)) :
    ∃ (K₀ : ℕ) (sV₀ : ℳ.H0 V'), pullGeneric X ℳ sV₀ = (algebraMap V' E' ϖ) ^ K₀ • s := by
  let ι_gen := genericFiberι V' E' X.hom
  have : IsOpenImmersion ι_gen := isOpenImmersion_genericFiberι V' E' X.hom
  let r_top : Γ(X.left, ⊤) := X.hom.appTop ((Scheme.ΓSpecIso (.of V')).inv ϖ)
  have h_range : ι_gen.opensRange = X.left.basicOpen r_top :=
    Opens.ext ((Scheme.Hom.coe_opensRange ι_gen).trans
      (range_genericFiberι_eq_basicOpen V' E' X.hom hϖ))
  choose σ hσ using fun j : κ ↦ ((New.LineBundle.H0.isSection_val s).1 j).exists_ofSection
  have h_clear (α : Fin N) : ∃ (k : ℕ) (g : Γ(X.left, V α)),
      ∀ (B : CommRingCat) (t : Spec B ⟶ (genericFiber V' E' X.hom).left)
        (ht : New.LandsIn t (ι_gen ⁻¹ᵁ V α)),
        New.PointFn.ofSection g B (t ≫ ι_gen) =
          (New.PointFn.ofSection r_top B (t ≫ ι_gen)) ^ k * s.val (chart α) B t := by
    let r_α : Γ(X.left, V α) := X.left.presheaf.map (homOfLE le_top : V α ⟶ ⊤).op r_top
    have h_eq_op : ι_gen ''ᵁ (ι_gen ⁻¹ᵁ V α) = X.left.basicOpen r_α := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, h_range, Scheme.basicOpen_res, inf_comm]
    let σ_res : Γ((genericFiber V' E' X.hom).left, ι_gen ⁻¹ᵁ V α) :=
      ((genericFiber V' E' X.hom).left.presheaf.map
        (homOfLE (ι_gen.preimage_mono (h_le α) :
          ι_gen ⁻¹ᵁ V α ≤ (ℳ.pull (genericFiberι V' E' X.hom)).opens (chart α))).op) (σ (chart α))
    let σ_im : Γ(X.left, ι_gen ''ᵁ (ι_gen ⁻¹ᵁ V α)) := (ι_gen.appIso (ι_gen ⁻¹ᵁ V α)).inv σ_res
    let f_α : Γ(X.left, X.left.basicOpen r_α) :=
      (X.left.presheaf.map (eqToHom h_eq_op.symm).op) σ_im
    have : IsLocalization.Away r_α Γ(X.left, X.left.basicOpen r_α) := (hV_aff α).isLocalization_basicOpen r_α
    let φ_α : Γ(X.left, V α) →+* Γ(X.left, X.left.basicOpen r_α) :=
      (X.left.presheaf.map (homOfLE (X.left.basicOpen_le r_α)).op).hom
    obtain ⟨⟨g, ⟨_, k, hk⟩⟩, hg⟩ := IsLocalization.surj (.powers r_α) f_α
    dsimp only at hk hg; rw [← hk] at hg
    refine ⟨k, g, fun B t ht ↦ ?_⟩
    have ht_gen : New.LandsIn (t ≫ ι_gen) (V α) := New.landsIn_preimage.1 ht
    have ht_bas : New.LandsIn (t ≫ ι_gen) (X.left.basicOpen r_α) := by
      rw [← h_eq_op, New.LandsIn]; intro z _; exact ⟨t z, ht (Set.mem_univ z), rfl⟩
    have hg_mul : φ_α g = (φ_α r_α) ^ k * f_α := by
      change algebraMap Γ(X.left, V α) Γ(X.left, X.left.basicOpen r_α) g =
        algebraMap Γ(X.left, V α) Γ(X.left, X.left.basicOpen r_α) r_α ^ k * f_α
      rw [← map_pow, mul_comm]; exact hg.symm
    have h_val_g : New.PointFn.ofSection g B (t ≫ ι_gen) =
        New.PointFn.ofSection (φ_α g) B (t ≫ ι_gen) := by
      change _ = New.PointFn.ofSection (X.left.presheaf.map (homOfLE (X.left.basicOpen_le r_α)).op g) B (t ≫ ι_gen)
      exact (New.PointFn.ofSection_map (X := X.left) g (homOfLE (X.left.basicOpen_le r_α)).op ht_bas).symm
    have h_val_f : New.PointFn.ofSection f_α B (t ≫ ι_gen) = s.val (chart α) B t := by
      rw [← hσ (chart α) B t (ht.mono (ι_gen.preimage_mono (h_le α)))]
      have h_res : New.PointFn.ofSection σ_res B t = New.PointFn.ofSection (σ (chart α)) B t := by
        dsimp only [σ_res]
        exact New.PointFn.ofSection_map (X := (genericFiber V' E' X.hom).left) (σ (chart α))
          (homOfLE (ι_gen.preimage_mono (h_le α) :
            ι_gen ⁻¹ᵁ V α ≤ (ℳ.pull (genericFiberι V' E' X.hom)).opens (chart α))).op ht
      rw [← h_res]
      have h_f : New.PointFn.ofSection f_α B (t ≫ ι_gen) = New.PointFn.ofSection σ_im B (t ≫ ι_gen) :=
        New.PointFn.ofSection_map (X := X.left) σ_im (eqToHom h_eq_op.symm).op ht_bas
      have h_pre_img : ι_gen ⁻¹ᵁ (ι_gen ''ᵁ ι_gen ⁻¹ᵁ V α) = ι_gen ⁻¹ᵁ V α :=
        Opens.ext (Set.preimage_image_eq _ ι_gen.isOpenEmbedding.injective)
      have h_iso := New.PointFn.ofSection_appLE ι_gen h_pre_img.ge σ_im ht
      have h_app : ι_gen.appLE (ι_gen ''ᵁ ι_gen ⁻¹ᵁ V α) (ι_gen ⁻¹ᵁ V α) h_pre_img.ge σ_im = σ_res := by
        rw [← ι_gen.appIso_hom' (ι_gen ⁻¹ᵁ V α)]
        exact Iso.hom_inv_id_apply _ _
      rw [h_f, ← h_iso, h_app]
    rw [h_val_g, hg_mul, New.PointFn.ofSection_eq ht_bas, map_mul, map_pow,
      ← New.PointFn.ofSection_eq ht_bas, ← New.PointFn.ofSection_eq ht_bas, h_val_f]
    rw [New.PointFn.ofSection_map (X := X.left) r_α (homOfLE (X.left.basicOpen_le r_α)).op ht_bas,
      New.PointFn.ofSection_map (X := X.left) r_top (homOfLE le_top : V α ⟶ ⊤).op ht_gen]
  choose k₀ g₀ hg₀ using h_clear
  let K₀ : ℕ := Finset.univ.sup k₀
  let r_α (α : Fin N) : Γ(X.left, V α) := X.left.presheaf.map (homOfLE le_top : V α ⟶ ⊤).op r_top
  let g (α : Fin N) : Γ(X.left, V α) := r_α α ^ (K₀ - k₀ α) * g₀ α
  refine ⟨K₀, ?_⟩
  refine exists_H0_of_local_sections V' E' X ℳ hV chart h_le
    (fun α ↦ New.PointFn.ofSection (g α)) (fun α ↦ New.PointFn.isRegularOn_ofSection _)
    ((algebraMap V' E' ϖ) ^ K₀ • s) fun α B t ht ↦ ?_
  have ht_gen : New.LandsIn (t ≫ ι_gen) (V α) := New.landsIn_preimage.1 ht
  have h_r : New.PointFn.ofSection r_top B (t ≫ ι_gen) =
      (Spec.preimage (t ≫ ι_gen ≫ X.hom)).hom ϖ := by
    change New.PointFn.ofSection (X.hom.appTop ((Scheme.ΓSpecIso (.of V')).inv ϖ)) B (t ≫ ι_gen) = _
    rw [New.PointFn.ofSection_appTop, Category.assoc t ι_gen X.hom]
    conv_lhs => rw [← Spec.map_preimage (t ≫ ι_gen ≫ X.hom)]
    exact New.PointFn.ofSection_ΓSpecIso_inv (B := .of V') _ ϖ
  have h_ϖ : (Spec.preimage (t ≫ ι_gen ≫ X.hom)).hom ϖ =
      (Spec.preimage (t ≫ (genericFiber V' E' X.hom).hom)).hom (algebraMap V' E' ϖ) := by
    rw [← Category.assoc, Category.assoc t ι_gen X.hom, (isPullback_genericFiber V' E' X.hom).w,
      ← Category.assoc, Spec.preimage_comp, Spec.preimage_map]; rfl
  have h_smul : ((algebraMap V' E' ϖ) ^ K₀ • s).val (chart α) B t =
      (New.PointFn.ofSection r_top B (t ≫ ι_gen)) ^ K₀ * s.val (chart α) B t := by
    rw [H0_smul (X := genericFiber V' E' X.hom), map_pow, h_r, h_ϖ]
  rw [h_smul, map_mul, Pi.mul_apply, Pi.mul_apply, New.PointFn.ofSection_eq ht_gen (r_α α ^ _),
    map_pow, ← New.PointFn.ofSection_eq ht_gen (r_α α),
    New.PointFn.ofSection_map (X := X.left) r_top (homOfLE le_top : V α ⟶ ⊤).op ht_gen,
    hg₀ α B t ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ α))]

lemma exists_div_uniformizer_of_specialFiber_eq_zero
    (V' E' : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    (X : Over (Spec (.of V'))) [Flat X.hom]
    [IsReduced (specialFiber V' X.hom).left]
    {κ : Type} (ℳ : New.LineBundle X.left κ)
    {ϖ : V'} (hϖ : Irreducible ϖ)
    {N : ℕ} {V : Fin N → X.left.Opens} (hV : TopologicalSpace.IsOpenCover V)
    (hV_aff : ∀ α, IsAffineOpen (V α)) (chart : Fin N → κ) (h_le : ∀ α, V α ≤ ℳ.opens (chart α))
    (sV : ℳ.H0 V') (hs_k : pullSpecial X ℳ sV = 0) :
    ∃ s' : ℳ.H0 V', ϖ • s' = sV := by
  let ι_k := specialFiberι V' X.hom
  let ι_gen := genericFiberι V' E' X.hom
  have : IsOpenImmersion ι_gen := isOpenImmersion_genericFiberι V' E' X.hom
  let r_top : Γ(X.left, ⊤) := X.hom.appTop ((Scheme.ΓSpecIso (.of V')).inv ϖ)
  have hϖ_max : maximalIdeal V' = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have h_ker := TauCeti.ker_specialFiberι_eq_ofIdealTop_span X.hom hϖ_max
  choose u hu using fun j : κ ↦ ((New.LineBundle.H0.isSection_val sV).1 j).exists_ofSection
  have h_div (α : Fin N) : ∃ v : Γ(X.left, V α),
      X.left.presheaf.map (homOfLE le_top : V α ⟶ ⊤).op r_top * v =
        X.left.presheaf.map (homOfLE (h_le α)).op (u (chart α)) := by
    let u_α : Γ(X.left, V α) := X.left.presheaf.map (homOfLE (h_le α)).op (u (chart α))
    let r_α : Γ(X.left, V α) := X.left.presheaf.map (homOfLE le_top : V α ⟶ ⊤).op r_top
    let W_k := ι_k ⁻¹ᵁ V α
    have : IsClosedImmersion ι_k := isClosedImmersion_specialFiberι V' X.hom
    have hWk_aff : IsAffineOpen W_k := (hV_aff α).preimage ι_k
    let R_k := Γ((specialFiber V' X.hom).left, W_k)
    let f_k : R_k := ι_k.app (V α) u_α
    have hf_nil : f_k ∈ nilradical R_k := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      rintro p hp
      have : p.IsPrime := hp
      let κp := p.ResidueField
      let t_p : Spec (.of κp) ⟶ (specialFiber V' X.hom).left :=
        Spec.map (CommRingCat.ofHom (algebraMap R_k κp)) ≫ hWk_aff.fromSpec
      have ht_p : New.LandsIn t_p W_k := New.landsIn_fromSpec hWk_aff _
      have ht_pull : New.LandsIn (t_p ≫ ι_k) (ℳ.opens (chart α)) :=
        (New.landsIn_preimage.1 ht_p).mono (h_le α)
      have h_val0 : New.PointFn.ofSection f_k (.of κp) t_p = 0 := by
        dsimp only [f_k, u_α]
        rw [ι_k.app_eq_appLE, New.PointFn.ofSection_appLE ι_k le_rfl _ ht_p,
          New.PointFn.ofSection_map (X := X.left) (u (chart α)) (homOfLE (h_le α)).op
            (New.landsIn_preimage.1 ht_p), hu (chart α) _ _ ht_pull]
        have h0 := congrArg (fun x ↦ x.val (chart α) (.of κp) t_p) hs_k
        change sV.val (chart α) (.of κp) (t_p ≫ ι_k) = 0 at h0
        exact h0
      rw [New.PointFn.ofSection_map_fromSpec hWk_aff] at h_val0
      change algebraMap (R_k ⧸ p) p.ResidueField (Ideal.Quotient.mk p f_k) = 0 at h_val0
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((injective_iff_map_eq_zero _).mp
        (IsFractionRing.injective (R_k ⧸ p) p.ResidueField) _ h_val0)
    have hf_zero : f_k = 0 := (mem_nilradical.mp hf_nil).eq_zero
    have hu_mem : u_α ∈ ι_k.ker.ideal ⟨V α, hV_aff α⟩ := by
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker]; exact hf_zero
    rw [h_ker] at hu_mem
    have h_id : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {r_top})).ideal ⟨V α, hV_aff α⟩ =
        Ideal.span {r_α} := by
      simp only [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]; rfl
    rw [h_id, Ideal.mem_span_singleton] at hu_mem
    rcases hu_mem with ⟨v, hv⟩; exact ⟨v, hv.symm⟩
  choose v hv using h_div
  have h_range : ι_gen.opensRange = X.left.basicOpen r_top :=
    Opens.ext ((Scheme.Hom.coe_opensRange ι_gen).trans
      (range_genericFiberι_eq_basicOpen V' E' X.hom hϖ))
  obtain ⟨s', hs'⟩ : ∃ s' : ℳ.H0 V',
      pullGeneric X ℳ s' = (algebraMap V' E' ϖ)⁻¹ • pullGeneric X ℳ sV := by
    refine exists_H0_of_local_sections V' E' X ℳ hV chart h_le
      (fun α ↦ New.PointFn.ofSection (v α)) (fun α ↦ New.PointFn.isRegularOn_ofSection _)
      ((algebraMap V' E' ϖ)⁻¹ • pullGeneric X ℳ sV) fun α B t ht ↦ ?_
    have ht_gen : New.LandsIn (t ≫ ι_gen) (V α) := New.landsIn_preimage.1 ht
    have ht_bas : New.LandsIn (t ≫ ι_gen) (X.left.basicOpen r_top) := by
      rw [← h_range, New.LandsIn]; intro z _; exact Set.mem_range_self (t z)
    have h_unit : IsUnit (New.PointFn.ofSection r_top B (t ≫ ι_gen)) :=
      (New.PointFn.landsIn_basicOpen New.landsIn_top r_top).1 ht_bas
    have h_r : New.PointFn.ofSection r_top B (t ≫ ι_gen) =
        (Spec.preimage (t ≫ (genericFiber V' E' X.hom).hom)).hom (algebraMap V' E' ϖ) := by
      change New.PointFn.ofSection (X.hom.appTop ((Scheme.ΓSpecIso (.of V')).inv ϖ)) B (t ≫ ι_gen) = _
      rw [New.PointFn.ofSection_appTop, Category.assoc t ι_gen X.hom]
      conv_lhs => rw [← Spec.map_preimage (t ≫ ι_gen ≫ X.hom)]
      rw [New.PointFn.ofSection_ΓSpecIso_inv, (isPullback_genericFiber V' E' X.hom).w,
        ← Category.assoc, Spec.preimage_comp, Spec.preimage_map]; rfl
    apply h_unit.mul_left_cancel
    conv_lhs =>
      rw [← New.PointFn.ofSection_map (X := X.left) r_top (homOfLE le_top : V α ⟶ ⊤).op ht_gen]
    change (New.PointFn.ofSection (X.left.presheaf.map (homOfLE le_top : V α ⟶ ⊤).op r_top) *
      New.PointFn.ofSection (v α)) B (t ≫ ι_gen) = _
    rw [← map_mul, hv α,
      New.PointFn.ofSection_map (X := X.left) (u (chart α)) (homOfLE (h_le α)).op ht_gen,
      hu (chart α) B (t ≫ ι_gen) (ht_gen.mono (h_le α))]
    change _ = _ * (((algebraMap V' E' ϖ)⁻¹ • pullGeneric X ℳ sV).val (chart α) B t)
    rw [H0_smul (X := genericFiber V' E' X.hom), pullGeneric, pullSections_apply_coe]
    change _ = _ * ((Spec.preimage (t ≫ (genericFiber V' E' X.hom).hom)).hom (algebraMap V' E' ϖ)⁻¹ *
      sV.val (chart α) B (t ≫ ι_gen))
    rw [h_r, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)), map_one, one_mul]
  refine ⟨s', ?_⟩
  have : IsSchemeTheoreticallyDominant ι_gen :=
    isSchemeTheoreticallyDominant_genericFiberι V' E' (IsFractionRing.injective V' E') X.hom
  apply (isSectionLift_pullSections (X := X) (X' := genericFiber V' E' X.hom)
    (algebraMap V' E') (isPullback_genericFiber V' E' X.hom).w rfl).injective
  change pullGeneric X ℳ (ϖ • s') = pullGeneric X ℳ sV
  rw [map_smulₛₗ, hs', ← mul_smul, mul_inv_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)), one_smul]

end Lib.AlgebraicGeometry.AbelianScheme
