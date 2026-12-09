module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Lib.HilbertModularForms.Silliman.ConstTerm.RMAlgebraicityAux
import Lib.Shimura.Uniformisation.AppellHumbert
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Appell–Humbert Picard-Class Finiteness for Conjugated RM Fibers

Proves `rm_appell_humbert_pic_finite_classes`: on the fixed uniformized complex fiber
`A₂ = X₂.fiber (X₂.ηU τ₂)`, any family of bundles `M_k = (X₂.fiberBundle (specMap (τ_k) ≫ X₂.ηU τ₂)).pull (ψ k).hom.left`
(for additive isomorphisms `ψ k`) satisfying `K_mult • (M k).picClass = K_mult • N₂.picClass`
(`K_mult ≠ 0`) falls into finitely many `Pic(A₂)`-classes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section AppellHumbertPicFinite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma appellHumbert_chi_zero
    {L : Submodule ℤ (RMComplexSpace F)} {B : ThetaTori.LatticeForm L}
    {χ : RMComplexSpace F → ℂ} (h : IsAppellHumbert B χ) : χ 0 = 1 := by
  have hs := h.semicharacter 0 (zero_mem _) 0 (zero_mem _)
  have hne : χ 0 ≠ 0 := fun h0 ↦ by
    have hn := h.norm_eq_one 0 (zero_mem _); rw [h0, norm_zero] at hn; exact zero_ne_one hn
  simp only [add_zero, riemannForm_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hs
  exact mul_left_cancel₀ hne (hs.symm.trans (mul_one _).symm)

omit [NumberField.IsTotallyReal F] in
private lemma appellHumbert_chi_eq_of_generators
    {L : Submodule ℤ (RMComplexSpace F)} {B₁ B₂ : ThetaTori.LatticeForm L}
    {χ₁ χ₂ : RMComplexSpace F → ℂ} (h₁ : IsAppellHumbert B₁ χ₁) (h₂ : IsAppellHumbert B₂ χ₂)
    (hrf : B₁.riemannForm = B₂.riemannForm) {S : Finset L}
    (hS : Submodule.span ℤ (S : Set L) = ⊤) (h_gen : ∀ s ∈ S, χ₁ s.1 = χ₂ s.1) :
    ∀ l ∈ L, χ₁ l = χ₂ l := by
  have h_neg (y : L) (hy : χ₁ y.1 = χ₂ y.1) : χ₁ (-y.1) = χ₂ (-y.1) := by
    have hs1 := h₁.semicharacter y.1 y.2 (-y.1) (neg_mem y.2)
    have hs2 := h₂.semicharacter y.1 y.2 (-y.1) (neg_mem y.2)
    rw [add_neg_cancel, appellHumbert_chi_zero h₁, hrf] at hs1
    rw [add_neg_cancel, appellHumbert_chi_zero h₂] at hs2
    have hne1 : χ₁ y.1 ≠ 0 := fun h0 ↦ by
      have hn := h₁.norm_eq_one y.1 y.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hmul : χ₁ y.1 * χ₁ (-y.1) = χ₂ y.1 * χ₂ (-y.1) :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) (hs1.symm.trans hs2)
    rw [hy] at hmul
    exact mul_left_cancel₀ (hy ▸ hne1) hmul
  let H_eq : Submodule ℤ L :=
    { carrier := {x : L | χ₁ x.1 = χ₂ x.1}
      zero_mem' := (appellHumbert_chi_zero h₁).trans (appellHumbert_chi_zero h₂).symm
      add_mem' := fun {x y} hx hy ↦ by
        change χ₁ (x.1 + y.1) = χ₂ (x.1 + y.1)
        rw [h₁.semicharacter x.1 x.2 y.1 y.2, h₂.semicharacter x.1 x.2 y.1 y.2, hx, hy, hrf]
      smul_mem' := fun c {x} hx ↦ by
        induction c using Int.induction_on with
        | zero =>
          simpa using (appellHumbert_chi_zero h₁).trans (appellHumbert_chi_zero h₂).symm
        | succ n ih =>
          rw [add_smul, one_smul]
          change χ₁ (((n : ℤ) • x).1 + x.1) = χ₂ (((n : ℤ) • x).1 + x.1)
          rw [h₁.semicharacter _ ((n : ℤ) • x).2 x.1 x.2,
            h₂.semicharacter _ ((n : ℤ) • x).2 x.1 x.2, ih, hx, hrf]
        | pred n ih =>
          rw [sub_smul, one_smul, sub_eq_add_neg]
          change χ₁ (((-n : ℤ) • x).1 + -x.1) = χ₂ (((-n : ℤ) • x).1 + -x.1)
          rw [h₁.semicharacter _ ((-n : ℤ) • x).2 (-x.1) (neg_mem x.2),
            h₂.semicharacter _ ((-n : ℤ) • x).2 (-x.1) (neg_mem x.2), ih, h_neg x hx, hrf] }
  have htop : (⊤ : Submodule ℤ L) ≤ H_eq := by
    rw [← hS, Submodule.span_le]
    exact fun s hs ↦ h_gen s hs
  intro l hl
  exact htop (Submodule.mem_top (x := (⟨l, hl⟩ : L)))

/-- On the uniformized complex fiber `A₂ = X₂.fiber (X₂.ηU τ₂)`, the Picard classes of bundles
`M_k := (X₂.fiberBundle (specMap (τ_map k) ≫ X₂.ηU τ₂)).pull (ψ k).hom.left` satisfying
`K_mult • (M k).picClass = K_mult • N₂.picClass` (`K_mult ≠ 0`) fall into finitely many
`Pic(A₂)`-classes. -/
theorem rm_appell_humbert_pic_finite_classes
    {P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₂ : ℕ} {e₂ : F} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₂ r₂ : ℕ} {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr₂_1 : 1 < r₂} {i₂ : ℕ}
    [Fintype (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))] [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) : O))
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr₂_1 i₂ ιO}
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr₂_1 i₂ ιO C₂)
    (τ₂ : HilbertHalfSpace F) {K : Subfield ℂ} {ι_idx : Type*}
    (τ_map : ι_idx → (ℂ ≃ₐ[K] ℂ))
    (ψ : ∀ k : ι_idx, X₂.fiber (X₂.ηU τ₂) ≅ X₂.fiber (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂))
    (hψ_add : ∀ k : ι_idx, IsAdditive (ψ k).hom)
    {K_mult : ℕ} (hK_mult : K_mult ≠ 0)
    (h_Kpic : ∀ k : ι_idx,
      K_mult • ((X₂.fiberBundle (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)).pull (ψ k).hom.left).picClass =
        K_mult • (X₂.fiberBundle (X₂.ηU τ₂)).picClass) :
    Set.Finite (Set.range fun k : ι_idx ↦
      ((X₂.fiberBundle (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)).pull (ψ k).hom.left).picClass) := by
  classical
  let A₂ := X₂.fiber (X₂.ηU τ₂)
  let u₂ := X₂.u τ₂
  let N₂ := X₂.fiberBundle (X₂.ηU τ₂)
  let B₂ : ThetaTori.LatticeForm u₂.lattice := rmAutomorphyForm e₂ (r₂ * r₂ * n₂) τ₂
  let χ₂ := rmMultiplier e₂ (r₂ * r₂ * n₂) τ₂
  let hθ₂ := X₂.u_theta τ₂
  have hN0 : r₂ * r₂ * n₂ ≠ 0 := mul_ne_zero (mul_ne_zero hr₂.pos.ne' hr₂.pos.ne') hn₂.pos.ne'
  have h_pos2 : IsPosRiemann B₂ := rmAutomorphyForm_isPosRiemann he₂.2.1 hN0 τ₂
  let M (k : ι_idx) := (X₂.fiberBundle (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)).pull (ψ k).hom.left
  have hM_emb (k : ι_idx) : (M k).IsProjEmbedding A₂.hom := by
    have h_eb := X₂.embeds.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U) (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)).isPullback
    have h_sq : IsPullback (ψ k).hom.left A₂.hom
        (X₂.fiber (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)).hom (𝟙 (Spec (.of ℂ))) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact (ψ k).hom.w⟩
    exact h_eb.of_isPullback h_sq
  have hM_par (k : ι_idx) : (M k).picClass.ParallelogramLaw := fun T u v ↦ by
    have : IsAdditive (ψ k).hom := hψ_add k
    have h_gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X₂.A_U)
      (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)
    have h_par_y : (X₂.fiberBundle (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)).picClass.ParallelogramLaw :=
      fun _ x y ↦ by
        simpa only [RMConcreteFamily.fiberBundle, h_gbc.atPoint_picClass_pull, map_add, map_sub,
          map_zero] using X₂.parallelogram (h_gbc.pointEquiv x) (h_gbc.pointEquiv y)
    have h_at (w : T ⟶ A₂) : (M k).picClass.atPoint w =
        (X₂.fiberBundle (specMap (τ_map k).toRingHom ≫ X₂.ηU τ₂)).picClass.atPoint (w ≫ (ψ k).hom) := by
      simp only [M, Pic.atPoint, ← Pic.pull_picClass, Pic.pull_comp, Over.comp_left]
    have h_add : (u + v) ≫ (ψ k).hom = u ≫ (ψ k).hom + v ≫ (ψ k).hom := add_comp u v (ψ k).hom
    have h_sub : (u - v) ≫ (ψ k).hom = u ≫ (ψ k).hom - v ≫ (ψ k).hom :=
      AddGrpObj.sub_comp u v (ψ k).hom
    have h_zero : (0 : T ⟶ A₂) ≫ (ψ k).hom = 0 := AddMonObj.zero_comp (ψ k).hom
    simpa only [h_at, h_add, h_sub, h_zero] using h_par_y (u ≫ (ψ k).hom) (v ≫ (ψ k).hom)
  choose B_k χ_k θ_k hθ_k hpos_k using fun k : ι_idx ↦ u₂.appell_humbert (hM_emb k) (hM_par k)
  have h_u_per (l : RMComplexSpace F) (hl : l ∈ u₂.lattice) (z : RMComplexSpace F) :
      atGeneric u₂.expMap (z + l) = atGeneric u₂.expMap z := by
    rw [atGeneric, atGeneric, map_add, (u₂.eq_zero_iff l).1 hl, add_zero]
  have h_riem_and_pow (k : ι_idx) :
      (B_k k).riemannForm = B₂.riemannForm ∧ ∀ l ∈ u₂.lattice, (χ_k k l / χ₂ l) ^ K_mult = 1 := by
    have hpow : ((M k).pow K_mult).picClass = (N₂.pow K_mult).picClass := by
      rw [picClass_pow, picClass_pow]; exact h_Kpic k
    obtain ⟨w, hw⟩ := picClass_eq_iff.mp hpow
    obtain ⟨h_r, h_c, -⟩ := (hθ_k k |>.pow K_mult).riemannForm_eq_of_isFrame (hθ₂.pow K_mult) hw
      (fun z ↦ (u₂.immersive z).1) h_u_per
    have h_rf : (B_k k).riemannForm = B₂.riemannForm := by
      refine LinearMap.ext₂ fun x y ↦ ?_
      have h1 : (K_mult : ℝ) * (B_k k).riemannForm x y = (K_mult : ℝ) * B₂.riemannForm x y := by
        have := congrArg (fun f : LinearMap.BilinForm ℝ (RMComplexSpace F) ↦ f x y) h_r
        simpa [map_nsmul, nsmul_eq_mul] using this
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hK_mult) h1
    refine ⟨h_rf, fun l hl ↦ ?_⟩
    have hχ₂_ne : χ₂ l ≠ 0 := fun h0 ↦ by
      have hn : ‖χ₂ l‖ = 1 := hθ₂.isAppellHumbert.norm_eq_one l hl
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero K_mult hχ₂_ne)]
    exact h_c l hl
  have : Module.Finite ℤ u₂.lattice := inferInstance
  obtain ⟨S_lat, hS_lat⟩ := Module.Finite.fg_top (R := ℤ) (M := u₂.lattice)
  let roots : Set ℂ := {z : ℂ | z ^ K_mult = 1}
  have hroots_fin : roots.Finite := by
    have hne : (Polynomial.X ^ K_mult - 1 : Polynomial ℂ) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℂ ↦ p.coeff K_mult) h0
      simp [Polynomial.coeff_one, hK_mult] at this
    refine (Polynomial.roots (Polynomial.X ^ K_mult - 1 : Polynomial ℂ)).toFinset.finite_toSet.subset ?_
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    exact hz
  let invar (k : ι_idx) : S_lat → roots :=
    fun s ↦ ⟨χ_k k s.1.1 / χ₂ s.1.1, (h_riem_and_pow k).2 s.1.1 s.1.2⟩
  have h_invar_fin : Finite (S_lat → roots) := by
    have : Finite roots := hroots_fin.to_subtype
    infer_instance
  have h_eq_of_invar (k₁ k₂ : ι_idx) (heq : invar k₁ = invar k₂) : (M k₁).picClass = (M k₂).picClass := by
    have h_char : ∀ l ∈ u₂.lattice, χ_k k₁ l = χ_k k₂ l :=
      appellHumbert_chi_eq_of_generators (hθ_k k₁).isAppellHumbert (hθ_k k₂).isAppellHumbert
        ((h_riem_and_pow k₁).1.trans (h_riem_and_pow k₂).1.symm) hS_lat fun s hs ↦ by
          have h_s := congrArg (fun f : S_lat → roots ↦ (f ⟨s, hs⟩).1) heq
          have hχ₂_ne : χ₂ s.1 ≠ 0 := fun h0 ↦ by
            have hn : ‖χ₂ s.1‖ = 1 := hθ₂.isAppellHumbert.norm_eq_one s.1 s.2
            rw [h0, norm_zero] at hn; exact zero_ne_one hn
          exact (div_left_inj₀ hχ₂_ne).mp h_s
    let n_tors := Nat.card (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))
    have hn_tors : n_tors ≠ 0 := by
      obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P₂ he₂ hN0 τ₂
      rw [show n_tors = Nat.card (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) from rfl,
        ← Nat.card_congr e1.toEquiv, card_rmDualTorsion P₂ he₂ hN0 τ₂]
      exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hN0) (odd_polDegree_of_isOddPolChoice he₂).pos.ne')
    have h_dual_eq : (B_k k₁).dualLattice = rmDualLattice P₂ e₂ (r₂ * r₂ * n₂) τ₂ := by
      ext v
      have hrf := (h_riem_and_pow k₁).1
      change (∀ l ∈ u₂.lattice, ∃ n : ℤ, (B_k k₁).riemannForm v l = n) ↔
        v ∈ rmDualLattice P₂ e₂ (r₂ * r₂ * n₂) τ₂
      rw [hrf, X₂.u_lattice τ₂]; rfl
    have h_tors_lift : ∀ a ∈ (B_k k₁).dualLattice,
        n_tors • a ∈ u₂.lattice ∧ ∃ Φ : Module.End ℂ ((M k₁).H0 ℂ),
          IsTranslationLift (M k₁) (u₂.expMap a) Φ := by
      have : IsAdditive (ψ k₁).hom := hψ_add k₁
      have h_inv_add : IsAdditive (ψ k₁).inv := isAdditive_of_universal <| (cancel_mono (ψ k₁).hom).1 <| by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, add_comp,
          Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.comp_id]
      let y₁ := specMap (τ_map k₁).toRingHom ≫ X₂.ηU τ₂
      obtain ⟨_, h_th⟩ := exists_rm_isThetaStructure P₂ he₂ hn₂ hr₂ hr₂_1 i₂ ιO hT₂ X₂ y₁
        (isGroupBaseChange_counit (O := 𝓞 F) y₁)
      let p_iso := X₂.fiberMap (rfl : specMap (τ_map k₁).toRingHom ≫ X₂.ηU τ₂ = y₁)
      have h_gbc_p := rmConcreteFamily_fiberMap_isGroupBaseChange X₂
        (rfl : specMap (τ_map k₁).toRingHom ≫ X₂.ηU τ₂ = y₁)
      let pt (ω : RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₂ :=
        (isGroupBaseChange_counit (O := 𝓞 F) y₁).pullSection (X₂.dualLevelSections ω) ≫ (ψ k₁).inv
      have hpt_inj : Function.Injective pt := fun ω₁ ω₂ hω ↦ by
        have h1 := (cancel_mono (ψ k₁).inv).1 hω
        have h2 := congrArg h_gbc_p.pointEquiv h1
        let σ_over : (Over.map (specMap (τ_map k₁).toRingHom)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶
            𝟙_ (Over (Spec (.of ℂ))) :=
          Over.homMk (specMap (τ_map k₁).toRingHom) (by simp)
        have h_eq (ω) : h_gbc_p.pointEquiv ((isGroupBaseChange_counit (O := 𝓞 F) y₁).pullSection
            (X₂.dualLevelSections ω)) =
            σ_over ≫ (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).pullSection
              (X₂.dualLevelSections ω) := by
          apply (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).pointEquiv.injective
          apply OverMorphism.ext
          have hl : p_iso.left ≫ (X₂.toFamily (X₂.ηU τ₂)).left = (X₂.toFamily y₁).left :=
            (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).isPullback.lift_fst _ _ _
          change ((isGroupBaseChange_counit (O := 𝓞 F) y₁).pullSection
              (X₂.dualLevelSections ω)).left ≫ p_iso.left ≫ (X₂.toFamily (X₂.ηU τ₂)).left =
            specMap (τ_map k₁).toRingHom ≫
              ((isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).pullSection
                (X₂.dualLevelSections ω)).left ≫ (X₂.toFamily (X₂.ηU τ₂)).left
          rw [hl, (isGroupBaseChange_counit (O := 𝓞 F) y₁).pullSection_comp,
            (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).pullSection_comp, ← Category.assoc]
        rw [h_eq, h_eq] at h2
        have h_iso_spec : IsIso (specMap (τ_map k₁).toRingHom) :=
          ⟨⟨specMap (τ_map k₁).symm.toRingHom,
            by
              rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
              convert Spec.map_id (CommRingCat.of ℂ)
              apply CommRingCat.hom_ext; ext x; exact (τ_map k₁).apply_symm_apply x,
            by
              rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
              convert Spec.map_id (CommRingCat.of ℂ)
              apply CommRingCat.hom_ext; ext x; exact (τ_map k₁).symm_apply_apply x⟩⟩
        have : IsIso σ_over :=
          (Over.isoMk (asIso (specMap (τ_map k₁).toRingHom)) (by simp) :
            (Over.map (specMap (τ_map k₁).toRingHom)).obj (𝟙_ _) ≅ 𝟙_ _).isIso_hom
        have h3 := (cancel_epi σ_over).1 h2
        have h_at (ω) : (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).pullSection
            (X₂.dualLevelSections ω) = u₂.expMap (rmLevelLift P₂ e₂ (r₂ * r₂ * n₂) τ₂ ω) := by
          apply (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).pointEquiv.injective
          have hM0 : r₂ ^ i₂ * (r₂ * r₂ * n₂) ≠ 0 := mul_ne_zero (pow_ne_zero i₂ hr₂.pos.ne') hN0
          let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P₂ e₂ (dvd_mul_left _ _) hM0).choose
          have hdiff : rmLevelLift P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)) τ₂ (ι_lvl ω) -
              rmLevelLift P₂ e₂ (r₂ * r₂ * n₂) τ₂ ω ∈ u₂.lattice := by
            rw [X₂.u_lattice τ₂,
              (exists_addMonoidHom_rmLevelIndexMap P₂ e₂ (dvd_mul_left _ _) hM0).choose_spec.1]
            exact rmLevelLift_rmLevelIndexMap_sub_mem P₂ e₂ (dvd_mul_left _ _) hM0 τ₂ ω
          have hexp : u₂.expMap (rmLevelLift P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)) τ₂ (ι_lvl ω)) =
              u₂.expMap (rmLevelLift P₂ e₂ (r₂ * r₂ * n₂) τ₂ ω) :=
            sub_eq_zero.mp (by rw [← map_sub, ← u₂.eq_zero_iff]; exact hdiff)
          rw [← hexp, ← X₂.σ_at (ι_lvl ω) τ₂]
          apply OverMorphism.ext
          simpa [IsGroupBaseChange.pointEquiv_apply, RMConcreteFamily.dualLevelSections] using
            (isGroupBaseChange_counit (O := 𝓞 F) (X₂.ηU τ₂)).pullSection_comp (X₂.dualLevelSections ω)
        rw [h_at, h_at] at h3
        have hsub : rmLevelLift P₂ e₂ (r₂ * r₂ * n₂) τ₂ ω₁ -
            rmLevelLift P₂ e₂ (r₂ * r₂ * n₂) τ₂ ω₂ ∈ rmLattice P₂ τ₂ := by
          rw [← X₂.u_lattice τ₂]
          exact (u₂.eq_zero_iff _).mpr (by rw [map_sub, h3, sub_self])
        exact (rmLevelLift_sub_mem_iff P₂ e₂ (r₂ * r₂ * n₂) τ₂ ω₁ ω₂).mp hsub
      have hpt_lift (ω : RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) :
          (M k₁).picClass = (M k₁).picClass.pull (translation (pt ω)).left := by
        obtain ⟨Φ, hΦ, -⟩ := h_th.theta_law 1 ω
        have hcls := hΦ.picClass_eq
        simp only [Units.val_one, one_zsmul, Category.id_comp] at hcls
        have hconj : (translation (pt ω)).left ≫ (ψ k₁).hom.left =
            (ψ k₁).hom.left ≫ (translation ((isGroupBaseChange_counit (O := 𝓞 F) y₁).pullSection
              (X₂.dualLevelSections ω))).left := by
          rw [← Over.comp_left, ← Over.comp_left]; congr 1
          dsimp only [pt]
          rw [translation, translation, add_comp, comp_add, Category.id_comp, Category.comp_id,
            Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
            ← Category.assoc (ψ k₁).hom, toUnit_unique ((ψ k₁).hom ≫ toUnit _) (toUnit A₂)]
        dsimp only [M]
        rw [← Pic.pull_picClass, ← Pic.pull_comp, hconj, Pic.pull_comp]
        exact congrArg (Pic.pull (ψ k₁).hom.left) hcls
      have hpt_mem (ω : RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) :
          ∃ a ∈ rmDualLattice P₂ e₂ (r₂ * r₂ * n₂) τ₂, u₂.expMap a = pt ω := by
        obtain ⟨a, ha⟩ := u₂.surjective (pt ω)
        refine ⟨a, h_dual_eq ▸ ?_, ha⟩
        obtain ⟨w, hw⟩ := picClass_eq_iff.mp (hpt_lift ω)
        have h_tr := (hθ_k k₁).pull_translate (a := a) (f := (translation (pt ω)).left) fun z ↦ by
          rw [← ha, u₂.atGeneric_add a]
        obtain ⟨-, hχ_eq, -⟩ := (hθ_k k₁).riemannForm_eq_of_isFrame h_tr hw
          (fun z ↦ (u₂.immersive z).1) h_u_per
        intro l hl
        have hne : χ_k k₁ l ≠ 0 := fun h0 ↦ by
          have hn := (hθ_k k₁).isAppellHumbert.norm_eq_one l hl; simp [h0] at hn
        have hph : (B_k k₁).riemannPhase l a = 1 :=
          mul_left_cancel₀ hne (by simpa using (hχ_eq l hl).symm)
        rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, Complex.exp_eq_one_iff] at hph
        obtain ⟨n, hn⟩ := hph
        have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        have h' : ((B_k k₁).riemannForm l a : ℂ) = (n : ℂ) :=
          mul_left_cancel₀ hpi (by simpa [mul_assoc, mul_comm, mul_left_comm] using hn)
        have hreal : (B_k k₁).riemannForm l a = (n : ℝ) := by exact_mod_cast h'
        exact ⟨-n, by rw [riemannForm_swap, hreal, Int.cast_neg]⟩
      let Q := rmDualTorsion P₂ e₂ (r₂ * r₂ * n₂) τ₂
      have hQ_card : Nat.card Q = n_tors := by
        obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P₂ he₂ hN0 τ₂
        exact Nat.card_congr e1.toEquiv
      choose a_of ha_mem ha_exp using hpt_mem
      let toQ (ω : RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) : Q :=
        QuotientAddGroup.mk ⟨a_of ω, ha_mem ω⟩
      have htoQ_inj : Function.Injective toQ := fun ω₁ ω₂ h ↦ hpt_inj <| by
        rw [← ha_exp ω₁, ← ha_exp ω₂]
        have hdiff : a_of ω₂ - a_of ω₁ ∈ u₂.lattice := by
          rw [X₂.u_lattice τ₂]
          have hq : -a_of ω₁ + a_of ω₂ ∈ rmLattice P₂ τ₂ := (QuotientAddGroup.eq).mp h
          simpa [sub_eq_add_neg, add_comm] using hq
        exact (sub_eq_zero.mp (by rw [← map_sub, (u₂.eq_zero_iff _).mp hdiff])).symm
      have : Finite Q := Nat.finite_of_card_ne_zero (hQ_card ▸ hn_tors)
      let : Fintype Q := Fintype.ofFinite Q
      have htoQ_surj : Function.Surjective toQ :=
        ((Fintype.bijective_iff_injective_and_card toQ).mpr
          ⟨htoQ_inj, by simpa [n_tors, Nat.card_eq_fintype_card] using hQ_card.symm⟩).2
      intro a ha
      have ha' : a ∈ rmDualLattice P₂ e₂ (r₂ * r₂ * n₂) τ₂ := h_dual_eq ▸ ha
      refine ⟨X₂.u_lattice τ₂ ▸ card_rmLevelIndex_nsmul_mem_rmLattice P₂ he₂ hN0 τ₂ ha', ?_⟩
      obtain ⟨ω, hω⟩ := htoQ_surj (QuotientAddGroup.mk ⟨a, ha'⟩)
      have hdiff : a - a_of ω ∈ u₂.lattice := by
        rw [X₂.u_lattice τ₂]
        have hq : -a_of ω + a ∈ rmLattice P₂ τ₂ := (QuotientAddGroup.eq).mp hω
        simpa [sub_eq_add_neg, add_comm] using hq
      have hexp : u₂.expMap a = pt ω := by
        rw [← ha_exp ω]
        exact sub_eq_zero.mp (by rw [← map_sub, (u₂.eq_zero_iff _).mp hdiff])
      rw [hexp]
      exact exists_isSectionLift (translation (pt ω)) (hpt_lift ω)
    have : IsPosRiemann (B_k k₁) := hpos_k k₁
    exact picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char u₂ (hM_emb k₂) (hM_par k₁) (hM_par k₂)
      (hθ_k k₁) (hθ_k k₂) ((h_riem_and_pow k₁).1.trans (h_riem_and_pow k₂).1.symm) h_char hn_tors
      h_tors_lift
  have h_fin_img : (Set.range fun f : Set.range invar ↦ (M f.2.choose).picClass).Finite :=
    Set.finite_range _
  refine h_fin_img.subset ?_
  rintro _ ⟨k, rfl⟩
  have hk_mem : invar k ∈ Set.range invar := ⟨k, rfl⟩
  exact ⟨⟨invar k, hk_mem⟩, h_eq_of_invar _ k hk_mem.choose_spec⟩

end AppellHumbertPicFinite

end Lib.HilbertModularForms.Silliman.ConstTerm
