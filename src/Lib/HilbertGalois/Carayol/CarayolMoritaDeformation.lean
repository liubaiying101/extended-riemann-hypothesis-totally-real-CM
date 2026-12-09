module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
public import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.General.Geometry.SerreTheorem
import Lib.Shimura.Deformation.TangentCount
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# `𝒪_B`-Morita Drinfeld lifting & Carayol deformation tangent bound `finrank k M ≤ 1`

Proves the `d = 1` first-order deformation building blocks for Carayol's `4g`-dimensional `𝒪_B`-PEL
moduli scheme over a good-reduction ring `R ⊆ E_d` (100% PEL-free, zero `New.PEL E`):
* infinitesimal points of `A` over `k[ε]` vanishing mod `ε` are killed by `ringChar k`,
* Drinfeld's lifting lemma lifts `c ∈ 𝓞 E_d` across `Spec k ↪ Spec k[ε]` on smooth abelian schemes,
* counting points of the rank-`2`, dim-`1` Morita factor `e₁₁ A[wE]` bounds every deformation
  without constant directions by **`Module.finrank k M ≤ 1`** (using PEL-free `TangentCount` lemmas!).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField DualNumber TrivSqZeroExt Module
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section MoritaDeformation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private structure IsReductionModEps {k : Type} [Field k] {C B : CommRingCat}
    (s : Spec C ⟶ Spec (CommRingCat.of (TrivSqZeroExt k k)))
    (ψ : C ⟶ B) (b : Spec B ⟶ Spec (CommRingCat.of k)) : Prop where
  comp_eq : Spec.map ψ ≫ s = b ≫ New.Variety.sqZeroReduction k k
  isSqZeroExt : New.IsSqZeroExt ψ
  eq_zero_iff_dvd : ∀ a : C, ψ a = 0 ↔ Spec.preimage s ε ∣ a
  exists_factor : ∀ {B' : CommRingCat} {t : Spec B' ⟶ Spec C}
    {b' : Spec B' ⟶ Spec (CommRingCat.of k)},
    t ≫ s = b' ≫ New.Variety.sqZeroReduction k k → ∃ l : Spec B' ⟶ Spec B, l ≫ Spec.map ψ = t

private lemma exists_isReductionModEps {k : Type} [Field k] {C : CommRingCat}
    (s : Spec C ⟶ Spec (CommRingCat.of (TrivSqZeroExt k k))) :
    ∃ (B : CommRingCat) (ψ : C ⟶ B) (b : Spec B ⟶ Spec (CommRingCat.of k)),
      IsReductionModEps s ψ b := by
  let π := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {Spec.preimage s ε}))
  have h_sq : New.IsSqZeroExt π := by
    refine ⟨Ideal.Quotient.mk_surjective, ?_⟩
    simp +contextual [π, Ideal.Quotient.eq_zero_iff_dvd, dvd_def,
      mul_mul_mul_comm _ _ (Spec.preimage s ε), ← map_mul]
  refine ⟨_, π, Spec.map (CommRingCat.ofHom (algebraMap k _) ≫ Spec.preimage s ≫ π), ?_, h_sq,
    Ideal.Quotient.eq_zero_iff_dvd _, fun {B' t b'} h_t ↦ ?_⟩
  · apply Spec.homEquiv.injective
    aesop
  · have h_eps : Spec.preimage t (Spec.preimage s ε) = 0 :=
      calc Spec.preimage t (Spec.preimage s ε)
        _ = Spec.preimage (t ≫ s) ε := by simp
        _ = Spec.preimage (b' ≫ New.Variety.sqZeroReduction k k) ε := by rw [h_t]
        _ = 0 := by simp
    rw [← Spec.map_preimage t]
    exact New.Variety.le_ker_iff_factors.mp ((Ideal.span_singleton_le_iff_mem _).mpr h_eps)

/-- Over a field `k`, if `A → Spec k[ε]` is a smooth `4g`-dimensional commutative group scheme
and `y : T ⟶ A` vanishes on every affine `k`-point over the closed point `Spec k ↪ Spec k[ε]`,
then `ringChar k • y = 0`. -/
theorem carayol_infinitesimal_ringChar_smul_eq_zero {k : Type} [Field k]
    {A : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} [New.AddObj A]
    (hsmooth : SmoothOfRelativeDimension (carayolAbelianDim F) A.hom)
    {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y : T ⟶ A)
    (hy_zero : ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
      (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
      t ≫ y = 0) :
    ringChar k • y = 0 := by
  let _ := ‹NumberField.IsTotallyReal F›
  let _ := ‹Algebra F New.Ω›
  refine Over.OverMorphism.ext (T.left.affineCover.hom_ext _ _ fun i ↦ ?_)
  let U := T.left.affineCover.X i
  let e : Spec Γ(U, ⊤) ⟶ U := U.isoSpec.inv
  let t : Spec Γ(U, ⊤) ⟶ T.left := e ≫ T.left.affineCover.f i
  obtain ⟨B, ψ, b, h_over, h_sq, -⟩ := exists_isReductionModEps (t ≫ T.hom)
  let τ : Over.mk (t ≫ T.hom) ⟶ T := Over.homMk t
  have h_tiny : New.IsInfinitesimal ψ (τ ≫ y) := by
    let f : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T :=
      (Over.homMk (Spec.map ψ) h_over : _ ⟶ Over.mk (t ≫ T.hom)) ≫ τ
    let g : Over.mk (Spec.map ψ ≫ t ≫ T.hom) ⟶
        (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) :=
      Over.homMk (𝟙 _) (by simpa using h_over.symm)
    have h_comp : (Over.homMk (Spec.map ψ) rfl :
        Over.mk (Spec.map ψ ≫ t ≫ T.hom) ⟶ Over.mk (t ≫ T.hom)) ≫ τ = g ≫ f :=
      Over.OverMorphism.ext (by simp [f, g])
    change (Over.homMk (Spec.map ψ) rfl :
        Over.mk (Spec.map ψ ≫ t ≫ T.hom) ⟶ Over.mk (t ≫ T.hom)) ≫ (τ ≫ y) = 0
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ y) h_comp).trans <|
        (Category.assoc g f y).trans <|
          (congrArg (g ≫ ·) (hy_zero B b f)).trans (AddMonObj.comp_zero g)
  have h_char : ((ringChar k : ℕ) : Γ(U, ⊤)) = 0 :=
    New.Variety.natCast_eq_zero_of_over_charP
      (t ≫ T.hom ≫ (New.specOver k (TrivSqZeroExt k k)).hom)
  have h_kill : ringChar k • (τ ≫ y) = 0 :=
    h_tiny.nsmul_eq_zero hsmooth (Over.mkIdTerminal.from _) h_char
  have h_eq : t ≫ (ringChar k • y).left = t ≫ (0 : T ⟶ A).left := by
    change (τ ≫ (ringChar k • y)).left = (τ ≫ 0).left
    rw [New.comp_nsmul, h_kill, AddMonObj.comp_zero]
  exact (cancel_epi e).mp (by simpa [t, Category.assoc] using h_eq)

/-- **Drinfeld lifting for Carayol `𝒪_B`-abelian schemes over `k[ε]`**: if `A, A'` are smooth
`4g`-dimensional abelian schemes over `k[ε]` reducing to the same `A₀` over `k`, and `c ∈ 𝓞 E_d`
kills every point of `A'` vanishing mod `ε`, then multiplication by `c` on `A₀` lifts to an
additive homomorphism `G : A ⟶ A'`. -/
theorem carayol_drinfeld_lift {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {k : Type} [Field k]
    {A₀ : Over (Spec (CommRingCat.of k))}
    {A A' : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    [New.IsAbelianScheme A₀] [New.IsAbelianScheme A] [New.IsAbelianScheme A']
    [New.ModuleObj (𝓞 (cmCompositum F d)) A₀]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A] [New.ModuleObj (𝓞 (cmCompositum F d)) A']
    (hsmooth' : SmoothOfRelativeDimension (carayolAbelianDim F) A'.hom)
    {q : (Over.map (New.Variety.sqZeroReduction k k)).obj A₀ ⟶ A}
    {q' : (Over.map (New.Variety.sqZeroReduction k k)).obj A₀ ⟶ A'}
    (hq : New.IsGroupBaseChange (New.Variety.sqZeroReduction k k) q)
    (hq' : New.IsGroupBaseChange (New.Variety.sqZeroReduction k k) q')
    (c : 𝓞 (cmCompositum F d))
    (hc : ∀ (T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))) (y : T ⟶ A'),
      (∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
        (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
        t ≫ y = 0) →
      c • y = 0) :
    ∃ G : A ⟶ A', New.IsAdditive G ∧ q ≫ G = c • q' := by
  let _ := ‹NumberField.IsTotallyReal F›
  let AgreeModEps {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
      (y' : T ⟶ A') (y : T ⟶ A) : Prop :=
    ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
        (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
      hq'.pointEquiv.symm (t ≫ y') = hq.pointEquiv.symm (t ≫ y)
  have hred_closed : IsClosedImmersion (New.Variety.sqZeroReduction k k) := by
    let I := RingHom.ker (fstHom k k k).toRingHom
    let e := RingHom.quotientKerEquivOfSurjective
      (show Function.Surjective (fstHom k k k).toRingHom from fst_surjective)
    have h_fac : New.Variety.sqZeroReduction k k =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    rw [h_fac]
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
      (IsClosedImmersion.Spec_iff).mpr ⟨I, Iso.refl _, rfl⟩
    have : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
      rw [show CommRingCat.ofHom e.toRingHom = e.toCommRingCatIso.hom from rfl]
      infer_instance
    exact IsClosedImmersion.comp _ _
  have hq_closed : IsClosedImmersion q.left :=
    MorphismProperty.of_isPullback hq.isPullback.flip hred_closed
  have hq_surj : Surjective q.left :=
    MorphismProperty.of_isPullback hq.isPullback.flip New.isSqZeroExt_fstHom.surjective_specMap
  have hq_bij : Function.Bijective q.left :=
    ⟨hq_closed.isClosedEmbedding.injective, hq_surj.surj⟩
  have hq_open_img : ∀ W : A₀.left.Opens, IsOpen (q.left '' (W : Set A₀.left)) := fun W ↦ by
    rw [← isClosed_compl_iff, ← Set.image_compl_eq hq_bij]
    exact hq_closed.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl
  have h_cover_piece : ∀ a : A.left, ∃ (C : CommRingCat) (j : Spec C ⟶ A.left)
      (V : A'.left.Opens) (z : Fin (carayolAbelianDim F) → Γ(A'.left, V)),
      IsOpenImmersion j ∧ a ∈ Set.range j ∧ New.IsEtaleChart A'.hom V z ∧
        Set.range j ⊆ q.left '' (q'.left ⁻¹' (V : Set A'.left)) := by
    intro a
    obtain ⟨a₀, rfl⟩ := hq_bij.surjective a
    obtain ⟨V, z, ha₀, hV⟩ := New.exists_isEtaleChart (q'.left a₀) hsmooth'
    let U : A.left.Opens := ⟨q.left '' (q'.left ⁻¹' (V : Set A'.left)),
      hq_open_img (q'.left ⁻¹ᵁ V)⟩
    obtain ⟨C, j, hj_open, hj_mem, hj_sub⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (x := q.left a₀) (U := U) ⟨a₀, ha₀, rfl⟩
    exact ⟨C, j, V, z, hj_open, hj_mem, hV, hj_sub⟩
  choose C j V z hj_open hj_mem hV hj_sub using h_cover_piece
  have h_total : ∀ a : A.left, ∃ y' : Over.mk (j a ≫ A.hom) ⟶ A',
      AgreeModEps y' ((Over.mk (j a ≫ A.hom)).homMk (j a)) := by
    intro a
    obtain ⟨B, ψ, b, h_sq, hψ, -, h_fac⟩ := exists_isReductionModEps (j a ≫ A.hom)
    let j_red : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ A :=
      Over.homMk (Spec.map ψ ≫ j a) (by rw [Category.assoc, h_sq]; rfl)
    let j₀ : Over.mk b ⟶ A₀ := hq.pointEquiv.symm j_red
    have hj₀_q : j₀.left ≫ q.left = Spec.map ψ ≫ j a := by
      have h := congrArg CommaMorphism.left (hq.pointEquiv.apply_symm_apply j_red)
      rw [New.IsGroupBaseChange.pointEquiv_apply] at h
      exact h
    have hj₀_lands : New.LandsIn (j₀.left ≫ q'.left) (V a) := fun x _ ↦ by
      have hx : q.left (j₀.left x) ∈ Set.range (j a) := by
        have := congrArg (fun f : Spec B ⟶ A.left ↦ f x) hj₀_q
        exact ⟨Spec.map ψ x, this.symm⟩
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := hj_sub a hx
      change q'.left (j₀.left x) ∈ (V a : Set A'.left)
      rw [hq_bij.injective hy₀_eq.symm]
      exact hy₀
    have hj₀_base : (j₀.left ≫ q'.left) ≫ A'.hom = Spec.map ψ ≫ (j a ≫ A.hom) := by
      rw [Category.assoc, q'.w]
      dsimp only [Over.map_obj_hom]
      rw [← Category.assoc, j₀.w]
      change b ≫ New.Variety.sqZeroReduction k k = Spec.map ψ ≫ j a ≫ A.hom
      rw [← h_sq]
    obtain ⟨l, hl⟩ := hψ.coe_surjective.comp_left
      ((fun s ↦ New.PointFn.ofSection s B (j₀.left ≫ q'.left)) ∘ z a)
    obtain ⟨y, ⟨hy_red, -⟩, -⟩ := hV a (j₀.left ≫ q'.left) l hj₀_lands hj₀_base hl
    let y' : Over.mk (j a ≫ A.hom) ⟶ A' := Over.homMk y.left y.w
    refine ⟨y', fun B' b' t ↦ ?_⟩
    obtain ⟨k', hk'⟩ := h_fac t.w
    have hk'_b : k' ≫ b = b' := (cancel_mono (New.Variety.sqZeroReduction k k)).mp <| by
      rw [Category.assoc, ← h_sq, ← Category.assoc, hk']
      exact t.w
    let t₀ : Over.mk b' ⟶ A₀ := Over.homMk (k' ≫ j₀.left) (by
      rw [Category.assoc, j₀.w]
      exact hk'_b)
    have ht₀_y' : hq'.pointEquiv t₀ = t ≫ y' := Over.OverMorphism.ext <| by
      change (k' ≫ j₀.left) ≫ q'.left = t.left ≫ y'.left
      rw [Category.assoc, ← hy_red, ← Category.assoc, hk']
      rfl
    have ht₀_j : hq.pointEquiv t₀ = t ≫ (Over.mk (j a ≫ A.hom)).homMk (j a) :=
      Over.OverMorphism.ext <| by
        change (k' ≫ j₀.left) ≫ q.left = t.left ≫ j a
        rw [Category.assoc, hj₀_q, ← Category.assoc, hk']
    rw [← ht₀_y', ← ht₀_j, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have h_nat : ∀ {T' T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
      {y' : T ⟶ A'} {y : T ⟶ A} (g : T' ⟶ T),
      AgreeModEps y' y → AgreeModEps (g ≫ y') (g ≫ y) :=
    fun g h_agree B b t ↦ by simpa only [Category.assoc] using h_agree B b (t ≫ g)
  have h_sub : ∀ {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
      {y₁' y₂' : T ⟶ A'} {y₁ y₂ : T ⟶ A},
      AgreeModEps y₁' y₁ → AgreeModEps y₂' y₂ → AgreeModEps (y₁' - y₂') (y₁ - y₂) := by
    intro T y₁' y₂' y₁ y₂ h₁ h₂ B b t
    simp only [AddGrpObj.comp_sub, map_sub, h₁ B b t, h₂ B b t]
  have h_ker : ∀ {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y' : T ⟶ A'),
      AgreeModEps y' 0 → y' ≫ (c • 𝟙 A') = 0 := by
    intro T y' h_agree
    have hc_y' : c • y' = 0 := hc T y' fun B b t ↦ by
      have h0 := h_agree B b t
      rw [AddMonObj.comp_zero, map_zero, LinearEquiv.symm_apply_eq, map_zero] at h0
      exact h0
    simpa [New.ModuleObj.comp_smul] using hc_y'
  have h_cover : Presieve.ofArrows (fun a ↦ Spec (C a)) j ∈
      Scheme.fpqcPrecoverage A.left :=
    Scheme.zariskiPrecoverage_le_fpqcPrecoverage _
      ((Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨fun a ↦ ⟨a, hj_mem a⟩, hj_open⟩)
  obtain ⟨G, hG_add, hG⟩ := New.Variety.exists_hom_of_rel (c • 𝟙 A') AgreeModEps
    h_nat h_sub h_ker (.ofArrows _ j) h_cover fun _ _ ⟨a⟩ ↦ h_total a
  have h_incl : AgreeModEps (T := (Over.map (New.Variety.sqZeroReduction k k)).obj A₀) q' q := by
    intro B b t
    have ht_w : t.left ≫ A₀.hom = b := (cancel_mono (New.Variety.sqZeroReduction k k)).mp t.w
    let t₀ : Over.mk b ⟶ A₀ := Over.homMk t.left ht_w
    have ht₀_q' : hq'.pointEquiv t₀ = t ≫ q' := Over.OverMorphism.ext rfl
    have ht₀_q : hq.pointEquiv t₀ = t ≫ q := Over.OverMorphism.ext rfl
    rw [← ht₀_q', ← ht₀_q, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine ⟨G, hG_add, ?_⟩
  simpa [New.ModuleObj.comp_smul] using hG _ q' q h_incl

/-- **Carayol Morita `d = 1` tangent bound** (Carayol `𝒪_B`-version of
`TangentCount.finrank_le_of_placeTorsion` at `n = 2`): given a finite flat rank-`q²`, dim-`1`
Morita summand `e₁₁ A[wE]` over `k` with local ring `B = k[τ]` (`τ ^ N = 0`, `q² = N * |e₁₁(k)|`),
any `k`-vector space `M` separated by natural `x₀.baseHom`-semilinear maps `f C : e₁₁(C) → (M → C)`
vanishing on `k[ε]`-tangent vectors satisfies **`Module.finrank k M ≤ 1`**. -/
theorem carayol_morita_finrank_tangent_le_one {E : Type} [Field E] [NumberField E]
    {k : Type} [Field k] [IsAlgClosed k]
    (ρ₀ : 𝓞 E →+* k) (hker : RingHom.ker ρ₀ ≠ ⊥)
    {M : Type*} [AddCommGroup M] [Module k M]
    {T : Type} [AddCommGroup T] [Module (𝓞 E) T] [Finite T]
    (hT_kill : ∀ a ∈ RingHom.ker ρ₀, ∀ x : T, a • x = 0)
    {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B]
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} {N : ℕ}
    (hN_eq : Nat.card (𝓞 E ⧸ RingHom.ker ρ₀) ^ 2 = N * Nat.card T)
    (hτ_fst : (s τ).fst = 0) (hτ_snd : (s τ).snd ≠ 0) (hτ_pow : τ ^ N = 0)
    (hτ_dvd : ∀ b : B, (s b).fst = 0 → τ ∣ b)
    (f₀ : T →ₛₗ[ρ₀] M →ₗ[k] k) (fu : M →ₗ[k] B)
    (hfu_tan : ∀ l : M, (s (fu l)).snd = 0)
    (hfu_pow : ∀ (l : M) (i : ℕ) (g : B), fu l = τ ^ i * g → τ ^ i ≠ 0 → (s g).fst ≠ 0 →
      i ∈ Submonoid.powers (Nat.card (𝓞 E ⧸ RingHom.ker ρ₀)))
    (hsep : ∀ l : M, (∀ y : T, f₀ y l = 0) → fu l = 0 → l = 0) :
    Module.finrank k M ≤ 1 := by
  let F : Type := 𝓞 E ⧸ RingHom.ker ρ₀
  have h_max : (RingHom.ker ρ₀).IsMaximal := (RingHom.ker_isPrime ρ₀).isMaximal hker
  let _ : Field F := Ideal.Quotient.field _
  algebraize [ρ₀.kerLift]
  set q : ℕ := Nat.card F
  let _ : Module F T :=
    { smul a x := Quotient.liftOn' a (· • x) fun a b hab ↦ by
        have hsub : a - b ∈ RingHom.ker ρ₀ := (Submodule.quotientRel_def (RingHom.ker ρ₀)).mp hab
        rw [← sub_eq_zero, ← sub_smul]
        exact hT_kill (a - b) hsub x
      one_smul x := one_smul (𝓞 E) x
      mul_smul := fun a b x ↦ Quotient.inductionOn₂' a b fun a b ↦ mul_smul a b x
      smul_zero := Quot.ind fun a ↦ smul_zero a
      smul_add := Quot.ind fun a x y ↦ smul_add a x y
      add_smul := fun a b x ↦ Quotient.inductionOn₂' a b fun a b ↦ add_smul a b x
      zero_smul x := zero_smul (𝓞 E) x }
  have hτ_ne : τ ≠ 0 := fun h0 ↦ hτ_snd (by simp [h0])
  have h_coeff (i : ℕ) (hi : τ ^ i ≠ 0) :
      ∃ γ : Dual k B, ∀ b : B, γ (τ ^ i * b) = (s b).fst := by
    let z : B →ₐ[k] k := (fstHom k k k).comp s
    have hz_surj : Function.Surjective z.toRingHom := fun c ↦ ⟨algebraMap k B c, z.commutes' c⟩
    have h_ann (a : B) (ha : τ ^ i * a = 0) : z a = 0 :=
      (IsLocalRing.ker_eq_maximalIdeal z.toRingHom hz_surj).ge
        fun ha_unit ↦ hi (ha_unit.mul_left_eq_zero.mp ha)
    obtain ⟨γ, hγ⟩ : ∃ γ : Dual k B, (LinearMap.mulLeft k (τ ^ i)).dualMap γ = z.toLinearMap :=
      (LinearMap.mulLeft k (τ ^ i)).range_dualMap_eq_dualAnnihilator_ker.ge
        ((Submodule.mem_dualAnnihilator z.toLinearMap).mpr h_ann)
    exact ⟨γ, fun b ↦ DFunLike.congr_fun hγ b⟩
  choose! γ hγ using h_coeff
  have h_count : q ^ 2 = N * q ^ Module.finrank F T := by
    rw [← natCard_eq_pow_finrank, hN_eq]
  have h_lt {i : ℕ} (hi : τ ^ q ^ i ≠ 0) : i < 2 - Module.finrank F T := by
    have h_lt_card : q ^ i < N := by
      simpa using (fun h_le ↦ pow_eq_zero_of_le h_le hτ_pow).mt hi
    rw [lt_tsub_iff_right, ← pow_lt_pow_iff_right₀ (Finite.one_lt_card (α := F)), pow_add, h_count]
    exact Nat.mul_lt_mul_of_pos_right h_lt_card (pow_pos Nat.card_pos _)
  have h_pos : 0 < 2 - Module.finrank F T :=
    h_lt (by simpa only [pow_zero, pow_one] using hτ_ne)
  let Φ : M →ₗ[k] (T →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k) :=
    (⟨f₀.toAddHom, Quot.ind fun a z ↦ f₀.map_smul' a z⟩ : T →ₗ[F] M →ₗ[k] k).flip.prod
      (LinearMap.pi fun j : Set.Ioi (Fin.mk 0 h_pos) ↦ γ (q ^ (j.val : ℕ)) ∘ₗ fu)
  have h_dim : Module.finrank k ((T →ₗ[F] k) × (Set.Ioi (Fin.mk 0 h_pos) → k)) ≤ 1 := calc
    _ = Module.finrank F T + (2 - Module.finrank F T - 1) := by
      simp [Module.finrank_linearMap]
    _ ≤ 1 := by omega
  refine (Φ.finrank_le_finrank_of_injective
    ((_root_.injective_iff_map_eq_zero _).mpr fun l hl ↦ ?_)).trans h_dim
  have h_const (y : T) : f₀ y l = 0 := LinearMap.congr_fun (congrArg Prod.fst hl) y
  have h_fu : fu l = 0 := by
    refine New.Variety.eq_zero_of_dvd_cofactor hτ_pow fun i g h_factor hi ↦
      hτ_dvd g ?_
    by_contra hg
    have hi_ne : i ≠ 1 := by
      rintro rfl
      have h_snd : (s (fu l)).snd = (s τ).snd * (s g).fst := by
        simp [h_factor, hτ_fst]
      exact hτ_snd ((mul_eq_zero.mp (h_snd.symm.trans (hfu_tan l))).resolve_right hg)
    obtain ⟨j, rfl⟩ : i ∈ Submonoid.powers q := hfu_pow l i g h_factor hi hg
    have hj : 0 < j := j.pos_of_ne_zero fun hj_zero ↦ hi_ne (by simp [hj_zero])
    have h_zero : γ (q ^ j) (fu l) = 0 :=
      congrFun (congrArg Prod.snd hl) ⟨⟨j, h_lt hi⟩, hj⟩
    rw [h_factor, hγ _ hi g] at h_zero
    exact hg h_zero
  exact hsep l h_const h_fu

end MoritaDeformation

end Lib.HilbertGalois.Carayol
