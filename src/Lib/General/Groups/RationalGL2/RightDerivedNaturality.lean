module

public import Lib.General.Groups.RationalGL2.RightDerivedLES
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Naturality of the connecting homomorphism `rightDerivedδ`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace RationalGL2

section DerivedNaturality

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

private lemma homologySequence_δ_naturality
    {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    {S₁ S₂ : ShortComplex (HomologicalComplex C c)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (i j : ι) (hij : c.Rel i j) :
    hS₁.δ i j hij ≫ HomologicalComplex.homologyMap φ.τ₁ _ =
      HomologicalComplex.homologyMap φ.τ₃ _ ≫ hS₂.δ i j hij :=
  ShortComplex.SnakeInput.naturality_δ
    ({ f₀ := (HomologicalComplex.homologyFunctor C c i).mapShortComplex.map φ
       f₁ := (HomologicalComplex.opcyclesFunctor C c i).mapShortComplex.map φ
       f₂ := (HomologicalComplex.cyclesFunctor C c j).mapShortComplex.map φ
       f₃ := (HomologicalComplex.homologyFunctor C c j).mapShortComplex.map φ } :
      HomologicalComplex.HomologySequence.snakeInput hS₁ i j hij ⟶
        HomologicalComplex.HomologySequence.snakeInput hS₂ i j hij)

omit [EnoughInjectives C] in
private lemma exists_horseshoe_morphism_zero
    {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact)
    (φ : S₁ ⟶ S₂)
    {I₁₁ : InjectiveResolution S₁.X₁} {I₁₂ : InjectiveResolution S₁.X₂}
    {I₁₃ : InjectiveResolution S₁.X₃}
    {f₁ : I₁₁.cocomplex ⟶ I₁₂.cocomplex} {g₁ : I₁₂.cocomplex ⟶ I₁₃.cocomplex} (hfg₁ : f₁ ≫ g₁ = 0)
    (hf₁ : I₁₁.ι ≫ f₁ = (CochainComplex.single₀ C).map S₁.f ≫ I₁₂.ι)
    (hg₁ : I₁₂.ι ≫ g₁ = (CochainComplex.single₀ C).map S₁.g ≫ I₁₃.ι)
    (hs₁ : ((ShortComplex.mk f₁ g₁ hfg₁).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) 0)).Splitting)
    {I₂₁ : InjectiveResolution S₂.X₁} {I₂₂ : InjectiveResolution S₂.X₂}
    {I₂₃ : InjectiveResolution S₂.X₃}
    {f₂ : I₂₁.cocomplex ⟶ I₂₂.cocomplex} {g₂ : I₂₂.cocomplex ⟶ I₂₃.cocomplex} (hfg₂ : f₂ ≫ g₂ = 0)
    (hf₂ : I₂₁.ι ≫ f₂ = (CochainComplex.single₀ C).map S₂.f ≫ I₂₂.ι)
    (hg₂ : I₂₂.ι ≫ g₂ = (CochainComplex.single₀ C).map S₂.g ≫ I₂₃.ι)
    (hs₂ : ((ShortComplex.mk f₂ g₂ hfg₂).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) 0)).Splitting)
    (u₁ : I₁₁.cocomplex ⟶ I₂₁.cocomplex)
    (hu₁ : I₁₁.ι ≫ u₁ = (CochainComplex.single₀ C).map φ.τ₁ ≫ I₂₁.ι)
    (u₃ : I₁₃.cocomplex ⟶ I₂₃.cocomplex)
    (hu₃ : I₁₃.ι ≫ u₃ = (CochainComplex.single₀ C).map φ.τ₃ ≫ I₂₃.ι) :
    ∃ u₀ : I₁₂.cocomplex.X 0 ⟶ I₂₂.cocomplex.X 0,
      f₁.f 0 ≫ u₀ = u₁.f 0 ≫ f₂.f 0 ∧
      u₀ ≫ g₂.f 0 = g₁.f 0 ≫ u₃.f 0 ∧
      I₁₂.ι.f 0 ≫ u₀ = φ.τ₂ ≫ I₂₂.ι.f 0 := by
  have hf₁₀ : I₁₁.ι.f 0 ≫ f₁.f 0 = S₁.f ≫ I₁₂.ι.f 0 := by simpa using congr($(hf₁).f 0)
  have hg₁₀ : I₁₂.ι.f 0 ≫ g₁.f 0 = S₁.g ≫ I₁₃.ι.f 0 := by simpa using congr($(hg₁).f 0)
  have hf₂₀ : I₂₁.ι.f 0 ≫ f₂.f 0 = S₂.f ≫ I₂₂.ι.f 0 := by simpa using congr($(hf₂).f 0)
  have hg₂₀ : I₂₂.ι.f 0 ≫ g₂.f 0 = S₂.g ≫ I₂₃.ι.f 0 := by simpa using congr($(hg₂).f 0)
  have hu₁₀ : I₁₁.ι.f 0 ≫ u₁.f 0 = φ.τ₁ ≫ I₂₁.ι.f 0 := by simpa using congr($(hu₁).f 0)
  have hu₃₀ : I₁₃.ι.f 0 ≫ u₃.f 0 = φ.τ₃ ≫ I₂₃.ι.f 0 := by simpa using congr($(hu₃).f 0)
  have hfg₁₀ : f₁.f 0 ≫ g₁.f 0 = 0 := by simpa using congr($(hfg₁).f 0)
  have hfg₂₀ : f₂.f 0 ≫ g₂.f 0 = 0 := by simpa using congr($(hfg₂).f 0)
  let r₁ : I₁₂.cocomplex.X 0 ⟶ I₁₁.cocomplex.X 0 := hs₁.r
  let s₂ : I₂₃.cocomplex.X 0 ⟶ I₂₂.cocomplex.X 0 := hs₂.s
  let r₂ : I₂₂.cocomplex.X 0 ⟶ I₂₁.cocomplex.X 0 := hs₂.r
  have hr₁f : f₁.f 0 ≫ r₁ = 𝟙 _ := hs₁.f_r
  have hs₂g : s₂ ≫ g₂.f 0 = 𝟙 _ := hs₂.s_g
  have hr₂f : r₂ ≫ f₂.f 0 = 𝟙 _ - g₂.f 0 ≫ s₂ := hs₂.r_f
  let u_base : I₁₂.cocomplex.X 0 ⟶ I₂₂.cocomplex.X 0 :=
    r₁ ≫ u₁.f 0 ≫ f₂.f 0 + g₁.f 0 ≫ u₃.f 0 ≫ s₂
  have hfb : f₁.f 0 ≫ u_base = u₁.f 0 ≫ f₂.f 0 := by
    dsimp [u_base]
    rw [Preadditive.comp_add, reassoc_of% hr₁f, reassoc_of% hfg₁₀, zero_comp, add_zero]
  have hgb : u_base ≫ g₂.f 0 = g₁.f 0 ≫ u₃.f 0 := by
    dsimp [u_base]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, hfg₂₀, comp_zero, comp_zero,
      zero_add, Category.assoc, Category.assoc, hs₂g, Category.comp_id]
  let ι₁₂ : S₁.X₂ ⟶ I₁₂.cocomplex.X 0 := I₁₂.ι.f 0
  let ι₂₂ : S₂.X₂ ⟶ I₂₂.cocomplex.X 0 := I₂₂.ι.f 0
  let Δ : S₁.X₂ ⟶ I₂₂.cocomplex.X 0 := φ.τ₂ ≫ ι₂₂ - ι₁₂ ≫ u_base
  have hfΔ : S₁.f ≫ Δ = 0 := by
    dsimp [Δ, ι₁₂, ι₂₂]
    rw [Preadditive.comp_sub, ← Category.assoc, ← φ.comm₁₂, Category.assoc, ← hf₂₀,
      ← Category.assoc, ← hu₁₀, Category.assoc, ← Category.assoc S₁.f, ← hf₁₀, Category.assoc,
      hfb, sub_self]
  have hΔg : Δ ≫ g₂.f 0 = 0 := by
    dsimp [Δ, ι₁₂, ι₂₂]
    rw [Preadditive.sub_comp, Category.assoc, hg₂₀, ← Category.assoc, φ.comm₂₃, Category.assoc,
      ← hu₃₀, Category.assoc, hgb, ← Category.assoc (I₁₂.ι.f 0), hg₁₀, Category.assoc, sub_self]
  let δ₀ : S₁.X₂ ⟶ I₂₁.cocomplex.X 0 := Δ ≫ r₂
  have hδf : δ₀ ≫ f₂.f 0 = Δ := by
    dsimp [δ₀]
    rw [Category.assoc, hr₂f, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hΔg,
      zero_comp, sub_zero]
  have hS₁δ : S₁.f ≫ δ₀ = 0 := by
    have : Mono (f₂.f 0) := hs₂.mono_f
    rw [← cancel_mono (f₂.f 0), Category.assoc, hδf, hfΔ, zero_comp]
  have : Epi S₁.g := hS₁.epi_g
  let w₀ : S₁.X₃ ⟶ I₂₁.cocomplex.X 0 := hS₁.exact.desc δ₀ hS₁δ
  have hw₀ : S₁.g ≫ w₀ = δ₀ := hS₁.exact.g_desc δ₀ hS₁δ
  let h₀ : I₁₃.cocomplex.X 0 ⟶ I₂₁.cocomplex.X 0 := Injective.factorThru w₀ (I₁₃.ι.f 0)
  have hh₀ : I₁₃.ι.f 0 ≫ h₀ = w₀ := Injective.comp_factorThru w₀ (I₁₃.ι.f 0)
  refine ⟨u_base + g₁.f 0 ≫ h₀ ≫ f₂.f 0, ?_, ?_, ?_⟩
  · rw [Preadditive.comp_add, hfb, ← Category.assoc, hfg₁₀, zero_comp, add_zero]
  · rw [Preadditive.add_comp, hgb, Category.assoc, Category.assoc, hfg₂₀, comp_zero, comp_zero,
      add_zero]
  · rw [Preadditive.comp_add, ← Category.assoc, hg₁₀, Category.assoc, ← Category.assoc (I₁₃.ι.f 0),
      hh₀, ← Category.assoc, hw₀, hδf]
    simp [Δ, ι₁₂, ι₂₂]

omit [EnoughInjectives C] in
private lemma exists_horseshoe_morphism_succ
    {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact)
    {I₁₁ : InjectiveResolution S₁.X₁} {I₁₂ : InjectiveResolution S₁.X₂}
    {I₁₃ : InjectiveResolution S₁.X₃}
    {f₁ : I₁₁.cocomplex ⟶ I₁₂.cocomplex} {g₁ : I₁₂.cocomplex ⟶ I₁₃.cocomplex} (hfg₁ : f₁ ≫ g₁ = 0)
    (hg₁ : I₁₂.ι ≫ g₁ = (CochainComplex.single₀ C).map S₁.g ≫ I₁₃.ι)
    (hsplit₁ : ∀ k : ℕ, Nonempty ((ShortComplex.mk f₁ g₁ hfg₁).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) k)).Splitting)
    {I₂₁ : InjectiveResolution S₂.X₁} {I₂₂ : InjectiveResolution S₂.X₂}
    {I₂₃ : InjectiveResolution S₂.X₃}
    {f₂ : I₂₁.cocomplex ⟶ I₂₂.cocomplex} {g₂ : I₂₂.cocomplex ⟶ I₂₃.cocomplex} (hfg₂ : f₂ ≫ g₂ = 0)
    {n : ℕ}
    (hs₂ : ((ShortComplex.mk f₂ g₂ hfg₂).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) (n + 1))).Splitting)
    (u₁ : I₁₁.cocomplex ⟶ I₂₁.cocomplex) (u₃ : I₁₃.cocomplex ⟶ I₂₃.cocomplex)
    (u : I₁₂.cocomplex.X n ⟶ I₂₂.cocomplex.X n)
    (hf : f₁.f n ≫ u = u₁.f n ≫ f₂.f n)
    (hg : u ≫ g₂.f n = g₁.f n ≫ u₃.f n)
    (hann0 : I₁₂.ι.f n ≫ u ≫ I₂₂.cocomplex.d n (n + 1) = 0)
    (hannS : ∀ m, m + 1 = n →
      I₁₂.cocomplex.d m n ≫ u ≫ I₂₂.cocomplex.d n (n + 1) = 0) :
    ∃ u' : I₁₂.cocomplex.X (n + 1) ⟶ I₂₂.cocomplex.X (n + 1),
      f₁.f (n + 1) ≫ u' = u₁.f (n + 1) ≫ f₂.f (n + 1) ∧
      u' ≫ g₂.f (n + 1) = g₁.f (n + 1) ≫ u₃.f (n + 1) ∧
      I₁₂.cocomplex.d n (n + 1) ≫ u' = u ≫ I₂₂.cocomplex.d n (n + 1) := by
  obtain ⟨s₁ₙ⟩ := hsplit₁ n
  obtain ⟨s₁⟩ := hsplit₁ (n + 1)
  have hfg₁' : f₁.f (n + 1) ≫ g₁.f (n + 1) = 0 := by simpa using congr($(hfg₁).f (n + 1))
  have hfg₂' : f₂.f (n + 1) ≫ g₂.f (n + 1) = 0 := by simpa using congr($(hfg₂).f (n + 1))
  let s₁ₙ_r : I₁₂.cocomplex.X n ⟶ I₁₁.cocomplex.X n := s₁ₙ.r
  let s₁ₙ_s : I₁₃.cocomplex.X n ⟶ I₁₂.cocomplex.X n := s₁ₙ.s
  let r₁ : I₁₂.cocomplex.X (n + 1) ⟶ I₁₁.cocomplex.X (n + 1) := s₁.r
  let s₂ : I₂₃.cocomplex.X (n + 1) ⟶ I₂₂.cocomplex.X (n + 1) := hs₂.s
  let r₂ : I₂₂.cocomplex.X (n + 1) ⟶ I₂₁.cocomplex.X (n + 1) := hs₂.r
  have hg₁s : g₁.f n ≫ s₁ₙ_s = 𝟙 (I₁₂.cocomplex.X n) - s₁ₙ_r ≫ f₁.f n := s₁ₙ.g_s
  have hr₁f : f₁.f (n + 1) ≫ r₁ = 𝟙 _ := s₁.f_r
  have hs₂g : s₂ ≫ g₂.f (n + 1) = 𝟙 _ := hs₂.s_g
  have hr₂f : r₂ ≫ f₂.f (n + 1) = 𝟙 _ - g₂.f (n + 1) ≫ s₂ := hs₂.r_f
  let u_base : I₁₂.cocomplex.X (n + 1) ⟶ I₂₂.cocomplex.X (n + 1) :=
    r₁ ≫ u₁.f (n + 1) ≫ f₂.f (n + 1) + g₁.f (n + 1) ≫ u₃.f (n + 1) ≫ s₂
  have hfb : f₁.f (n + 1) ≫ u_base = u₁.f (n + 1) ≫ f₂.f (n + 1) := by
    dsimp [u_base]
    rw [Preadditive.comp_add, reassoc_of% hr₁f, reassoc_of% hfg₁', zero_comp, add_zero]
  have hgb : u_base ≫ g₂.f (n + 1) = g₁.f (n + 1) ≫ u₃.f (n + 1) := by
    dsimp [u_base]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, hfg₂', comp_zero, comp_zero,
      zero_add, Category.assoc, Category.assoc, hs₂g, Category.comp_id]
  let Δ : I₁₂.cocomplex.X n ⟶ I₂₂.cocomplex.X (n + 1) :=
    u ≫ I₂₂.cocomplex.d n (n + 1) - I₁₂.cocomplex.d n (n + 1) ≫ u_base
  have hfΔ : f₁.f n ≫ Δ = 0 := by
    dsimp [Δ]
    rw [Preadditive.comp_sub, ← Category.assoc, hf, Category.assoc, f₂.comm n (n + 1),
      ← Category.assoc (u₁.f n), u₁.comm n (n + 1), Category.assoc, ← Category.assoc (f₁.f n),
      f₁.comm n (n + 1), Category.assoc, hfb, sub_self]
  have hΔg : Δ ≫ g₂.f (n + 1) = 0 := by
    dsimp [Δ]
    rw [Preadditive.sub_comp, Category.assoc, ← g₂.comm n (n + 1), ← Category.assoc u, hg,
      Category.assoc, u₃.comm n (n + 1), Category.assoc, hgb, ← Category.assoc _ (g₁.f _),
      ← g₁.comm n (n + 1), Category.assoc, sub_self]
  let δₙ : I₁₂.cocomplex.X n ⟶ I₂₁.cocomplex.X (n + 1) := Δ ≫ r₂
  have hδf : δₙ ≫ f₂.f (n + 1) = Δ := by
    dsimp [δₙ]
    rw [Category.assoc, hr₂f, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hΔg,
      zero_comp, sub_zero]
  have hfδ : f₁.f n ≫ δₙ = 0 := by
    have : Mono (f₂.f (n + 1)) := hs₂.mono_f
    rw [← cancel_mono (f₂.f (n + 1)), Category.assoc, hδf, hfΔ, zero_comp]
  let wₙ : I₁₃.cocomplex.X n ⟶ I₂₁.cocomplex.X (n + 1) := s₁ₙ_s ≫ δₙ
  have hgw : g₁.f n ≫ wₙ = δₙ := by
    dsimp [wₙ]
    rw [← Category.assoc, hg₁s, Preadditive.sub_comp, Category.id_comp, Category.assoc, hfδ,
      comp_zero, sub_zero]
  have h_lift : ∃ h : I₁₃.cocomplex.X (n + 1) ⟶ I₂₁.cocomplex.X (n + 1),
      I₁₃.cocomplex.d n (n + 1) ≫ h = wₙ := by
    cases n with
    | zero =>
      have hg₁₀ : I₁₂.ι.f 0 ≫ g₁.f 0 = S₁.g ≫ I₁₃.ι.f 0 := by simpa using congr($(hg₁).f 0)
      have hw0 : I₁₃.ι.f 0 ≫ wₙ = 0 := by
        have : Epi S₁.g := hS₁.epi_g
        rw [← cancel_epi S₁.g, comp_zero, ← Category.assoc, ← hg₁₀, Category.assoc, hgw]
        dsimp [δₙ, Δ]
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
          reassoc_of% hann0, zero_comp, sub_zero,
          reassoc_of% I₁₂.ι_f_zero_comp_complex_d]
      exact ⟨I₁₃.exact₀.descToInjective wₙ hw0, I₁₃.exact₀.comp_descToInjective wₙ hw0⟩
    | succ m =>
      obtain ⟨s₁ₘ⟩ := hsplit₁ m
      have hw0 : I₁₃.cocomplex.d m (m + 1) ≫ wₙ = 0 := by
        have : Epi (g₁.f m) := s₁ₘ.epi_g
        rw [← cancel_epi (g₁.f m), comp_zero, ← Category.assoc, g₁.comm m (m + 1),
          Category.assoc, hgw]
        dsimp [δₙ, Δ]
        have hdd : I₁₂.cocomplex.d m (m + 1) ≫ I₁₂.cocomplex.d (m + 1) (m + 1 + 1) = 0 :=
          HomologicalComplex.d_comp_d _ _ _ _
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
          reassoc_of% (hannS m rfl), zero_comp, sub_zero, reassoc_of% hdd]
      exact ⟨(I₁₃.exact_succ m).descToInjective wₙ hw0,
        (I₁₃.exact_succ m).comp_descToInjective wₙ hw0⟩
  obtain ⟨h, hh⟩ := h_lift
  refine ⟨u_base + g₁.f (n + 1) ≫ h ≫ f₂.f (n + 1), ?_, ?_, ?_⟩
  · rw [Preadditive.comp_add, hfb, ← Category.assoc, hfg₁', zero_comp, add_zero]
  · rw [Preadditive.add_comp, hgb, Category.assoc, Category.assoc, hfg₂', comp_zero, comp_zero,
      add_zero]
  · rw [Preadditive.comp_add, ← Category.assoc, ← g₁.comm n (n + 1), Category.assoc,
      reassoc_of% hh, reassoc_of% hgw, hδf]
    simp [Δ]

omit [EnoughInjectives C] in
private lemma exists_horseshoe_morphism
    {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact) (φ : S₁ ⟶ S₂)
    {I₁₁ : InjectiveResolution S₁.X₁} {I₁₂ : InjectiveResolution S₁.X₂}
    {I₁₃ : InjectiveResolution S₁.X₃}
    {f₁ : I₁₁.cocomplex ⟶ I₁₂.cocomplex} {g₁ : I₁₂.cocomplex ⟶ I₁₃.cocomplex} (hfg₁ : f₁ ≫ g₁ = 0)
    (hf₁ : I₁₁.ι ≫ f₁ = (CochainComplex.single₀ C).map S₁.f ≫ I₁₂.ι)
    (hg₁ : I₁₂.ι ≫ g₁ = (CochainComplex.single₀ C).map S₁.g ≫ I₁₃.ι)
    (hsplit₁ : ∀ n : ℕ, Nonempty ((ShortComplex.mk f₁ g₁ hfg₁).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting)
    {I₂₁ : InjectiveResolution S₂.X₁} {I₂₂ : InjectiveResolution S₂.X₂}
    {I₂₃ : InjectiveResolution S₂.X₃}
    {f₂ : I₂₁.cocomplex ⟶ I₂₂.cocomplex} {g₂ : I₂₂.cocomplex ⟶ I₂₃.cocomplex} (hfg₂ : f₂ ≫ g₂ = 0)
    (hf₂ : I₂₁.ι ≫ f₂ = (CochainComplex.single₀ C).map S₂.f ≫ I₂₂.ι)
    (hg₂ : I₂₂.ι ≫ g₂ = (CochainComplex.single₀ C).map S₂.g ≫ I₂₃.ι)
    (hsplit₂ : ∀ n : ℕ, Nonempty ((ShortComplex.mk f₂ g₂ hfg₂).map
      (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting)
    (u₁ : I₁₁.cocomplex ⟶ I₂₁.cocomplex)
    (hu₁ : I₁₁.ι ≫ u₁ = (CochainComplex.single₀ C).map φ.τ₁ ≫ I₂₁.ι)
    (u₃ : I₁₃.cocomplex ⟶ I₂₃.cocomplex)
    (hu₃ : I₁₃.ι ≫ u₃ = (CochainComplex.single₀ C).map φ.τ₃ ≫ I₂₃.ι) :
    ∃ u₂ : I₁₂.cocomplex ⟶ I₂₂.cocomplex,
      f₁ ≫ u₂ = u₁ ≫ f₂ ∧ u₂ ≫ g₂ = g₁ ≫ u₃ := by
  let P (n : ℕ) : Type _ :=
    Σ' (u : I₁₂.cocomplex.X n ⟶ I₂₂.cocomplex.X n),
      f₁.f n ≫ u = u₁.f n ≫ f₂.f n ∧
      u ≫ g₂.f n = g₁.f n ≫ u₃.f n ∧
      (I₁₂.ι.f n ≫ u ≫ I₂₂.cocomplex.d n (n + 1) = 0) ∧
      (∀ m, m + 1 = n →
        I₁₂.cocomplex.d m n ≫ u ≫ I₂₂.cocomplex.d n (n + 1) = 0)
  have h0_ex := exists_horseshoe_morphism_zero hS₁ φ hfg₁ hf₁ hg₁ (hsplit₁ 0).some
    hfg₂ hf₂ hg₂ (hsplit₂ 0).some u₁ hu₁ u₃ hu₃
  let p0 : P 0 :=
    ⟨h0_ex.choose, h0_ex.choose_spec.1, h0_ex.choose_spec.2.1,
      by
        rw [← Category.assoc, h0_ex.choose_spec.2.2, Category.assoc,
          I₂₂.ι_f_zero_comp_complex_d, comp_zero],
      fun m hm ↦ absurd hm.symm (Nat.zero_ne_add_one m)⟩
  let step (n : ℕ) (pn : P n) :
      Σ' (pn' : P (n + 1)), I₁₂.cocomplex.d n (n + 1) ≫ pn'.1 = pn.1 ≫ I₂₂.cocomplex.d n (n + 1) :=
    let h_ex := exists_horseshoe_morphism_succ hS₁ hfg₁ hg₁ hsplit₁ hfg₂ (hsplit₂ (n + 1)).some
      u₁ u₃ pn.1 pn.2.1 pn.2.2.1 pn.2.2.2.1 pn.2.2.2.2
    ⟨⟨h_ex.choose, h_ex.choose_spec.1, h_ex.choose_spec.2.1,
      by simp,
      fun m hm ↦ by
        obtain rfl : m = n := Nat.succ.inj hm
        rw [← Category.assoc, h_ex.choose_spec.2.2, Category.assoc, HomologicalComplex.d_comp_d,
          comp_zero]⟩, h_ex.choose_spec.2.2⟩
  let seq : (n : ℕ) → P n := Nat.rec p0 (fun n pn ↦ (step n pn).1)
  let u₂ : I₁₂.cocomplex ⟶ I₂₂.cocomplex :=
    CochainComplex.ofHom (fun n ↦ (seq n).1) fun n ↦ (step n (seq n)).2.symm
  refine ⟨u₂, ?_, ?_⟩
  · ext n; exact (seq n).2.1
  · ext n; exact (seq n).2.2.1

/-- Naturality of the right-derived connecting homomorphism `rightDerivedδ` with respect to
morphisms of short exact sequences `φ : S₁ ⟶ S₂`. -/
@[reassoc]
theorem rightDerivedδ_naturality (F : C ⥤ D) [F.Additive]
    {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (φ : S₁ ⟶ S₂) (n : ℕ) :
    rightDerivedδ F hS₁ n ≫ (F.rightDerived (n + 1)).map φ.τ₁ =
      (F.rightDerived n).map φ.τ₃ ≫ rightDerivedδ F hS₂ n := by
  let hs₁ := horseshoeChoice hS₁
  let hs₂ := horseshoeChoice hS₂
  let hK₁ := map_horseshoe_shortExact F hs₁.2.2.2.2.2.2
  let hK₂ := map_horseshoe_shortExact F hs₂.2.2.2.2.2.2
  let u₁ := InjectiveResolution.desc φ.τ₁ (injectiveResolution S₂.X₁) (injectiveResolution S₁.X₁)
  let u₃ := InjectiveResolution.desc φ.τ₃ (injectiveResolution S₂.X₃) (injectiveResolution S₁.X₃)
  obtain ⟨u₂, h₁₂, h₂₃⟩ := exists_horseshoe_morphism hS₁ φ hs₁.2.2.2.1 hs₁.2.2.2.2.1
    hs₁.2.2.2.2.2.1 hs₁.2.2.2.2.2.2 hs₂.2.2.2.1 hs₂.2.2.2.2.1 hs₂.2.2.2.2.2.1 hs₂.2.2.2.2.2.2
    u₁ (InjectiveResolution.desc_commutes _ _ _) u₃ (InjectiveResolution.desc_commutes _ _ _)
  let Ψ : ShortComplex.mk hs₁.2.1 hs₁.2.2.1 hs₁.2.2.2.1 ⟶
      ShortComplex.mk hs₂.2.1 hs₂.2.2.1 hs₂.2.2.2.1 :=
    { τ₁ := u₁, τ₂ := u₂, τ₃ := u₃, comm₁₂ := h₁₂.symm, comm₂₃ := h₂₃ }
  let Φ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).mapShortComplex.map Ψ
  have hδ : hK₁.δ n (n + 1) rfl ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₁) (n + 1) =
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map u₃) n ≫
        hK₂.δ n (n + 1) rfl :=
    homologySequence_δ_naturality Φ hK₁ hK₂ n (n + 1) rfl
  rw [F.rightDerived_map_eq (n + 1) φ.τ₁ u₁ (InjectiveResolution.desc_commutes _ _ _),
    F.rightDerived_map_eq n φ.τ₃ u₃ (InjectiveResolution.desc_commutes _ _ _)]
  dsimp [rightDerivedδ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (hK₁.δ n (n + 1) rfl), hδ, Category.assoc]

end DerivedNaturality

end RationalGL2
