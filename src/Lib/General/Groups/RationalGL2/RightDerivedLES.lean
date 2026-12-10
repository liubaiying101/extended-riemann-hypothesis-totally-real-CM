module

public import Lib.General.Groups.RationalGL2.HorseshoeLemma
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Long exact sequence for right derived functors
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace RationalGL2

section HorseshoeAndDerivedLES

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

omit [EnoughInjectives C] in
lemma map_horseshoe_shortExact (F : C ⥤ D) [F.Additive]
    {K : ShortComplex (CochainComplex C ℕ)}
    (hsplit : ∀ n : ℕ, Nonempty (K.map (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting) :
    (K.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact := by
  let L := K.map (F.mapHomologicalComplex (ComplexShape.up ℕ))
  have hs (n : ℕ) : (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) n)).ShortExact :=
    have ⟨s⟩ := hsplit n
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp))
      (s.map F).shortExact
  have hm (n : ℕ) : Mono (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) n)).f := (hs n).mono_f
  have he (n : ℕ) : Epi (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) n)).g := (hs n).epi_g
  have hmono : Mono L.f := ⟨fun {Z} a b hab ↦ by
    ext n
    exact (cancel_mono (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) n)).f).1
      (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) hab)⟩
  have hepi : Epi L.g := ⟨fun {Z} a b hab ↦ by
    ext n
    exact (cancel_epi (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) n)).g).1
      (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) hab)⟩
  have hi : Limits.IsLimit (Limits.KernelFork.ofι L.f L.zero) :=
    Limits.KernelFork.IsLimit.ofι L.f L.zero
      (fun {W} k hk ↦ (
        { f := fun n ↦ (hs n).exact.lift (k.f n)
            ((HomologicalComplex.comp_f k L.g n).symm.trans
              ((congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) hk).trans
                (HomologicalComplex.zero_f_apply n)))
          comm' := fun i j _ ↦ by
            refine (cancel_mono (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) j)).f).1 ?_
            rw [Category.assoc]
            change ((hs i).exact.lift (k.f i) _ ≫ L.X₁.d i j ≫ L.f.f j) =
              (W.d i j ≫ (hs j).exact.lift (k.f j) _) ≫ L.f.f j
            rw [← L.f.comm i j, ← Category.assoc]
            erw [(hs i).exact.lift_f]
            rw [k.comm i j, Category.assoc]
            erw [(hs j).exact.lift_f] } : W ⟶ L.X₁))
      (fun {W} k hk ↦ by ext n; exact (hs n).exact.lift_f _ _)
      (fun {W} k hk m hm' ↦ by
        ext n
        refine (cancel_mono (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) n)).f).1 ?_
        exact (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) hm').trans
          ((hs n).exact.lift_f _ _).symm)
  have hp : Limits.IsColimit (Limits.CokernelCofork.ofπ L.g L.zero) :=
    Limits.CokernelCofork.IsColimit.ofπ L.g L.zero
      (fun {W} k hk ↦ (
        { f := fun n ↦ (hs n).exact.desc (k.f n)
            ((HomologicalComplex.comp_f L.f k n).symm.trans
              ((congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) hk).trans
                (HomologicalComplex.zero_f_apply n)))
          comm' := fun i j _ ↦ by
            refine (cancel_epi (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) i)).g).1 ?_
            change L.g.f i ≫ (hs i).exact.desc (k.f i) _ ≫ W.d i j =
              L.g.f i ≫ L.X₃.d i j ≫ (hs j).exact.desc (k.f j) _
            rw [← Category.assoc]
            erw [(hs i).exact.g_desc]
            rw [← Category.assoc, L.g.comm i j, Category.assoc]
            erw [(hs j).exact.g_desc]
            exact k.comm i j } : L.X₃ ⟶ W))
      (fun {W} k hk ↦ by ext n; exact (hs n).exact.g_desc _ _)
      (fun {W} k hk m hm' ↦ by
        ext n
        refine (cancel_epi (L.map (HomologicalComplex.eval D (ComplexShape.up ℕ) n)).g).1 ?_
        exact (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n) hm').trans
          ((hs n).exact.g_desc _ _).symm)
  let : Zero (HomologicalComplex D (ComplexShape.up ℕ)) := Limits.HasZeroObject.zero' _
  let f' := hi.lift (Limits.KernelFork.ofι L.f L.zero)
  have hf' : f' = 𝟙 L.X₁ :=
    (cancel_mono L.f).1 ((Limits.Fork.IsLimit.lift_ι hi).trans (Category.id_comp L.f).symm)
  have wπ : f' ≫ (0 : L.X₁ ⟶ 0) = 0 := Limits.comp_zero
  have hπ : Limits.IsColimit (Limits.CokernelCofork.ofπ 0 wπ) :=
    Limits.CokernelCofork.IsColimit.ofEpiOfIsZero _ (by
      rw [hf']; exact ⟨fun {Z} a b hab ↦ by simpa using hab⟩)
      (Limits.isZero_zero _)
  let g' := hp.desc (Limits.CokernelCofork.ofπ L.g L.zero)
  have hg' : g' = 𝟙 L.X₃ :=
    (cancel_epi L.g).1 ((Limits.Cofork.IsColimit.π_desc hp).trans (Category.comp_id L.g).symm)
  have wι : (0 : 0 ⟶ L.X₃) ≫ g' = 0 := Limits.zero_comp
  have hι : Limits.IsLimit (Limits.KernelFork.ofι 0 wι) :=
    Limits.KernelFork.IsLimit.ofMonoOfIsZero _ (by
      rw [hg']; exact ⟨fun {Z} a b hab ↦ by simpa using hab⟩)
      (Limits.isZero_zero _)
  let hd : L.HomologyData :=
    { left := { K := L.X₁, H := 0, i := L.f, wi := L.zero, hi := hi, π := 0, wπ := wπ, hπ := hπ }
      right := { Q := L.X₃, H := 0, p := L.g, wp := L.zero, hp := hp, ι := 0, wι := wι, hι := hι }
      iso := Iso.refl 0
      comm := by dsimp; rw [Limits.zero_comp, L.zero] }
  exact { exact := ⟨⟨hd, Limits.isZero_zero _⟩⟩, mono_f := hmono, epi_g := hepi }

noncomputable def rightDerivedδ (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  let hs := horseshoeChoice hS
  let hK := map_horseshoe_shortExact F hs.2.2.2.2.2.2
  ((injectiveResolution S.X₃).isoRightDerivedObj F n).hom ≫
    hK.δ n (n + 1) rfl ≫
    ((injectiveResolution S.X₁).isoRightDerivedObj F (n + 1)).inv

lemma rightDerivedδ_exact (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    ∃ (h₁ : (F.rightDerived n).map S.g ≫ rightDerivedδ F hS n = 0)
      (h₂ : rightDerivedδ F hS n ≫ (F.rightDerived (n + 1)).map S.f = 0),
      (ShortComplex.mk ((F.rightDerived n).map S.g) (rightDerivedδ F hS n) h₁).Exact ∧
      (ShortComplex.mk (rightDerivedδ F hS n) ((F.rightDerived (n + 1)).map S.f) h₂).Exact := by
  let hs := horseshoeChoice hS
  let hK := map_horseshoe_shortExact F hs.2.2.2.2.2.2
  let δ := rightDerivedδ F hS n
  have h₁ : (F.rightDerived n).map S.g ≫ δ = 0 := by
    rw [F.rightDerived_map_eq n S.g hs.2.2.1 hs.2.2.2.2.2.1]
    dsimp [δ, rightDerivedδ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h0 : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map hs.2.2.1) n ≫
        hK.δ n (n + 1) rfl = 0 :=
      (HomologicalComplex.HomologySequence.snakeInput hK n (n + 1) rfl).L₁'.zero
    rw [reassoc_of% h0, Limits.zero_comp, Limits.comp_zero]
  have h₂ : δ ≫ (F.rightDerived (n + 1)).map S.f = 0 := by
    rw [F.rightDerived_map_eq (n + 1) S.f hs.2.1 hs.2.2.2.2.1]
    dsimp [δ, rightDerivedδ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h0 : hK.δ n (n + 1) rfl ≫ HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map hs.2.1) (n + 1) = 0 :=
      (HomologicalComplex.HomologySequence.snakeInput hK n (n + 1) rfl).L₂'.zero
    simp [reassoc_of% h0]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (hs.1.isoRightDerivedObj F n) ((injectiveResolution S.X₃).isoRightDerivedObj F n)
      ((injectiveResolution S.X₁).isoRightDerivedObj F (n + 1)) ?_ ?_)).2
      (hK.homology_exact₃ n (n + 1) rfl)
    · dsimp; rw [F.rightDerived_map_eq n S.g hs.2.2.1 hs.2.2.2.2.2.1]; simp [Category.assoc]
    · dsimp [δ, rightDerivedδ]; simp
  · refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      ((injectiveResolution S.X₃).isoRightDerivedObj F n)
      ((injectiveResolution S.X₁).isoRightDerivedObj F (n + 1))
      (hs.1.isoRightDerivedObj F (n + 1)) ?_ ?_)).2
      (hK.homology_exact₁ n (n + 1) rfl)
    · dsimp [δ, rightDerivedδ]; simp
    · dsimp; rw [F.rightDerived_map_eq (n + 1) S.f hs.2.1 hs.2.2.2.2.1]; simp [Category.assoc]


/-- Exactness in the middle of `Rⁿ F(X₁) ⟶ Rⁿ F(X₂) ⟶ Rⁿ F(X₃)` for any additive functor `F`
and short exact sequence `S`. -/
theorem rightDerived_shortExact_exact₂ (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    ∃ hfg : (F.rightDerived n).map S.f ≫ (F.rightDerived n).map S.g = 0,
      (ShortComplex.mk ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g) hfg).Exact := by
  let hs := horseshoeChoice hS
  let hK := map_horseshoe_shortExact F hs.2.2.2.2.2.2
  have hfg : (F.rightDerived n).map S.f ≫ (F.rightDerived n).map S.g = 0 := by
    rw [F.rightDerived_map_eq n S.f hs.2.1 hs.2.2.2.2.1,
      F.rightDerived_map_eq n S.g hs.2.2.1 hs.2.2.2.2.2.1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp_assoc, hs.2.2.2.1, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  refine ⟨hfg, (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    ((injectiveResolution S.X₁).isoRightDerivedObj F n)
    (hs.1.isoRightDerivedObj F n)
    ((injectiveResolution S.X₃).isoRightDerivedObj F n) ?_ ?_)).2 (hK.homology_exact₂ n)⟩
  · dsimp; rw [F.rightDerived_map_eq n S.f hs.2.1 hs.2.2.2.2.1]; simp [Category.assoc]
  · dsimp; rw [F.rightDerived_map_eq n S.g hs.2.2.1 hs.2.2.2.2.2.1]; simp [Category.assoc]

/-- Long exact sequence connecting morphisms for `F.rightDerived` on a short exact sequence `S`. -/
theorem exists_rightDerived_connecting (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    ∃ (δ : (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁)
      (h₁ : (F.rightDerived n).map S.g ≫ δ = 0)
      (h₂ : δ ≫ (F.rightDerived (n + 1)).map S.f = 0),
      (ShortComplex.mk ((F.rightDerived n).map S.g) δ h₁).Exact ∧
      (ShortComplex.mk δ ((F.rightDerived (n + 1)).map S.f) h₂).Exact :=
  ⟨rightDerivedδ F hS n, rightDerivedδ_exact F hS n⟩

/-- For a left-exact additive functor `F` and short exact sequence `0 → X₁ → X₂ → X₃ → 0` with
`R¹ F(X₁) = 0`, `0 → F(X₁) → F(X₂) → F(X₃) → 0` is short exact. -/
theorem map_shortExact_of_isZero_rightDerived_one (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : IsZero ((F.rightDerived 1).obj S.X₁)) :
    (S.map F).ShortExact := by
  have : Mono S.f := hS.mono_f
  have : Mono (F.map S.f) := inferInstance
  obtain ⟨hfg, hex⟩ := rightDerived_shortExact_exact₂ F hS 0
  have hexF : (S.map F).Exact := (ShortComplex.exact_iff_of_iso
    (ShortComplex.isoMk (F.rightDerivedZeroIsoSelf.app S.X₁)
      (F.rightDerivedZeroIsoSelf.app S.X₂) (F.rightDerivedZeroIsoSelf.app S.X₃)
      (F.rightDerivedZeroIsoSelf.hom.naturality S.f).symm
      (F.rightDerivedZeroIsoSelf.hom.naturality S.g).symm)).1 hex
  obtain ⟨δ, _, _, hδex, _⟩ := exists_rightDerived_connecting F hS 0
  have hδ0 : δ = 0 := h₁.eq_of_tgt δ 0
  have hepi0 : Epi ((F.rightDerived 0).map S.g) :=
    (ShortComplex.exact_iff_epi _ hδ0).1 hδex
  have hepiF : Epi (F.map S.g) := by
    have eq := F.rightDerivedZeroIsoSelf.hom.naturality S.g
    have : Epi (F.rightDerivedZeroIsoSelf.hom.app S.X₂ ≫ F.map S.g) := eq ▸ epi_comp _ _
    exact epi_of_epi (F.rightDerivedZeroIsoSelf.hom.app S.X₂) _
  exact { exact := hexF, mono_f := inferInstanceAs (Mono (F.map S.f)), epi_g := hepiF }

end HorseshoeAndDerivedLES

end RationalGL2
