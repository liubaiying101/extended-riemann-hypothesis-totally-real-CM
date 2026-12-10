module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Lib.General.Groups.RationalGL2.CofreeAcyclicity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Horseshoe Lemma for injective resolutions
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace RationalGL2

section HorseshoeAndDerivedLES

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

private lemma exact_comp_mono_iff {C : Type*} [Category* C] [Abelian C]
    {A B X D : C} {j : A ⟶ B} {p : B ⟶ X} {k : X ⟶ D}
    (hk : Mono k) (h0 : j ≫ p = 0) :
    (ShortComplex.mk j p h0).Exact ↔
      (ShortComplex.mk j (p ≫ k) (by rw [← Category.assoc, h0, Limits.zero_comp])).Exact :=
  ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (φ := { τ₁ := 𝟙 A, τ₂ := 𝟙 B, τ₃ := k, comm₁₂ := by simp, comm₂₃ := by simp })

private lemma exact_of_epi_comp_mono {C : Type*} [Category* C] [Abelian C]
    {A B X D E : C} {p : A ⟶ B} {j : B ⟶ X} {q : X ⟶ D} {k : D ⟶ E}
    (hp : Epi p) (hk : Mono k) (hq : j ≫ q = 0) (hex : (ShortComplex.mk j q hq).Exact)
    (h0 : (p ≫ j) ≫ (q ≫ k) = 0) :
    (ShortComplex.mk (p ≫ j) (q ≫ k) h0).Exact := by
  have h1 := (exact_comp_mono_iff hk hq).1 hex
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (φ := { τ₁ := p, τ₂ := 𝟙 X, τ₃ := 𝟙 E, comm₁₂ := by simp, comm₂₃ := by simp })).2 h1

omit [EnoughInjectives C] in
private noncomputable abbrev resZ {Z : C} (I : InjectiveResolution Z) : ℕ → C
  | 0 => Z
  | n + 1 => I.cocomplex.cycles (n + 1)

omit [EnoughInjectives C] in
private noncomputable abbrev resJ {Z : C} (I : InjectiveResolution Z) :
    (n : ℕ) → resZ I n ⟶ I.cocomplex.X n
  | 0 => I.ι.f 0
  | n + 1 => I.cocomplex.iCycles (n + 1)

omit [EnoughInjectives C] in
private lemma resJ_mono {Z : C} (I : InjectiveResolution Z) (n : ℕ) : Mono (resJ I n) := by
  cases n with
  | zero => exact inferInstanceAs (Mono (I.ι.f 0))
  | succ n => exact inferInstanceAs (Mono (I.cocomplex.iCycles (n + 1)))

omit [EnoughInjectives C] in
private lemma resJ_comp_toCycles {Z : C} (I : InjectiveResolution Z) (n : ℕ) :
    resJ I n ≫ I.cocomplex.toCycles n (n + 1) = 0 := by
  rw [← cancel_mono (I.cocomplex.iCycles (n + 1)), Category.assoc, HomologicalComplex.toCycles_i,
    Limits.zero_comp]
  cases n
  · exact I.ι_f_zero_comp_complex_d
  · exact I.cocomplex.iCycles_d _ _

omit [EnoughInjectives C] in
private lemma resSE {Z : C} (I : InjectiveResolution Z) (n : ℕ) :
    (ShortComplex.mk (resJ I n) (I.cocomplex.toCycles n (n + 1))
      (resJ_comp_toCycles I n)).ShortExact := by
  have : Mono (resJ I n) := resJ_mono I n
  have : Epi (I.cocomplex.toCycles n (n + 1)) := by
    rw [Preadditive.epi_iff_cancel_zero]
    intro A f hf
    have h0 := (I.cocomplex_exactAt_succ n).isZero_homology
    have hd : I.cocomplex.homologyπ (n + 1) ≫
        (I.cocomplex.homologyIsCokernel n (n + 1) (by simp)).desc
          (CokernelCofork.ofπ f hf) = f :=
      Cofork.IsColimit.π_desc (I.cocomplex.homologyIsCokernel n (n + 1) (by simp))
    rw [← hd, h0.eq_of_src ((I.cocomplex.homologyIsCokernel n (n + 1) (by simp)).desc
      (CokernelCofork.ofπ f hf)), Limits.comp_zero]
  refine ⟨?_⟩
  cases n with
  | zero =>
    refine (exact_comp_mono_iff (k := I.cocomplex.iCycles 1) inferInstance _).2 ?_
    have hz0 : resJ I 0 ≫ I.cocomplex.toCycles 0 (0 + 1) ≫ I.cocomplex.iCycles 1 = 0 := by
      rw [← Category.assoc, resJ_comp_toCycles I 0]
      exact Limits.zero_comp
    let S₁ : ShortComplex C :=
      ShortComplex.mk (resJ I 0) (I.cocomplex.toCycles 0 (0 + 1) ≫ I.cocomplex.iCycles 1) hz0
    let S₂ : ShortComplex C :=
      ShortComplex.mk (I.ι.f 0) (I.cocomplex.d 0 1) I.ι_f_zero_comp_complex_d
    let e₁ : Z ≅ ((CochainComplex.single₀ C).obj Z).X 0 :=
      (HomologicalComplex.singleObjXSelf (.up ℕ) 0 Z).symm
    exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := S₁) (S₂ := S₂)
      e₁ (Iso.refl (I.cocomplex.X 0)) (Iso.refl (I.cocomplex.X 1))
      (by simp [S₁, S₂, resJ, e₁])
      (by simp [S₁, S₂, HomologicalComplex.toCycles_i]))).2 I.exact₀
  | succ n =>
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι (resJ I (n + 1)) _
      (fun {W} k hk ↦ (I.cocomplex.cyclesIsKernel (n + 1) (n + 2) (by simp)).lift
        (KernelFork.ofι k (by
          rw [← HomologicalComplex.toCycles_i, ← Category.assoc, hk, Limits.zero_comp])))
      (fun {W} k hk ↦
        (I.cocomplex.cyclesIsKernel (n + 1) (n + 2) (by simp)).fac
          (KernelFork.ofι k _) Limits.WalkingParallelPair.zero)
      (fun {W} k hk m hm ↦ by
        rw [← cancel_mono (I.cocomplex.iCycles (n + 1))]
        exact hm.trans ((I.cocomplex.cyclesIsKernel (n + 1) (n + 2) (by simp)).fac
          (KernelFork.ofι k _) Limits.WalkingParallelPair.zero).symm))

private structure HorseshoeStep {C : Type*} [Category* C] [Abelian C]
    {Z₁' Z₃' I₁ I₃ : C} (S : ShortComplex C)
    (j₁ : S.X₁ ⟶ I₁) (p₁ : I₁ ⟶ Z₁') (j₃ : S.X₃ ⟶ I₃) (p₃ : I₃ ⟶ Z₃') where
  Z₂' : C
  f' : Z₁' ⟶ Z₂'
  g' : Z₂' ⟶ Z₃'
  hfg' : f' ≫ g' = 0
  hS' : (ShortComplex.mk f' g' hfg').ShortExact
  j₂ : S.X₂ ⟶ I₁ ⊞ I₃
  hj₂ : Mono j₂
  p₂ : I₁ ⊞ I₃ ⟶ Z₂'
  hf : S.f ≫ j₂ = j₁ ≫ biprod.inl
  hg : j₂ ≫ biprod.snd = S.g ≫ j₃
  hp : p₁ ≫ f' = biprod.inl ≫ p₂
  hq : p₂ ≫ g' = biprod.snd ≫ p₃
  hjp : j₂ ≫ p₂ = 0
  hexjp : (ShortComplex.mk j₂ p₂ hjp).ShortExact

private noncomputable def horseshoeStep {S : ShortComplex C} (hS : S.ShortExact)
    {I₁ I₃ Z₁' Z₃' : C} [Injective I₁]
    {j₁ : S.X₁ ⟶ I₁} {p₁ : I₁ ⟶ Z₁'} {hp₁ : j₁ ≫ p₁ = 0}
    (hT₁ : (ShortComplex.mk j₁ p₁ hp₁).ShortExact)
    {j₃ : S.X₃ ⟶ I₃} {p₃ : I₃ ⟶ Z₃'} {hp₃ : j₃ ≫ p₃ = 0}
    (hT₃ : (ShortComplex.mk j₃ p₃ hp₃).ShortExact) :
    HorseshoeStep S j₁ p₁ j₃ p₃ := by
  haveI : Mono j₁ := hT₁.mono_f
  haveI : Mono j₃ := hT₃.mono_f
  haveI : Mono S.f := hS.mono_f
  haveI : Epi p₁ := hT₁.epi_g
  haveI : Epi p₃ := hT₃.epi_g
  haveI : Epi S.g := hS.epi_g
  let j₂ : S.X₂ ⟶ I₁ ⊞ I₃ := biprod.lift (Injective.factorThru j₁ S.f) (S.g ≫ j₃)
  have hf : S.f ≫ j₂ = j₁ ≫ biprod.inl := by
    apply biprod.hom_ext <;> simp [j₂, reassoc_of% S.zero]
  have hg : j₂ ≫ biprod.snd = S.g ≫ j₃ := by simp [j₂]
  have hj₂ : Mono j₂ := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro A k hk
    have hk3 : k ≫ S.g = 0 := by
      rw [← cancel_mono j₃, Category.assoc, ← hg, ← Category.assoc, hk, Limits.zero_comp,
        Limits.zero_comp]
    obtain ⟨a, ha⟩ := hS.exact.lift' k hk3
    have ha0 : a = 0 := by
      rw [← cancel_mono j₁, ← cancel_mono (biprod.inl : I₁ ⟶ I₁ ⊞ I₃), Category.assoc, ← hf,
        ← Category.assoc, ha, hk, Limits.zero_comp, Limits.zero_comp]
    rw [← ha, ha0, Limits.zero_comp]
  let Z₂' := cokernel j₂
  let p₂ := cokernel.π j₂
  let f' : Z₁' ⟶ Z₂' := hT₁.exact.desc (biprod.inl ≫ p₂)
    (by rw [← Category.assoc, ← hf, Category.assoc, cokernel.condition, Limits.comp_zero])
  let g' : Z₂' ⟶ Z₃' := cokernel.desc j₂ (biprod.snd ≫ p₃)
    (by rw [← Category.assoc, hg, Category.assoc, hp₃, Limits.comp_zero])
  have hfg' : f' ≫ g' = 0 := by
    rw [← cancel_epi p₁, hT₁.exact.g_desc_assoc]
    simp [g', p₂]
  letI : Zero C := HasZeroObject.zero' C
  let L₀ : ShortComplex C := ShortComplex.mk (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ 0) (by simp)
  let L₂ : ShortComplex C := ShortComplex.mk (biprod.inl : I₁ ⟶ I₁ ⊞ I₃) biprod.snd (by simp)
  let L₃ : ShortComplex C := ShortComplex.mk f' g' hfg'
  let v₁₂ : S ⟶ L₂ := { τ₁ := j₁, τ₂ := j₂, τ₃ := j₃, comm₁₂ := hf.symm, comm₂₃ := hg }
  let v₂₃ : L₂ ⟶ L₃ :=
    { τ₁ := p₁, τ₂ := p₂, τ₃ := p₃,
      comm₁₂ := hT₁.exact.g_desc _ _, comm₂₃ := cokernel.π_desc _ _ _ }
  let sn : ShortComplex.SnakeInput C :=
    { L₀ := L₀, L₁ := S, L₂ := L₂, L₃ := L₃
      v₀₁ := 0, v₁₂ := v₁₂, v₂₃ := v₂₃
      w₀₂ := by simp
      w₁₃ := by ext <;> simp [v₁₂, v₂₃, p₂, hp₁, hp₃, cokernel.condition]
      h₀ := Fork.IsLimit.mk (KernelFork.ofι (0 : L₀ ⟶ _) (by simp)) (fun _ ↦ 0)
        (fun s ↦ by
          rw [Limits.zero_comp]
          have hcond := KernelFork.condition s
          apply ShortComplex.hom_ext
          · rw [← cancel_mono j₁, ShortComplex.zero_τ₁, Limits.zero_comp]
            exact ((congrArg ShortComplex.Hom.τ₁ hcond).trans (ShortComplex.zero_τ₁ _ _)).symm
          · rw [← cancel_mono j₂, ShortComplex.zero_τ₂, Limits.zero_comp]
            exact ((congrArg ShortComplex.Hom.τ₂ hcond).trans (ShortComplex.zero_τ₂ _ _)).symm
          · rw [← cancel_mono j₃, ShortComplex.zero_τ₃, Limits.zero_comp]
            exact ((congrArg ShortComplex.Hom.τ₃ hcond).trans (ShortComplex.zero_τ₃ _ _)).symm)
        (fun s m _ ↦ by
          apply ShortComplex.hom_ext <;> exact (Limits.isZero_zero C).eq_of_tgt _ _)
      h₃ := Cofork.IsColimit.mk (CokernelCofork.ofπ v₂₃ (by
          ext <;> simp [v₁₂, v₂₃, p₂, hp₁, hp₃, cokernel.condition]))
        (fun s ↦
          { τ₁ := hT₁.exact.desc s.π.τ₁
              ((ShortComplex.comp_τ₁ v₁₂ s.π).symm.trans
                ((congrArg ShortComplex.Hom.τ₁ (CokernelCofork.condition s)).trans
                  (ShortComplex.zero_τ₁ _ _)))
            τ₂ := cokernel.desc j₂ s.π.τ₂
              ((ShortComplex.comp_τ₂ v₁₂ s.π).symm.trans
                ((congrArg ShortComplex.Hom.τ₂ (CokernelCofork.condition s)).trans
                  (ShortComplex.zero_τ₂ _ _)))
            τ₃ := hT₃.exact.desc s.π.τ₃
              (by
                change v₁₂.τ₃ ≫ s.π.τ₃ = 0
                rw [← ShortComplex.comp_τ₃, CokernelCofork.condition s, ShortComplex.zero_τ₃])
            comm₁₂ := by
              rw [← cancel_epi p₁, ← Category.assoc, hT₁.exact.g_desc, s.π.comm₁₂]
              dsimp [L₂, L₃, f']
              rw [← Category.assoc, hT₁.exact.g_desc, Category.assoc, cokernel.π_desc]
            comm₂₃ := by
              rw [← cancel_epi p₂, ← Category.assoc, cokernel.π_desc, s.π.comm₂₃]
              dsimp [L₂, L₃, g']
              rw [← Category.assoc, cokernel.π_desc, Category.assoc, hT₃.exact.g_desc] })
        (fun s ↦ by
          apply ShortComplex.hom_ext
          · exact hT₁.exact.g_desc _ _
          · exact cokernel.π_desc _ _ _
          · exact hT₃.exact.g_desc _ _)
        (fun s m hm ↦ by
          apply ShortComplex.hom_ext
          · rw [← cancel_epi p₁, hT₁.exact.g_desc]; exact congrArg ShortComplex.Hom.τ₁ hm
          · rw [← cancel_epi p₂, cokernel.π_desc]; exact congrArg ShortComplex.Hom.τ₂ hm
          · rw [← cancel_epi p₃, hT₃.exact.g_desc]; exact congrArg ShortComplex.Hom.τ₃ hm)
      L₁_exact := hS.exact
      epi_L₁_g := hS.epi_g
      L₂_exact := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).exact
      mono_L₂_f := inferInstanceAs (Mono biprod.inl) }
  have hS' : L₃.ShortExact :=
    { exact := sn.L₃_exact
      epi_g := sn.epi_L₃_g
      mono_f := (ShortComplex.exact_iff_mono _ ((isZero_zero C).eq_of_src _ _)).1 sn.L₂'_exact }
  exact
    { Z₂' := Z₂', f' := f', g' := g', hfg' := hfg', hS' := hS'
      j₂ := j₂, hj₂ := hj₂, p₂ := p₂
      hf := by simpa using hf, hg := by simpa using hg
      hp := hT₁.exact.g_desc _ _, hq := cokernel.π_desc _ _ _
      hjp := cokernel.condition _, hexjp := ⟨ShortComplex.exact_cokernel j₂⟩ }

private structure HorseshoeNode {S : ShortComplex C} (I₁ : InjectiveResolution S.X₁)
    (I₃ : InjectiveResolution S.X₃) (n : ℕ) where
  Z₂ : C
  f' : resZ I₁ n ⟶ Z₂
  g' : Z₂ ⟶ resZ I₃ n
  hfg' : f' ≫ g' = 0
  hS' : (ShortComplex.mk f' g' hfg').ShortExact

private noncomputable abbrev horseshoeChain {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    (n : ℕ) → HorseshoeNode I₁ I₃ n
  | 0 => ⟨S.X₂, S.f, S.g, S.zero, hS⟩
  | n + 1 =>
    let nd := horseshoeChain hS I₁ I₃ n
    let st := horseshoeStep nd.hS' (resSE I₁ n) (resSE I₃ n)
    ⟨st.Z₂', st.f', st.g', st.hfg', st.hS'⟩

omit [EnoughInjectives C] in
/-- **Horseshoe Lemma for injective resolutions**: every short exact sequence
`0 → X₁ → X₂ → X₃ → 0` lifts to a degreewise split short exact sequence of injective
resolutions. -/
theorem exists_horseshoe_shortComplex {S : ShortComplex C} (hS : S.ShortExact)
    (I₁ : InjectiveResolution S.X₁) (I₃ : InjectiveResolution S.X₃) :
    ∃ (I₂ : InjectiveResolution S.X₂) (f : I₁.cocomplex ⟶ I₂.cocomplex)
      (g : I₂.cocomplex ⟶ I₃.cocomplex) (hfg : f ≫ g = 0),
      I₁.ι ≫ f = (CochainComplex.single₀ C).map S.f ≫ I₂.ι ∧
      I₂.ι ≫ g = (CochainComplex.single₀ C).map S.g ≫ I₃.ι ∧
      ∀ n : ℕ, Nonempty ((ShortComplex.mk f g hfg).map
        (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting := by
  let ch := horseshoeChain hS I₁ I₃
  let st (n : ℕ) := horseshoeStep (ch n).hS' (resSE I₁ n) (resSE I₃ n)
  let d₂ (n : ℕ) : I₁.cocomplex.X n ⊞ I₃.cocomplex.X n ⟶
      I₁.cocomplex.X (n + 1) ⊞ I₃.cocomplex.X (n + 1) :=
    (st n).p₂ ≫ (st (n + 1)).j₂
  let K : CochainComplex C ℕ := CochainComplex.of (fun n ↦ I₁.cocomplex.X n ⊞ I₃.cocomplex.X n)
    d₂ fun n ↦ by
      dsimp only [d₂]
      rw [Category.assoc, ← Category.assoc (st (n + 1)).j₂, (st (n + 1)).hjp, Limits.zero_comp,
        Limits.comp_zero]
  have hKd (n : ℕ) : K.d n (n + 1) = d₂ n := CochainComplex.of_d _ d₂ n
  have h0 : (st 0).j₂ ≫ K.d 0 1 = 0 := by
    rw [hKd 0]
    dsimp only [d₂]
    rw [← Category.assoc, (st 0).hjp, Limits.zero_comp]
  have : ∀ n, Mono (st n).j₂ := fun n ↦ (st n).hj₂
  have : ∀ n, Epi (st n).p₂ := fun n ↦ (st n).hexjp.epi_g
  have hex0 : (ShortComplex.mk (st 0).j₂ (K.d 0 1) h0).Exact := by
    let S₁ : ShortComplex C := ShortComplex.mk (st 0).j₂ (K.d 0 1) h0
    let S₂ : ShortComplex C := ShortComplex.mk (st 0).j₂ ((st 0).p₂ ≫ (st 1).j₂)
      (by rw [← Category.assoc, (st 0).hjp, Limits.zero_comp])
    exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := S₁) (S₂ := S₂)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [S₁, S₂]) (by simp [S₁, S₂, hKd 0, d₂]))).2
      ((exact_comp_mono_iff (st 1).hj₂ (st 0).hjp).1 (st 0).hexjp.exact)
  have hex (n : ℕ) : K.ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    have h012 : ((st n).p₂ ≫ (st (n + 1)).j₂) ≫ (st (n + 1)).p₂ ≫ (st (n + 2)).j₂ = 0 := by
      have hc := K.d_comp_d n (n + 1) (n + 2)
      rw [hKd n, hKd (n + 1)] at hc
      exact hc
    have h := exact_of_epi_comp_mono (st n).hexjp.epi_g (st (n + 2)).hj₂ (st (n + 1)).hjp
      (st (n + 1)).hexjp.exact h012
    exact (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
      (S₁ := K.sc' n (n + 1) (n + 2))
      (S₂ := ShortComplex.mk ((st n).p₂ ≫ (st (n + 1)).j₂) ((st (n + 1)).p₂ ≫ (st (n + 2)).j₂) h012)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [hKd n, d₂]) (by simp [hKd (n + 1), d₂]))).2 h
  let I₂ : InjectiveResolution S.X₂ := injectiveResolutionOfExact K
    (fun n ↦ inferInstance) (st 0).j₂ h0 (st 0).hj₂ hex0 hex
  let f : I₁.cocomplex ⟶ I₂.cocomplex := CochainComplex.ofHom (fun n ↦ biprod.inl) fun n ↦ by
    change biprod.inl ≫ K.d n (n + 1) = I₁.cocomplex.d n (n + 1) ≫ biprod.inl
    rw [hKd n]
    dsimp only [d₂]
    rw [← Category.assoc, ← (st n).hp, Category.assoc, (st (n + 1)).hf]
    simp [HomologicalComplex.toCycles_i_assoc]
  let g : I₂.cocomplex ⟶ I₃.cocomplex := CochainComplex.ofHom (fun n ↦ biprod.snd) fun n ↦ by
    change biprod.snd ≫ I₃.cocomplex.d n (n + 1) = K.d n (n + 1) ≫ biprod.snd
    rw [hKd n]
    dsimp only [d₂]
    rw [Category.assoc, (st (n + 1)).hg, ← Category.assoc]
    erw [(st n).hq]
    simp
  have hfg : f ≫ g = 0 := by ext n; simp [f, g]
  have hι : I₂.ι.f 0 = (st 0).j₂ := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  refine ⟨I₂, f, g, hfg, ?_, ?_, fun n ↦ ⟨{
    r := biprod.fst, s := biprod.inr,
    f_r := by simp [f], s_g := by simp [g],
    id := by exact biprod.total (X := I₁.cocomplex.X n) (Y := I₃.cocomplex.X n) }⟩⟩
  · apply HomologicalComplex.from_single_hom_ext
    change I₁.ι.f 0 ≫ f.f 0 = ((CochainComplex.single₀ C).map S.f).f 0 ≫ I₂.ι.f 0
    rw [hι, CochainComplex.single₀_map_f_zero]
    exact (st 0).hf.symm
  · apply HomologicalComplex.from_single_hom_ext
    change I₂.ι.f 0 ≫ g.f 0 = ((CochainComplex.single₀ C).map S.g).f 0 ≫ I₃.ι.f 0
    rw [hι, CochainComplex.single₀_map_f_zero]
    exact (st 0).hg

noncomputable def horseshoeChoice {S : ShortComplex C} (hS : S.ShortExact) :
    Σ' (I₂ : InjectiveResolution S.X₂)
      (f : (injectiveResolution S.X₁).cocomplex ⟶ I₂.cocomplex)
      (g : I₂.cocomplex ⟶ (injectiveResolution S.X₃).cocomplex) (hfg : f ≫ g = 0),
      (injectiveResolution S.X₁).ι ≫ f = (CochainComplex.single₀ C).map S.f ≫ I₂.ι ∧
      I₂.ι ≫ g = (CochainComplex.single₀ C).map S.g ≫ (injectiveResolution S.X₃).ι ∧
      ∀ n : ℕ, Nonempty ((ShortComplex.mk f g hfg).map
        (HomologicalComplex.eval C (ComplexShape.up ℕ) n)).Splitting :=
  let h := exists_horseshoe_shortComplex hS (injectiveResolution S.X₁) (injectiveResolution S.X₃)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2⟩

end HorseshoeAndDerivedLES

end RationalGL2
