module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFrame
import Mathlib.Tactic.Lemma

/-!
# Cocycle Gluing and Frame Twisting for Invertible Sheaves

1. `PolFrames.twist` / `PolFrames.cocycle_twist`: twisting local frames by units twists their
   transition cocycle.
2. `iso_of_polFrames_cocycle_eq`: two sheaves carrying `PolFrames` over a cover with equal
   transition cocycles are globally isomorphic.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma bijective_smul_unit_comp {X : Scheme.{0}} {M : X.Modules} {W : X.Opens}
    (u : Γ(X, W)ˣ) (s : Γ(M, W)) (hs : Function.Bijective fun r : Γ(X, W) ↦ r • s) :
    Function.Bijective fun r : Γ(X, W) ↦ r • ((u : Γ(X, W)) • s) := by
  have hfun : (fun r : Γ(X, W) ↦ r • ((u : Γ(X, W)) • s)) =
      (fun r : Γ(X, W) ↦ r • s) ∘ (fun r : Γ(X, W) ↦ r * (u : Γ(X, W))) := by
    ext r; dsimp only [Function.comp_apply]; rw [mul_smul]
  rw [hfun]
  exact hs.comp (Units.mulRight_bijective u)

/-- Twists a system of local frames by a unit on each open `U i`. -/
def PolFrames.twist {X : Scheme.{0}} {M : X.Modules} {ι : Type} {U : ι → X.Opens}
    (F : PolFrames M U) (u : ∀ i, Γ(X, U i)ˣ) : PolFrames M U where
  s i := (u i : Γ(X, U i)) • F.s i
  bij i W h := by
    have hmap : M.presheaf.map (homOfLE h).op ((u i : Γ(X, U i)) • F.s i) =
        ((resUnit h (u i) : Γ(X, W)ˣ) : Γ(X, W)) • F.sec i W h := by
      simp [PolFrames.sec]
    rw [hmap]
    exact bijective_smul_unit_comp (resUnit h (u i)) (F.sec i W h) (F.bij i W h)

lemma PolFrames.twist_sec {X : Scheme.{0}} {M : X.Modules} {ι : Type} {U : ι → X.Opens}
    (F : PolFrames M U) (u : ∀ i, Γ(X, U i)ˣ) (i : ι) (W : X.Opens) (h : W ≤ U i) :
    (F.twist u).sec i W h = ((resUnit h (u i) : Γ(X, W)ˣ) : Γ(X, W)) • F.sec i W h := by
  simp [PolFrames.sec, PolFrames.twist]

lemma PolFrames.cocycle_twist {X : Scheme.{0}} {M : X.Modules} {ι : Type} {U : ι → X.Opens}
    (F : PolFrames M U) (u : ∀ i, Γ(X, U i)ˣ) :
    (F.twist u).cocycle = F.cocycle.twist u := by
  refine UnitCocycle.ext' fun W i j hi hj ↦ ((F.twist u).unit_unique W i j hi hj _ ?_).symm
  change ((F.unit W i j hi hj * resUnit hj (u j) * (resUnit hi (u i))⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) •
      (F.twist u).sec i W hi = (F.twist u).sec j W hj
  rw [F.twist_sec u i W hi, F.twist_sec u j W hj, ← mul_smul, ← Units.val_mul,
    inv_mul_cancel_right, mul_comm (F.unit W i j hi hj), Units.val_mul, mul_smul, F.unit_smul]

def homOfFramesSection {X : Scheme.{0}} {N₁ N₂ : X.Modules} {ι : Type}
    {W : ι → X.Opens} (hcov : ⨆ i, W i = ⊤) (F₁ : PolFrames N₁ W) (F₂ : PolFrames N₂ W)
    (hcoc : F₁.cocycle = F₂.cocycle) (V : X.Opens) (x : Γ(N₁, V)) :
    { y : Γ(N₂, V) // ∀ i, N₂.presheaf.map (homOfLE inf_le_left).op y =
      (((Equiv.ofBijective _ (F₁.bij i (V ⊓ W i) inf_le_right)).symm
        (N₁.presheaf.map (homOfLE inf_le_left).op x)) : Γ(X, V ⊓ W i)) •
          F₂.sec i (V ⊓ W i) inf_le_right } := by
  let cov : ι → X.Opens := fun i ↦ V ⊓ W i
  have hcovV : V ≤ ⨆ i, cov i := fun z hzV ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ z))
    exact Opens.mem_iSup.mpr ⟨i, ⟨hzV, hi⟩⟩
  let r (i : ι) : Γ(X, cov i) :=
    (Equiv.ofBijective _ (F₁.bij i (cov i) inf_le_right)).symm
      (N₁.presheaf.map (homOfLE inf_le_left).op x)
  have hr_spec (i : ι) : r i • F₁.sec i (cov i) inf_le_right =
      N₁.presheaf.map (homOfLE inf_le_left).op x :=
    (Equiv.ofBijective _ (F₁.bij i (cov i) inf_le_right)).apply_symm_apply _
  let sf (i : ι) : Γ(N₂, cov i) := r i • F₂.sec i (cov i) inf_le_right
  have hcomp : TopCat.Presheaf.IsCompatible N₂.presheaf cov sf := by
    intro i j
    let Vᵢⱼ := cov i ⊓ cov j
    let πᵢ : Vᵢⱼ ⟶ cov i := Opens.infLELeft (cov i) (cov j)
    let πⱼ : Vᵢⱼ ⟶ cov j := Opens.infLERight (cov i) (cov j)
    have hVᵢ : Vᵢⱼ ≤ W i := πᵢ.le.trans inf_le_right
    have hVⱼ : Vᵢⱼ ≤ W j := πⱼ.le.trans inf_le_right
    have hg_eq : F₁.unit Vᵢⱼ i j hVᵢ hVⱼ = F₂.unit Vᵢⱼ i j hVᵢ hVⱼ :=
      congrArg (fun C ↦ C.g Vᵢⱼ i j hVᵢ hVⱼ) hcoc
    have hr_compat : (X.presheaf.map πᵢ.op).hom (r i) =
        (X.presheaf.map πⱼ.op).hom (r j) * (F₁.unit Vᵢⱼ i j hVᵢ hVⱼ : Γ(X, Vᵢⱼ)) := by
      apply (F₁.bij i Vᵢⱼ hVᵢ).1
      dsimp only
      have hL : (X.presheaf.map πᵢ.op).hom (r i) • F₁.sec i Vᵢⱼ hVᵢ =
          N₁.presheaf.map πᵢ.op (N₁.presheaf.map (homOfLE inf_le_left).op x) := by
        rw [← F₁.map_sec i inf_le_right πᵢ, ← Scheme.Modules.map_smul, hr_spec i]
      have hR : ((X.presheaf.map πⱼ.op).hom (r j) * (F₁.unit Vᵢⱼ i j hVᵢ hVⱼ : Γ(X, Vᵢⱼ))) •
            F₁.sec i Vᵢⱼ hVᵢ =
          N₁.presheaf.map πⱼ.op (N₁.presheaf.map (homOfLE inf_le_left).op x) := by
        rw [mul_smul, F₁.unit_smul Vᵢⱼ i j hVᵢ hVⱼ, ← F₁.map_sec j inf_le_right πⱼ,
          ← Scheme.Modules.map_smul, hr_spec j]
      change (X.presheaf.map πᵢ.op).hom (r i) • F₁.sec i Vᵢⱼ hVᵢ =
        ((X.presheaf.map πⱼ.op).hom (r j) * (F₁.unit Vᵢⱼ i j hVᵢ hVⱼ : Γ(X, Vᵢⱼ))) •
          F₁.sec i Vᵢⱼ hVᵢ
      rw [hL, hR, ← ConcreteCategory.comp_apply, ← N₁.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← N₁.presheaf.map_comp]
      rfl
    have hsf_i : N₂.presheaf.map πᵢ.op (sf i) =
        (X.presheaf.map πᵢ.op).hom (r i) • F₂.sec i Vᵢⱼ hVᵢ := by
      dsimp only [sf]
      rw [Scheme.Modules.map_smul, F₂.map_sec i inf_le_right πᵢ]
    have hsf_j : N₂.presheaf.map πⱼ.op (sf j) =
        (X.presheaf.map πⱼ.op).hom (r j) • F₂.sec j Vᵢⱼ hVⱼ := by
      dsimp only [sf]
      rw [Scheme.Modules.map_smul, F₂.map_sec j inf_le_right πⱼ]
    rw [hsf_i, hsf_j, hr_compat, hg_eq, mul_smul, F₂.unit_smul Vᵢⱼ i j hVᵢ hVⱼ]
  let hgl := TopCat.Sheaf.existsUnique_gluing'
    (⟨N₂.presheaf, N₂.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    cov V (fun _ ↦ homOfLE inf_le_left) hcovV sf hcomp
  exact ⟨hgl.choose, hgl.choose_spec.1⟩

lemma homOfFramesSection_unique {X : Scheme.{0}} {N₁ N₂ : X.Modules} {ι : Type}
    {W : ι → X.Opens} (hcov : ⨆ i, W i = ⊤) (F₁ : PolFrames N₁ W) (F₂ : PolFrames N₂ W)
    (hcoc : F₁.cocycle = F₂.cocycle) (V : X.Opens) (x : Γ(N₁, V)) (y : Γ(N₂, V))
    (hy : ∀ i, N₂.presheaf.map (homOfLE inf_le_left).op y =
      (((Equiv.ofBijective _ (F₁.bij i (V ⊓ W i) inf_le_right)).symm
        (N₁.presheaf.map (homOfLE inf_le_left).op x)) : Γ(X, V ⊓ W i)) •
          F₂.sec i (V ⊓ W i) inf_le_right) :
    y = (homOfFramesSection hcov F₁ F₂ hcoc V x).1 := by
  let cov : ι → X.Opens := fun i ↦ V ⊓ W i
  have hcovV : V ≤ ⨆ i, cov i := fun z hzV ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ z))
    exact Opens.mem_iSup.mpr ⟨i, ⟨hzV, hi⟩⟩
  apply TopCat.Presheaf.section_ext ⟨N₂.presheaf, N₂.isSheaf⟩ V
  intro z hzV
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcovV hzV)
  rw [← TopCat.Presheaf.germ_res_apply N₂.presheaf (homOfLE inf_le_left) z hi y,
    ← TopCat.Presheaf.germ_res_apply N₂.presheaf (homOfLE inf_le_left) z hi
      (homOfFramesSection hcov F₁ F₂ hcoc V x).1,
    hy i, (homOfFramesSection hcov F₁ F₂ hcoc V x).2 i]

def homOfFramesApp {X : Scheme.{0}} {N₁ N₂ : X.Modules} {ι : Type}
    {W : ι → X.Opens} (hcov : ⨆ i, W i = ⊤) (F₁ : PolFrames N₁ W) (F₂ : PolFrames N₂ W)
    (hcoc : F₁.cocycle = F₂.cocycle) (V : (Opens X)ᵒᵖ) :
    N₁.val.obj V ⟶ N₂.val.obj V :=
  ModuleCat.ofHom
    { toFun := fun x ↦ (homOfFramesSection hcov F₁ F₂ hcoc V.unop x).1
      map_add' := fun x₁ x₂ ↦ (homOfFramesSection_unique hcov F₁ F₂ hcoc V.unop (x₁ + x₂) _ fun i ↦ by
        let res₂ := N₂.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ W i ≤ V.unop)).op
        have hadd : res₂ ((homOfFramesSection hcov F₁ F₂ hcoc V.unop x₁).1 +
              (homOfFramesSection hcov F₁ F₂ hcoc V.unop x₂).1) =
            res₂ (homOfFramesSection hcov F₁ F₂ hcoc V.unop x₁).1 +
              res₂ (homOfFramesSection hcov F₁ F₂ hcoc V.unop x₂).1 := map_add _ _ _
        change res₂ _ = _
        erw [hadd, (homOfFramesSection hcov F₁ F₂ hcoc V.unop x₁).2 i,
          (homOfFramesSection hcov F₁ F₂ hcoc V.unop x₂).2 i, ← add_smul]
        congr 1
        apply (F₁.bij i (V.unop ⊓ W i) inf_le_right).1
        let ψ := N₁.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ W i ≤ V.unop)).op
        let e := Equiv.ofBijective _ (F₁.bij i (V.unop ⊓ W i) inf_le_right)
        dsimp only
        rw [add_smul]
        change e (e.symm (ψ x₁)) + e (e.symm (ψ x₂)) = e (e.symm (ψ (x₁ + x₂)))
        rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]; erw [map_add]).symm
      map_smul' := fun r x ↦ (homOfFramesSection_unique hcov F₁ F₂ hcoc V.unop (r • x) _ fun i ↦ by
        erw [N₂.map_smul, (homOfFramesSection hcov F₁ F₂ hcoc V.unop x).2 i, ← mul_smul]
        congr 1
        apply (F₁.bij i (V.unop ⊓ W i) inf_le_right).1
        let ψ := N₁.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ W i ≤ V.unop)).op
        let e := Equiv.ofBijective _ (F₁.bij i (V.unop ⊓ W i) inf_le_right)
        dsimp only
        rw [mul_smul]
        change (X.presheaf.map (homOfLE inf_le_left).op).hom r • e (e.symm (ψ x)) =
          e (e.symm (ψ (r • x)))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        erw [N₁.map_smul]).symm }

def homOfFrames {X : Scheme.{0}} {N₁ N₂ : X.Modules} {ι : Type}
    {W : ι → X.Opens} (hcov : ⨆ i, W i = ⊤) (F₁ : PolFrames N₁ W) (F₂ : PolFrames N₂ W)
    (hcoc : F₁.cocycle = F₂.cocycle) : N₁ ⟶ N₂ := by
  refine ⟨⟨fun V ↦ homOfFramesApp hcov F₁ F₂ hcoc V, fun {V V'} j ↦ ?_⟩⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change (homOfFramesSection hcov F₁ F₂ hcoc V'.unop (N₁.presheaf.map j x)).1 =
    N₂.presheaf.map j (homOfFramesSection hcov F₁ F₂ hcoc V.unop x).1
  refine (homOfFramesSection_unique hcov F₁ F₂ hcoc V'.unop _ _ fun i ↦ ?_).symm
  let jᵢ : V'.unop ⊓ W i ⟶ V.unop ⊓ W i := homOfLE (inf_le_inf_right (W i) (leOfHom j.unop))
  rw [← ConcreteCategory.comp_apply, ← N₂.presheaf.map_comp,
    show j ≫ (homOfLE inf_le_left).op = (homOfLE inf_le_left).op ≫ jᵢ.op from rfl,
    N₂.presheaf.map_comp, ConcreteCategory.comp_apply,
    (homOfFramesSection hcov F₁ F₂ hcoc V.unop x).2 i, Scheme.Modules.map_smul,
    F₂.map_sec i inf_le_right jᵢ]
  congr 1
  apply (F₁.bij i (V'.unop ⊓ W i) inf_le_right).1
  let eV' := Equiv.ofBijective _ (F₁.bij i (V'.unop ⊓ W i) inf_le_right)
  let eV := Equiv.ofBijective _ (F₁.bij i (V.unop ⊓ W i) inf_le_right)
  change (X.presheaf.map jᵢ.op).hom _ • F₁.sec i (V'.unop ⊓ W i) inf_le_right =
    _ • F₁.sec i (V'.unop ⊓ W i) inf_le_right
  conv_lhs => rw [← F₁.map_sec i inf_le_right jᵢ, ← Scheme.Modules.map_smul]
  change (N₁.presheaf.map jᵢ.op) (eV (eV.symm _)) = eV' (eV'.symm _)
  rw [eV.apply_symm_apply, eV'.apply_symm_apply]
  erw [← ConcreteCategory.comp_apply, ← N₁.presheaf.map_comp,
    ← ConcreteCategory.comp_apply, ← N₁.presheaf.map_comp]
  rfl

lemma homOfFrames_comp {X : Scheme.{0}} {N₁ N₂ N₃ : X.Modules} {ι : Type}
    {W : ι → X.Opens} (hcov : ⨆ i, W i = ⊤) (F₁ : PolFrames N₁ W) (F₂ : PolFrames N₂ W)
    (F₃ : PolFrames N₃ W) (h₁₂ : F₁.cocycle = F₂.cocycle) (h₂₃ : F₂.cocycle = F₃.cocycle) :
    homOfFrames hcov F₁ F₂ h₁₂ ≫ homOfFrames hcov F₂ F₃ h₂₃ =
      homOfFrames hcov F₁ F₃ (h₁₂.trans h₂₃) := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext x
  change (homOfFramesSection hcov F₂ F₃ h₂₃ V (homOfFramesSection hcov F₁ F₂ h₁₂ V x).1).1 =
    (homOfFramesSection hcov F₁ F₃ (h₁₂.trans h₂₃) V x).1
  refine homOfFramesSection_unique hcov F₁ F₃ (h₁₂.trans h₂₃) V x _ fun i ↦ ?_
  rw [(homOfFramesSection hcov F₂ F₃ h₂₃ V _).2 i]
  congr 1
  apply (F₂.bij i (V ⊓ W i) inf_le_right).1
  dsimp only
  let e₂ := Equiv.ofBijective _ (F₂.bij i (V ⊓ W i) inf_le_right)
  change e₂ (e₂.symm _) = _
  rw [e₂.apply_symm_apply]
  exact (homOfFramesSection hcov F₁ F₂ h₁₂ V x).2 i

lemma homOfFrames_id {X : Scheme.{0}} {N : X.Modules} {ι : Type}
    {W : ι → X.Opens} (hcov : ⨆ i, W i = ⊤) (F : PolFrames N W) :
    homOfFrames hcov F F rfl = 𝟙 N := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext x
  change (homOfFramesSection hcov F F rfl V x).1 = x
  refine (homOfFramesSection_unique hcov F F rfl V x x fun i ↦ ?_).symm
  exact ((Equiv.ofBijective _ (F.bij i (V ⊓ W i) inf_le_right)).apply_symm_apply _).symm

/-- Two sheaves with `PolFrames` over a cover and matching transition cocycles are isomorphic. -/
def iso_of_polFrames_cocycle_eq {X : Scheme.{0}} {N₁ N₂ : X.Modules} {ι : Type}
    {W : ι → X.Opens} (hcov : ⨆ i, W i = ⊤) (F₁ : PolFrames N₁ W) (F₂ : PolFrames N₂ W)
    (hcoc : F₁.cocycle = F₂.cocycle) : N₁ ≅ N₂ where
  hom := homOfFrames hcov F₁ F₂ hcoc
  inv := homOfFrames hcov F₂ F₁ hcoc.symm
  hom_inv_id := (homOfFrames_comp hcov F₁ F₂ F₁ hcoc hcoc.symm).trans (homOfFrames_id hcov F₁)
  inv_hom_id := (homOfFrames_comp hcov F₂ F₁ F₂ hcoc.symm hcoc).trans (homOfFrames_id hcov F₂)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
