module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExact
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank

/-!
# Multiplicativity of Determinant on Finite Direct Sums

Deduces `det_biprod` (`det (E₁ ⊞ E₂) = det E₁ * det E₂`) and `det_pi`
(`det (⨁_{i ∈ ι} E_i) = ∏_i det (E_i)`) from `det_shortExact`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Determinant of a binary direct sum:** if `E.obj ≅ E₁.obj ⊞ E₂.obj` with constant ranks
`r₁, r₂`, then `det E = det E₁ * det E₂`. -/
theorem det_biprod {S : Scheme.{0}} (E₁ E₂ E : FiniteLocallyFreeSheaf S)
    {r₁ r₂ : ℕ} (h₁ : ∀ x : S, E₁.rank x = r₁) (h₂ : ∀ x : S, E₂.rank x = r₂)
    (hE : ∀ x : S, E.rank x = r₁ + r₂) (e : E.obj ≅ E₁.obj ⊞ E₂.obj) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det E) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det E₁) *
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det E₂) := by
  let f : E₁.obj ⟶ E.obj := biprod.inl ≫ e.inv
  let q : E.obj ⟶ E₂.obj := e.hom ≫ biprod.snd
  have w : f ≫ q = 0 := by simp [f, q]
  let sp : (ShortComplex.mk f q w).Splitting :=
    { r := e.hom ≫ biprod.fst
      s := biprod.inr ≫ e.inv
      f_r := by simp [f]
      s_g := by simp [q]
      id := by
        dsimp [f, q]
        calc e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv + e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv
            = e.hom ≫ ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv) := by
              rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc]
          _ = 𝟙 E.obj := by rw [biprod.total, Category.id_comp, e.hom_inv_id] }
  exact det_shortExact E₁ E E₂ h₁ h₂ hE sp.shortExact

/-- Underlying sheaf of `E₁ ⊞ E₂` in `FiniteLocallyFreeSheaf S` is `E₁.obj ⊞ E₂.obj`. -/
def flfBiprodObjIso {S : Scheme.{0}} (E₁ E₂ : FiniteLocallyFreeSheaf S) :
    (E₁ ⊞ E₂).obj ≅ E₁.obj ⊞ E₂.obj :=
  let ι := (Scheme.Modules.isFiniteLocallyFree S).ι
  { hom := biprod.lift (ι.map (biprod.fst (X := E₁) (Y := E₂)))
      (ι.map (biprod.snd (X := E₁) (Y := E₂)))
    inv := biprod.desc (ι.map (biprod.inl (X := E₁) (Y := E₂)))
      (ι.map (biprod.inr (X := E₁) (Y := E₂)))
    hom_inv_id := by
      rw [biprod.lift_desc]
      have htot := congrArg ι.map (biprod.total (X := E₁) (Y := E₂))
      rw [Functor.map_add, Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id] at htot
      exact htot
    inv_hom_id := by
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, Category.id_comp,
            biprod.inl_fst]
          rw [← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]; rfl
        · simp [← Functor.map_comp]
      · apply biprod.hom_ext
        · simp [← Functor.map_comp]
        · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.id_comp,
            biprod.inr_snd]
          rw [← Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]; rfl }

/-- **Determinant of a finite direct sum:** if `F.obj ≅ ⨁ i, (E i).obj` with constant ranks,
then `det F = ∏ i, det (E i)`. -/
theorem det_pi {S : Scheme.{0}} {ι : Type} [Fintype ι]
    (E : ι → FiniteLocallyFreeSheaf S) (r : ι → ℕ) (hE : ∀ i (x : S), (E i).rank x = r i)
    (F : FiniteLocallyFreeSheaf S) (hF : ∀ x : S, F.rank x = ∑ i, r i)
    (e : F.obj ≅ ⨁ (fun i : ι ↦ (E i).obj)) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det F) =
      ∏ i, LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E i)) := by
  revert E r F
  refine Fintype.induction_empty_option (P := fun ι _ ↦
    ∀ (E : ι → FiniteLocallyFreeSheaf S) (r : ι → ℕ),
      (∀ i (x : S), (E i).rank x = r i) → (F : FiniteLocallyFreeSheaf S) →
      (∀ x : S, F.rank x = ∑ i, r i) → (F.obj ≅ ⨁ (fun i : ι ↦ (E i).obj)) →
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det F) =
        ∏ i, LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E i))) ?_ ?_ ?_ ι
  · intro α β hβ eqv ih E r hE F hF e
    let _ : Fintype α := Fintype.ofEquiv β eqv.symm
    let e' : F.obj ≅ ⨁ (fun a : α ↦ (E (eqv a)).obj) :=
      e ≪≫ (biproduct.reindex eqv (fun b : β ↦ (E b).obj)).symm
    rw [ih (fun a ↦ E (eqv a)) (fun a ↦ r (eqv a)) (fun a x ↦ hE (eqv a) x) F
      (fun x ↦ (hF x).trans (Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl)).symm) e']
    exact Fintype.prod_equiv eqv _ _ (fun _ ↦ rfl)
  · intro E r _ F hF _
    have hF0 : ∀ x : S, F.rank x = 0 := fun x ↦ by simpa using hF x
    let F0 : FiniteLocallyFreeSheaf.FixedRank S 0 :=
      ⟨F, (FiniteLocallyFreeSheaf.isConstantRank_iff F 0).mpr hF0⟩
    let hdet : FiniteLocallyFreeSheaf.det F ≅ InvertibleSheaf.trivial S :=
      FiniteLocallyFreeSheaf.detIsoDeterminant F0 ≪≫
        (FiniteLocallyFreeSheaf.determinantZeroIso S).app F0
    rw [Fintype.prod_empty, ← LineBundleClass.mk_trivial]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible S).ι.mapIso hdet⟩
  · intro α _ ih E r hE F hF e
    let G : FiniteLocallyFreeSheaf S := ⨁ (fun a : α ↦ E (some a))
    let eG : G.obj ≅ ⨁ (fun a : α ↦ (E (some a)).obj) :=
      (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree S)).mapBiproduct (fun a : α ↦ E (some a))
    let Ffam : Option α → S.Modules := fun i ↦ (E i).obj
    have hι0 : biproduct.ι Ffam none ≫ (biproduct.lift fun a ↦ biproduct.π Ffam (some a)) = 0 := by
      apply biproduct.hom_ext; intro a; simp [Ffam]
    have hπ0 : (biproduct.desc fun a ↦ biproduct.ι Ffam (some a)) ≫ biproduct.π Ffam none = 0 := by
      apply biproduct.hom_ext'; intro a; simp [Ffam]
    have hdl : (biproduct.desc fun a ↦ biproduct.ι Ffam (some a)) ≫
        (biproduct.lift fun a ↦ biproduct.π Ffam (some a)) = 𝟙 _ := by
      apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
      by_cases hab : a = b
      · subst hab; simp [Ffam]
      · simp [Ffam, hab]
    let eOpt : (⨁ Ffam) ≅ (E none).obj ⊞ G.obj :=
      { hom := biprod.lift (biproduct.π Ffam none)
          ((biproduct.lift fun a ↦ biproduct.π Ffam (some a)) ≫ eG.inv)
        inv := biprod.desc (biproduct.ι Ffam none)
          (eG.hom ≫ biproduct.desc fun a ↦ biproduct.ι Ffam (some a))
        hom_inv_id := by
          apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
          rw [Category.comp_id, ← Category.assoc, Category.assoc _ (biprod.lift _ _),
            biprod.lift_desc, Preadditive.comp_add, Preadditive.add_comp]
          cases i with
          | none =>
            have hterm2 : biproduct.ι Ffam none ≫
                (((biproduct.lift fun a ↦ biproduct.π Ffam (some a)) ≫ eG.inv) ≫
                  (eG.hom ≫ biproduct.desc fun a ↦ biproduct.ι Ffam (some a))) = 0 := by
              calc _ = (biproduct.ι Ffam none ≫ biproduct.lift fun a ↦ biproduct.π Ffam (some a)) ≫
                    eG.inv ≫ eG.hom ≫ biproduct.desc fun a ↦ biproduct.ι Ffam (some a) := by
                    simp [Category.assoc]
                _ = 0 := by rw [hι0, zero_comp]
            rw [hterm2, zero_comp, add_zero, ← Category.assoc (biproduct.ι Ffam none),
              biproduct.ι_π_self, Category.id_comp]
          | some a =>
            have hterm1 : biproduct.ι Ffam (some a) ≫ biproduct.π Ffam none ≫ biproduct.ι Ffam none = 0 := by
              rw [← Category.assoc, biproduct.ι_π_ne _ (Option.some_ne_none a), zero_comp]
            rw [hterm1, zero_comp, zero_add]
            have hstep : biproduct.ι Ffam (some a) ≫
                (((biproduct.lift fun c ↦ biproduct.π Ffam (some c)) ≫ eG.inv) ≫
                  (eG.hom ≫ biproduct.desc fun c ↦ biproduct.ι Ffam (some c))) =
                biproduct.ι Ffam (some a) := by
              calc _ = ((biproduct.ι Ffam (some a) ≫ biproduct.lift fun c ↦ biproduct.π Ffam (some c)) ≫
                        (eG.inv ≫ eG.hom)) ≫ biproduct.desc fun c ↦ biproduct.ι Ffam (some c) := by
                      simp [Category.assoc]
                _ = biproduct.ι (fun c : α ↦ (E (some c)).obj) a ≫
                      biproduct.desc fun c ↦ biproduct.ι Ffam (some c) := by
                      rw [eG.inv_hom_id, Category.comp_id]; congr 1
                      apply biproduct.hom_ext; intro c
                      by_cases hac : a = c
                      · subst hac; simp [Ffam]
                      · simp [Ffam, hac]
                _ = biproduct.ι Ffam (some a) := biproduct.ι_desc _ a
            rw [hstep]
        inv_hom_id := by
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · simp [Ffam, Category.assoc]
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
                Category.id_comp, biprod.inl_snd]
              rw [← Category.assoc _ _ eG.inv, hι0, zero_comp]
          · apply biprod.hom_ext
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
                Category.id_comp, biprod.inr_fst]
              rw [hπ0, comp_zero]
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
                Category.id_comp, biprod.inr_snd]
              rw [← Category.assoc (biproduct.desc _), hdl, Category.id_comp, eG.hom_inv_id] }
    have hG_rk : ∀ x : S, G.rank x = ∑ a : α, r (some a) := fun x ↦ by
      have hsum : (E none).rank x + G.rank x = F.rank x := by
        rw [← FiniteLocallyFreeSheaf.rank_biprod_apply (E none) G x]
        exact (congrArg (fun q : LocallyConstant S ℕ ↦ q x)
          (FiniteLocallyFreeSheaf.rank_eq_of_iso (e ≪≫ eOpt ≪≫ (flfBiprodObjIso (E none) G).symm))).symm
      have htot := (hF x).trans (Fintype.sum_option (fun i ↦ r i))
      rw [hE none x] at hsum; omega
    rw [Fintype.prod_option, ← ih (fun a ↦ E (some a)) (fun a ↦ r (some a))
      (fun a x ↦ hE (some a) x) G hG_rk eG]
    exact det_biprod (E none) G F (hE none) hG_rk
      (fun x ↦ (hF x).trans (Fintype.sum_option (fun i ↦ r i))) (e ≪≫ eOpt)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
