module

public import Mathlib.RingTheory.Henselian
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.Neron.MappingProperty
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FormallySmooth
import TauCeti.RingTheory.Henselian.Etale

/-! # Néron–Hensel torsion and Tate module comparison -/
@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.NumberTheory.SemistableReduction
universe u

/-! ### Section 1: Étaleness of `[m]` and `G[m]` -/
private lemma factor_fromSpec {X : Scheme.{u}} {B : CommRingCat.{u}} {W : X.Opens} (hW : IsAffineOpen W) (u : Spec B ⟶ X)
    (hu : ∀ b : Spec B, u b ∈ W) : ∃ φ : Γ(X, W) ⟶ B, Spec.map φ ≫ hW.fromSpec = u := by
  have hsub : Set.range u ⊆ Set.range hW.fromSpec := by rintro _ ⟨b, rfl⟩; rw [hW.range_fromSpec]; exact hu b
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift hW.fromSpec u hsub); exact ⟨φ, by rw [hφ, IsOpenImmersion.lift_fac]⟩
private lemma appLE_comp_eq {X Y Z : Scheme.{u}} {B : CommRingCat.{u}} {W : Z.Opens} (hW : IsAffineOpen W) {U : Y.Opens} (hU : IsAffineOpen U)
    {W' : X.Opens} (hW' : IsAffineOpen W') {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} (h₁ : W' ≤ g₁ ⁻¹ᵁ U) (h₂ : U ≤ g₂ ⁻¹ᵁ W) {φ' : Γ(X, W') ⟶ B} {φv : Γ(Z, W) ⟶ B}
    (h : Spec.map φ' ≫ hW'.fromSpec ≫ g₁ ≫ g₂ = Spec.map φv ≫ hW.fromSpec) : g₂.appLE W U h₂ ≫ g₁.appLE U W' h₁ ≫ φ' = φv :=
  Spec.map_injective <| by rw [← cancel_mono hW.fromSpec, Spec.map_comp_assoc, Spec.map_comp_assoc, hW.SpecMap_appLE_fromSpec g₂ hU h₂, hU.SpecMap_appLE_fromSpec_assoc g₁ hW' h₁]; exact h
private def addDerivHom {A B : CommRingCat.{u}} {I : Ideal B} (hI : ∀ {x y : B}, x ∈ I → y ∈ I → x * y = 0) (φ₀ : A ⟶ B) (D : A → B)
    (hmem : ∀ a, D a ∈ I) (hadd : ∀ a b, D (a + b) = D a + D b) (hmul : ∀ a b, D (a * b) = φ₀ a * D b + φ₀ b * D a) (hone : D 1 = 0) : A ⟶ B :=
  CommRingCat.ofHom
    { toFun a := φ₀ a + D a
      map_one' := by simp [hone]
      map_zero' := by have := hadd 0 0; simp at this; simp [this]
      map_add' a b := by simp only [map_add, hadd]; ring
      map_mul' a b := by rw [map_mul, hmul]; linear_combination -hI (hmem a) (hmem b) }
private lemma sub_mul_leibniz {A B : CommRingCat.{u}} {I : Ideal B} (hI : ∀ {x y : B}, x ∈ I → y ∈ I → x * y = 0)
    {φ φ₀ : A ⟶ B} (hmod : ∀ a, φ a - φ₀ a ∈ I) (a b : A) : φ (a * b) - φ₀ (a * b) = φ₀ a * (φ b - φ₀ b) + φ₀ b * (φ a - φ₀ a) := by
  rw [map_mul, map_mul]; linear_combination hI (hmod a) (hmod b)

/-- Multiplication by `m : ℕ` on a smooth commutative group scheme over `Spec R` is étale when `IsUnit (m : R)`. -/
theorem etale_zpow_of_smooth_of_isUnit {R : Type u} [CommRing R] (G : CommGrp (Over (Spec (.of R))))
    [Smooth G.X.hom] {m : ℕ} (hm : IsUnit (m : R)) : Etale ((CommGrp.forget₂Grp _).map (m : End G).asHom).hom.hom.left := by
  rw [CommGrp.forget₂Grp_map_hom, CommGrp.natCast_hom_hom_hom]
  let f : G.X.left ⟶ G.X.left := (𝟙 G.X ^ m).left
  let inl : G.X ⟶ G.X ⊗ G.X := lift (𝟙 G.X) (toUnit G.X ≫ η[G.X]); let inr : G.X ⟶ G.X ⊗ G.X := lift (toUnit G.X ≫ η[G.X]) (𝟙 G.X)
  have hη0 : η[G.X] ≫ toUnit G.X ≫ η[G.X] = η[G.X] := by rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have hinl_mul : inl ≫ μ[G.X] = 𝟙 G.X := by simp [inl]
  have hinr_mul : inr ≫ μ[G.X] = 𝟙 G.X := by simp [inr]
  have hlocal : ∀ x : G.X.left, ∃ V : G.X.left.Opens, x ∈ V ∧ Etale (V.ι ≫ f) := fun x ↦ by
    let s := G.X.hom x; let e_s := η[G.X].left s; let e2_s := inl.left e_s
    obtain ⟨W, hW, heW, -⟩ := exists_isAffineOpen_mem_and_subset (x := e_s) (U := ⊤) trivial
    obtain ⟨U₂, hU₂, heU₂, hU₂le⟩ := exists_isAffineOpen_mem_and_subset (x := e2_s) (U := (μ[G.X].left ⁻¹ᵁ W) ⊓ ((fst G.X G.X).left ⁻¹ᵁ W) ⊓ ((snd G.X G.X).left ⁻¹ᵁ W))
      ⟨⟨show μ[G.X].left e2_s ∈ W by rwa [show μ[G.X].left e2_s = e_s by change (inl ≫ μ[G.X]).left e_s = e_s; rw [hinl_mul]; rfl],
        show (fst G.X G.X).left e2_s ∈ W by rwa [show (fst G.X G.X).left e2_s = e_s by change (inl ≫ fst G.X G.X).left e_s = e_s; rw [lift_fst]; rfl]⟩,
        show (snd G.X G.X).left e2_s ∈ W by rwa [show (snd G.X G.X).left e2_s = e_s from congrArg (fun k : 𝟙_ _ ⟶ G.X ↦ k.left s) (by rw [lift_snd, hη0] : η[G.X] ≫ inl ≫ snd G.X G.X = η[G.X])]⟩
    have ⟨hU₂_mul, hU₂_fst, hU₂_snd⟩ : U₂ ≤ μ[G.X].left ⁻¹ᵁ W ∧ U₂ ≤ (fst G.X G.X).left ⁻¹ᵁ W ∧ U₂ ≤ (snd G.X G.X).left ⁻¹ᵁ W := ⟨hU₂le.trans (inf_le_left.trans inf_le_left), hU₂le.trans (inf_le_left.trans inf_le_right), hU₂le.trans inf_le_right⟩
    obtain ⟨W', hW', heW', hW'le⟩ := exists_isAffineOpen_mem_and_subset (x := e_s) (U := W ⊓ (inl.left ⁻¹ᵁ U₂) ⊓ (inr.left ⁻¹ᵁ U₂))
      ⟨⟨heW, heU₂⟩, show inr.left e_s ∈ U₂ by rwa [show inr.left e_s = e2_s from congrArg (fun k : 𝟙_ _ ⟶ G.X ⊗ G.X ↦ k.left s) (CartesianMonoidalCategory.hom_ext (η[G.X] ≫ inr) (η[G.X] ≫ inl) (by rw [Category.assoc, Category.assoc, lift_fst, lift_fst, Category.comp_id, hη0]) (by rw [Category.assoc, Category.assoc, lift_snd, lift_snd, Category.comp_id, hη0]))]⟩
    have ⟨hW'_W, hW'_inl, hW'_inr⟩ : W' ≤ W ∧ W' ≤ inl.left ⁻¹ᵁ U₂ ∧ W' ≤ inr.left ⁻¹ᵁ U₂ := ⟨hW'le.trans (inf_le_left.trans inf_le_left), hW'le.trans (inf_le_left.trans inf_le_right), hW'le.trans inf_le_right⟩
    obtain ⟨V, hV, hxV, hVle⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := G.X.hom ⁻¹ᵁ (η[G.X].left ⁻¹ᵁ W')) heW'
    refine ⟨V, hxV, ?_⟩
    have : IsAffine V.toScheme := hV
    have : LocallyOfFinitePresentation ((V.ι ≫ f) ≫ G.X.hom) := by rw [Category.assoc, Over.w (𝟙 G.X ^ m)]; infer_instance
    have : LocallyOfFinitePresentation (V.ι ≫ f) := locallyOfFinitePresentation_of_comp (V.ι ≫ f) G.X.hom
    have hFE : TauCeti.AlgebraicGeometry.FormallyEtale (V.ι ≫ f) := by
      rw [TauCeti.AlgebraicGeometry.formallyEtale_iff_existsUnique_lift_quotient]; intro B I hI g h w
      let q : Spec (.of (B ⧸ I)) ⟶ Spec B := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
      have : TauCeti.AlgebraicGeometry.IsFirstOrderThickening q := TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_quotient_mk hI
      let h₀ := h ≫ G.X.hom; let qOver : Over.mk (q ≫ h₀) ⟶ Over.mk h₀ := Over.homMk q rfl
      have hmul0 {a b : B} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by have hab : a * b ∈ I ^ 2 := (by rw [pow_two]; exact Ideal.mul_mem_mul ha hb); rwa [hI, Ideal.mem_bot] at hab
      have hq_g : g ≫ V.ι ≫ G.X.hom = q ≫ h₀ := (by rw [Category.assoc, Category.assoc, Over.w (𝟙 G.X ^ m)] : g ≫ V.ι ≫ G.X.hom = (g ≫ V.ι ≫ f) ≫ G.X.hom).trans (by rw [w, Category.assoc])
      obtain ⟨z₀, hz₀_q, hz₀_h₀⟩ := TauCeti.AlgebraicGeometry.FormallySmooth.exists_lift (f := V.ι ≫ G.X.hom) q g h₀ hq_g
      let z₀G : Over.mk h₀ ⟶ G.X := Over.homMk (z₀ ≫ V.ι) (by simpa [Category.assoc] using hz₀_h₀); let hG : Over.mk h₀ ⟶ G.X := Over.homMk h rfl
      have hh₀_in (b : Spec B) : (1 : Over.mk h₀ ⟶ G.X).left b ∈ W' := by obtain ⟨t, rfl⟩ := q.surjective b; have hmem : η[G.X].left ((g ≫ V.ι ≫ G.X.hom) t) ∈ W' := hVle (g t).property; rw [hq_g] at hmem; simpa [Hom.one_def] using hmem
      have hu_in_W' (u : Over.mk h₀ ⟶ G.X) (hu : qOver ≫ u = 1) (b : Spec B) : u.left b ∈ W' := by obtain ⟨t, rfl⟩ := q.surjective b; change (qOver ≫ u).left t ∈ W'; rw [hu, show (1 : Over.mk (q ≫ h₀) ⟶ G.X).left t = (1 : Over.mk h₀ ⟶ G.X).left (q t) by simp [Hom.one_def]]; exact hh₀_in (q t)
      obtain ⟨φ₀', hφ₀'⟩ := factor_fromSpec hW' (1 : Over.mk h₀ ⟶ G.X).left hh₀_in; obtain ⟨φ₀, hφ₀⟩ := factor_fromSpec hW (1 : Over.mk h₀ ⟶ G.X).left (fun b ↦ hW'_W (hh₀_in b))
      obtain ⟨ψ₀, hψ₀⟩ := factor_fromSpec hU₂ (lift (1 : Over.mk h₀ ⟶ G.X) 1).left (fun b ↦ by rw [← (CartesianMonoidalCategory.hom_ext _ _ (by simp [inl, Hom.one_def]) (by simp [inl, Hom.one_def]) : (1 : Over.mk h₀ ⟶ G.X) ≫ inl = lift 1 1)]; exact hW'_inl (hh₀_in b))
      let K := {u : Over.mk h₀ ⟶ G.X // qOver ≫ u = 1}
      let toRing (u : K) : Γ(G.X.left, W) ⟶ B := (factor_fromSpec hW u.val.left (fun b ↦ hW'_W (hu_in_W' u.val u.property b))).choose
      have htoRing (u : K) : Spec.map (toRing u) ≫ hW.fromSpec = u.val.left := (factor_fromSpec hW u.val.left (fun b ↦ hW'_W (hu_in_W' u.val u.property b))).choose_spec
      have toRing_inj {u₁ u₂ : K} (heq : toRing u₁ = toRing u₂) : u₁ = u₂ := Subtype.ext <| Over.OverMorphism.ext <| by rw [← htoRing u₁, ← htoRing u₂, heq]
      have toRing_one : toRing ⟨1, MonObj.comp_one _⟩ = φ₀ := Spec.map_injective ((cancel_mono hW.fromSpec).1 ((htoRing _).trans hφ₀.symm))
      have hmod {U : G.X.left.Opens} (hU : IsAffineOpen U) (u : K) {φ φ0 : Γ(G.X.left, U) ⟶ B} (hφ : Spec.map φ ≫ hU.fromSpec = u.val.left)
          (hφ0 : Spec.map φ0 ≫ hU.fromSpec = (1 : Over.mk h₀ ⟶ G.X).left) (a : Γ(G.X.left, U)) : φ a - φ0 a ∈ I := by
        have hqeq : φ ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = φ0 ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) := Spec.map_injective <| by rw [← cancel_mono hU.fromSpec, Spec.map_comp_assoc, Spec.map_comp_assoc, hφ, hφ0]; exact congrArg Over.Hom.left (u.property.trans (MonObj.comp_one qOver).symm)
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact congrArg (fun k : Γ(G.X.left, U) ⟶ CommRingCat.of (B ⧸ I) ↦ k a) hqeq
      have htoRing_mul (u₁ u₂ : K) (a : Γ(G.X.left, W)) : toRing ⟨u₁.val * u₂.val, by rw [MonObj.comp_mul, u₁.property, u₂.property, one_mul]⟩ a - φ₀ a = (toRing u₁ a - φ₀ a) + (toRing u₂ a - φ₀ a) := by
        obtain ⟨φ₁', hφ₁'⟩ := factor_fromSpec hW' u₁.val.left (hu_in_W' _ u₁.property); obtain ⟨φ₂', hφ₂'⟩ := factor_fromSpec hW' u₂.val.left (hu_in_W' _ u₂.property)
        let inlR := inl.left.appLE U₂ W' hW'_inl; let inrR := inr.left.appLE U₂ W' hW'_inr
        have hcomp0 (g₁ : G.X ⟶ G.X ⊗ G.X) (h₁ : W' ≤ g₁.left ⁻¹ᵁ U₂) (h1 : (1 : Over.mk h₀ ⟶ G.X) ≫ g₁ = lift 1 1) (z : Γ(_, U₂)) : φ₀' (g₁.left.appLE U₂ W' h₁ z) = ψ₀ z := by
          simpa [CommRingCat.comp_apply] using congrArg (fun k : Γ(_, U₂) ⟶ B ↦ k z) (Spec.map_injective <| by rw [← cancel_mono hU₂.fromSpec, Spec.map_comp_assoc, hU₂.SpecMap_appLE_fromSpec g₁.left hW' h₁, ← Category.assoc, hφ₀', hψ₀]; exact congrArg Over.Hom.left h1 : g₁.left.appLE U₂ W' h₁ ≫ φ₀' = ψ₀)
        have hinl0 := hcomp0 inl hW'_inl (CartesianMonoidalCategory.hom_ext _ _ (by simp [inl, Hom.one_def]) (by simp [inl, Hom.one_def]))
        have hinr0 := hcomp0 inr hW'_inr (CartesianMonoidalCategory.hom_ext _ _ (by simp [inr, Hom.one_def]) (by simp [inr, Hom.one_def]))
        let ψ := addDerivHom hmul0 ψ₀ (fun x ↦ (φ₁' (inlR x) - φ₀' (inlR x)) + (φ₂' (inrR x) - φ₀' (inrR x)))
          (fun x ↦ I.add_mem (hmod hW' u₁ hφ₁' hφ₀' _) (hmod hW' u₂ hφ₂' hφ₀' _)) (fun x y ↦ by simp only [map_add]; ring) (fun x y ↦ by
            rw [show inlR (x * y) = inlR x * inlR y from map_mul _ x y, show inrR (x * y) = inrR x * inrR y from map_mul _ x y, sub_mul_leibniz hmul0 (hmod hW' u₁ hφ₁' hφ₀') (inlR x) (inlR y), sub_mul_leibniz hmul0 (hmod hW' u₂ hφ₂' hφ₀') (inrR x) (inrR y), hinl0 x, hinl0 y, hinr0 x, hinr0 y]; ring) (by simp)
        have hψ_eval (g₂ : G.X ⊗ G.X ⟶ G.X) (h₂ : U₂ ≤ g₂.left ⁻¹ᵁ W) (v₁ v₂ : K) (hv₁ : u₁.val ≫ inl ≫ g₂ = v₁.val) (hv₂ : u₂.val ≫ inr ≫ g₂ = v₂.val)
            (h1₁ : (1 : Over.mk h₀ ⟶ G.X) ≫ inl ≫ g₂ = 1) (h1₂ : (1 : Over.mk h₀ ⟶ G.X) ≫ inr ≫ g₂ = 1) (b : Γ(G.X.left, W)) : ψ (g₂.left.appLE W U₂ h₂ b) = toRing v₁ b + toRing v₂ b - φ₀ b := by
          have ec (g₁ : G.X ⟶ G.X ⊗ G.X) (h₁ : W' ≤ g₁.left ⁻¹ᵁ U₂) (u v : Over.mk h₀ ⟶ G.X) (φ' : Γ(G.X.left, W') ⟶ B) (hφ' : Spec.map φ' ≫ hW'.fromSpec = u.left)
              (φv : Γ(G.X.left, W) ⟶ B) (hφv : Spec.map φv ≫ hW.fromSpec = v.left) (huv : u ≫ g₁ ≫ g₂ = v) : φ' (g₁.left.appLE U₂ W' h₁ (g₂.left.appLE W U₂ h₂ b)) = φv b :=
            congrArg (fun k : Γ(G.X.left, W) ⟶ B ↦ k b) <| appLE_comp_eq hW hU₂ hW' h₁ h₂ (by rw [← Category.assoc, hφ', ← Over.comp_left, ← Over.comp_left, huv, hφv])
          change ψ₀ _ + ((φ₁' (inlR _) - φ₀' (inlR _)) + (φ₂' (inrR _) - φ₀' (inrR _))) = _
          dsimp only [inlR, inrR]; rw [← hinl0, ec inl hW'_inl 1 1 φ₀' hφ₀' φ₀ hφ₀ h1₁, ec inl hW'_inl _ _ φ₁' hφ₁' _ (htoRing v₁) hv₁, ec inr hW'_inr _ _ φ₂' hφ₂' _ (htoRing v₂) hv₂, ec inr hW'_inr 1 1 φ₀' hφ₀' φ₀ hφ₀ h1₂]; ring
        have hψ_fst : (fst G.X G.X).left.appLE W U₂ hU₂_fst ≫ ψ = toRing u₁ := by ext b; simpa [CommRingCat.comp_apply, toRing_one] using hψ_eval (fst G.X G.X) hU₂_fst u₁ ⟨1, MonObj.comp_one _⟩ (by rw [lift_fst, Category.comp_id]) (by rw [lift_fst, ← Category.assoc, comp_toUnit]; rfl) (by rw [lift_fst, Category.comp_id]) (by rw [lift_fst, ← Category.assoc, comp_toUnit]; rfl) b
        have hψ_snd : (snd G.X G.X).left.appLE W U₂ hU₂_snd ≫ ψ = toRing u₂ := by ext b; simpa [CommRingCat.comp_apply, toRing_one] using hψ_eval (snd G.X G.X) hU₂_snd ⟨1, MonObj.comp_one _⟩ u₂ (by rw [lift_snd, ← Category.assoc, comp_toUnit]; rfl) (by rw [lift_snd, Category.comp_id]) (by rw [lift_snd, ← Category.assoc, comp_toUnit]; rfl) (by rw [lift_snd, Category.comp_id]) b
        have hpair : Spec.map ψ ≫ hU₂.fromSpec = (lift u₁.val u₂.val).left := pullback.hom_ext
          (by rw [Category.assoc, ← Over.fst_left, ← hW.SpecMap_appLE_fromSpec _ hU₂ hU₂_fst, ← Spec.map_comp_assoc, hψ_fst, htoRing u₁, ← Over.comp_left, lift_fst])
          (by rw [Category.assoc, ← Over.snd_left, ← hW.SpecMap_appLE_fromSpec _ hU₂ hU₂_snd, ← Spec.map_comp_assoc, hψ_snd, htoRing u₂, ← Over.comp_left, lift_snd])
        have hmul_eq : μ[G.X].left.appLE W U₂ hU₂_mul ≫ ψ = toRing ⟨u₁.val * u₂.val, by rw [MonObj.comp_mul, u₁.property, u₂.property, one_mul]⟩ :=
          Spec.map_injective <| by rw [← cancel_mono hW.fromSpec, Spec.map_comp_assoc, hW.SpecMap_appLE_fromSpec _ hU₂ hU₂_mul, ← Category.assoc, hpair, ← Over.comp_left, ← Hom.mul_def, htoRing]
        rw [← congrArg (fun k : Γ(G.X.left, W) ⟶ B ↦ k a) hmul_eq, CommRingCat.comp_apply, hψ_eval μ[G.X] hU₂_mul u₁ u₂ (by rw [hinl_mul, Category.comp_id]) (by rw [hinr_mul, Category.comp_id]) (by rw [hinl_mul, Category.comp_id]) (by rw [hinr_mul, Category.comp_id]) a]; ring
      have htoRing_pow (k : ℕ) (u : K) (a : Γ(G.X.left, W)) : toRing ⟨u.val ^ k, by rw [MonObj.comp_pow, u.property, one_pow]⟩ a - φ₀ a = (k : B) * (toRing u a - φ₀ a) := by
        induction k with
        | zero => simp [toRing_one]
        | succ k ih => rw [show (⟨u.val ^ (k + 1), by rw [MonObj.comp_pow, u.property, one_pow]⟩ : K) = ⟨u.val ^ k * u.val, by rw [MonObj.comp_mul, MonObj.comp_pow, u.property, one_pow, one_mul]⟩ from Subtype.ext (pow_succ u.val k), htoRing_mul ⟨u.val ^ k, by rw [MonObj.comp_pow, u.property, one_pow]⟩ u a, ih, Nat.cast_succ]; ring
      obtain ⟨c, hc⟩ := (by simpa only [map_natCast] using hm.map (Spec.preimage h₀).hom : IsUnit (m : B)).exists_left_inv
      have hexists_root (v : K) : ∃! u : K, u.val ^ m = v.val := by
        let D (a : Γ(G.X.left, W)) : B := c * (toRing v a - φ₀ a); have hD_mem (a) : D a ∈ I := I.mul_mem_left c (hmod hW v (htoRing v) hφ₀ a)
        let φu := addDerivHom hmul0 φ₀ D hD_mem (fun a b ↦ by simp only [D, map_add]; ring) (fun a b ↦ by have := sub_mul_leibniz hmul0 (hmod hW v (htoRing v) hφ₀) a b; dsimp only [D]; rw [this]; ring) (by simp [D])
        have hφu_over : Spec.map φu ≫ hW.fromSpec ≫ G.X.hom = h₀ := by
          have hle : W ≤ G.X.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
          have hπ : G.X.hom.appLE ⊤ W hle ≫ φu = G.X.hom.appLE ⊤ W hle ≫ φ₀ := by
            ext r
            have hvr : toRing v (G.X.hom.appLE ⊤ W hle r) = φ₀ (G.X.hom.appLE ⊤ W hle r) := by
              simpa [CommRingCat.comp_apply] using congrArg (fun k : Γ(_, ⊤) ⟶ B ↦ k r) (Spec.map_injective <| by rw [← cancel_mono (isAffineOpen_top (Spec (.of R))).fromSpec, Spec.map_comp_assoc, Spec.map_comp_assoc, (isAffineOpen_top _).SpecMap_appLE_fromSpec G.X.hom hW hle, ← Category.assoc, ← Category.assoc, htoRing v, hφ₀, Over.w v.val, Over.w 1] : G.X.hom.appLE ⊤ W hle ≫ toRing v = G.X.hom.appLE ⊤ W hle ≫ φ₀)
            change φ₀ (G.X.hom.appLE ⊤ W hle r) + c * (toRing v (G.X.hom.appLE ⊤ W hle r) - φ₀ (G.X.hom.appLE ⊤ W hle r)) = φ₀ (G.X.hom.appLE ⊤ W hle r); rw [hvr]; ring
          rw [← (isAffineOpen_top (Spec (.of R))).SpecMap_appLE_fromSpec G.X.hom hW hle, ← Spec.map_comp_assoc, hπ, Spec.map_comp_assoc, (isAffineOpen_top _).SpecMap_appLE_fromSpec G.X.hom hW hle, ← Category.assoc, hφ₀, Over.w 1]; rfl
        let uG : Over.mk h₀ ⟶ G.X := Over.homMk (Spec.map φu ≫ hW.fromSpec) hφu_over
        have huG_q : qOver ≫ uG = 1 := Over.OverMorphism.ext <| by
          have hqm : φu ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = φ₀ ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) := by ext a; change Ideal.Quotient.mk I (φ₀ a + D a) = Ideal.Quotient.mk I (φ₀ a); rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (hD_mem a), add_zero]
          change q ≫ Spec.map φu ≫ hW.fromSpec = (1 : Over.mk (q ≫ h₀) ⟶ G.X).left; rw [← Spec.map_comp_assoc, hqm, Spec.map_comp_assoc, hφ₀]; exact congrArg Over.Hom.left (MonObj.comp_one (M := G.X) qOver)
        let u : K := ⟨uG, huG_q⟩; have htoRing_u : toRing u = φu := Spec.map_injective ((cancel_mono hW.fromSpec).1 (htoRing u))
        refine ⟨u, congrArg Subtype.val <| toRing_inj (u₁ := ⟨u.val ^ m, by rw [MonObj.comp_pow, u.property, one_pow]⟩) (u₂ := v) <| CommRingCat.hom_ext <| RingHom.ext fun a ↦ ?_, fun u' hu' ↦ toRing_inj <| CommRingCat.hom_ext <| RingHom.ext fun a ↦ ?_⟩
        · have h1 := htoRing_pow m u a; rw [htoRing_u, show φu a - φ₀ a = c * (toRing v a - φ₀ a) by change φ₀ a + D a - φ₀ a = _; simp [D]] at h1; linear_combination h1 + (toRing v a - φ₀ a) * hc
        · have h1 := htoRing_pow m u' a; rw [show (⟨u'.val ^ m, by rw [MonObj.comp_pow, u'.property, one_pow]⟩ : K) = v from Subtype.ext hu'] at h1; rw [htoRing_u]; change toRing u' a = φ₀ a + c * (toRing v a - φ₀ a); linear_combination (toRing u' a - φ₀ a) * hc.symm - c * h1
      have hv_q : qOver ≫ (hG / z₀G ^ m) = 1 := by
        let gV : Over.mk (q ≫ h₀) ⟶ G.X := Over.homMk (g ≫ V.ι) (by rw [Category.assoc, hq_g]; rfl)
        have h1 : qOver ≫ z₀G = gV := Over.OverMorphism.ext (by simp [qOver, z₀G, gV, reassoc_of% hz₀_q])
        have h2 : qOver ≫ hG = (qOver ≫ z₀G) ^ m := by rw [h1, ← Category.comp_id gV, ← MonObj.comp_pow]; exact Over.OverMorphism.ext (by simpa [qOver, hG, gV, f] using w.symm)
        rw [GrpObj.comp_div, MonObj.comp_pow, h2, div_self']
      obtain ⟨u, hu_pow, hu_uniq⟩ := hexists_root ⟨hG / z₀G ^ m, hv_q⟩
      let lG : Over.mk h₀ ⟶ G.X := z₀G * u.val
      have hlG_q : q ≫ lG.left = g ≫ V.ι := by simpa [qOver, z₀G, reassoc_of% hz₀_q] using congrArg Over.Hom.left (show qOver ≫ lG = qOver ≫ z₀G by rw [MonObj.comp_mul, u.property, mul_one])
      have hlG_range : Set.range lG.left ⊆ Set.range V.ι := by rintro _ ⟨b, rfl⟩; obtain ⟨t, rfl⟩ := q.surjective b; rw [← Scheme.Hom.comp_apply, hlG_q, Scheme.Hom.comp_apply]; exact ⟨g t, rfl⟩
      let l := IsOpenImmersion.lift V.ι lG.left hlG_range; have hl_fac : l ≫ V.ι = lG.left := IsOpenImmersion.lift_fac V.ι lG.left hlG_range
      refine ⟨l, ⟨(cancel_mono V.ι).1 (by rw [Category.assoc, hl_fac, hlG_q]), by rw [← Category.assoc, hl_fac]; exact congrArg Over.Hom.left (show lG ≫ 𝟙 G.X ^ m = hG by rw [MonObj.comp_pow, Category.comp_id, mul_pow, hu_pow, mul_div_cancel])⟩, fun l' ⟨hl'_q, hl'_f⟩ ↦ ?_⟩
      let l'G : Over.mk h₀ ⟶ G.X := Over.homMk (l' ≫ V.ι) (by rw [Category.assoc]; exact (by rw [Category.assoc, Category.assoc, Over.w (𝟙 G.X ^ m)] : l' ≫ V.ι ≫ G.X.hom = (l' ≫ V.ι ≫ f) ≫ G.X.hom).trans (by rw [hl'_f]; rfl))
      have hu'_q : qOver ≫ (l'G / z₀G) = 1 := by rw [GrpObj.comp_div, div_eq_one]; exact Over.OverMorphism.ext (by simp only [Over.comp_left, qOver, l'G, z₀G, q, Over.homMk_left, reassoc_of% hl'_q, reassoc_of% hz₀_q])
      have hu'_pow : (l'G / z₀G) ^ m = hG / z₀G ^ m := by rw [div_pow, show l'G ^ m = hG by rw [← Category.comp_id l'G, ← MonObj.comp_pow]; exact Over.OverMorphism.ext (by simpa [l'G, hG, f] using hl'_f)]
      exact (cancel_mono V.ι).1 (by rw [hl_fac]; exact congrArg Over.Hom.left (by simpa [lG, mul_div_cancel] using congrArg (fun k : K ↦ z₀G * k.val) (hu_uniq ⟨l'G / z₀G, hu'_q⟩ hu'_pow)))
    have : Smooth (V.ι ≫ f) := TauCeti.AlgebraicGeometry.smooth_of_formallySmooth (V.ι ≫ f); exact Etale.of_formallyUnramified_of_flat (V.ι ≫ f)
  choose V hxV hVet using hlocal
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale) V (by rw [eq_top_iff]; intro x _; exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩) hVet
/-- `G[m]` is étale over `Spec R` for smooth commutative `G` when `IsUnit (m : R)`. -/
theorem etale_torsion_of_smooth_of_isUnit {R : Type u} [CommRing R] (G : CommGrp (Over (Spec (.of R)))) [Smooth G.X.hom] {m : ℕ} (hm : IsUnit (m : R)) :
    Etale (TauCeti.GroupScheme.torsion G (m : ℤ)).X.hom := by rw [TauCeti.GroupScheme.torsion_eq_kernel]; exact Grp.etale_kernel_hom _ (by simpa only [Int.cast_natCast] using etale_zpow_of_smooth_of_isUnit G hm)

/-! ### Section 2: Point homomorphisms and Henselian torsion reduction -/
def torsionByMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (m : ℕ) : AddSubgroup.torsionBy A (m : ℤ) →+ AddSubgroup.torsionBy B (m : ℤ) where
  toFun x := ⟨f x.val, by rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)
section PointHoms
variable {S T₀ : Scheme.{u}}
def precompAddHom {G : CommGrp (Over S)} {Z₁ Z₂ : Over S} (f : Z₁ ⟶ Z₂) : Additive (Z₂ ⟶ G.X) →+ Additive (Z₁ ⟶ G.X) :=
  MonoidHom.toAdditive { toFun x := f ≫ x, map_one' := MonObj.comp_one f, map_mul' x y := MonObj.comp_mul f x y }
def postcompAddHom (Z : Over S) {G H : CommGrp (Over S)} (φ : G ⟶ H) : Additive (Z ⟶ G.X) →+ Additive (Z ⟶ H.X) :=
  MonoidHom.toAdditive { toFun x := x ≫ φ.hom.hom.hom, map_one' := MonObj.one_comp _, map_mul' x y := MonObj.mul_comp x y _ }
theorem precompAddHom_comp_postcompAddHom {G H : CommGrp (Over S)} {Z₁ Z₂ : Over S} (f : Z₁ ⟶ Z₂) (φ : G ⟶ H) :
    (precompAddHom (G := H) f).comp (postcompAddHom Z₂ φ) = (postcompAddHom Z₁ φ).comp (precompAddHom (G := G) f) := AddMonoidHom.ext fun x ↦ congrArg Additive.ofMul (Category.assoc f (Additive.toMul x) _)
def commGrpBaseChangeEquiv (s : T₀ ⟶ S) (G₀ : CommGrp (Over S)) (T : Over T₀) : (T ⟶ ((Over.pullback s).mapCommGrp.obj G₀).X) ≃* ((Over.map s).obj T ⟶ G₀.X) :=
  TauCeti.GroupScheme.baseChangePointMulEquiv s ((CommGrp.forget₂Grp _).obj G₀) T
theorem commGrpBaseChangeEquiv_naturality (s : T₀ ⟶ S) (G₀ : CommGrp (Over S)) {T U : Over T₀} (f : U ⟶ T) (p : T ⟶ ((Over.pullback s).mapCommGrp.obj G₀).X) :
    commGrpBaseChangeEquiv s G₀ U (f ≫ p) = (Over.map s).map f ≫ commGrpBaseChangeEquiv s G₀ T p := TauCeti.GroupScheme.baseChangePointMulEquiv_naturality_left s ((CommGrp.forget₂Grp _).obj G₀) f p
def baseChangePrecompAddHom (s : T₀ ⟶ S) (G₀ : CommGrp (Over S)) (T : Over T₀) (α : (Over.map s).obj T ⟶ (Over.map s).obj T) :
    Additive (T ⟶ ((Over.pullback s).mapCommGrp.obj G₀).X) →+ Additive (T ⟶ ((Over.pullback s).mapCommGrp.obj G₀).X) :=
  let e := commGrpBaseChangeEquiv s G₀ T; MonoidHom.toAdditive <| e.symm.toMonoidHom.comp <| (MonoidHom.mk' (fun p : (Over.map s).obj T ⟶ G₀.X ↦ α ≫ p) (MonObj.comp_mul α)).comp e.toMonoidHom
private lemma commGrpBaseChangeEquiv_baseChangePrecomp (s : T₀ ⟶ S) (G₀ : CommGrp (Over S)) (T : Over T₀) (α : (Over.map s).obj T ⟶ (Over.map s).obj T) (x : Additive (T ⟶ ((Over.pullback s).mapCommGrp.obj G₀).X)) :
    commGrpBaseChangeEquiv s G₀ T (Additive.toMul (baseChangePrecompAddHom s G₀ T α x)) = α ≫ commGrpBaseChangeEquiv s G₀ T (Additive.toMul x) := (commGrpBaseChangeEquiv s G₀ T).apply_symm_apply _
theorem precompAddHom_comp_baseChangePrecompAddHom (s : T₀ ⟶ S) (G₀ : CommGrp (Over S)) {T₁ T₂ : Over T₀} (f : T₁ ⟶ T₂) (α₁ : (Over.map s).obj T₁ ⟶ (Over.map s).obj T₁)
    (α₂ : (Over.map s).obj T₂ ⟶ (Over.map s).obj T₂) (hcomm : (Over.map s).map f ≫ α₂ = α₁ ≫ (Over.map s).map f) :
    (precompAddHom (G := (Over.pullback s).mapCommGrp.obj G₀) f).comp (baseChangePrecompAddHom s G₀ T₂ α₂) = (baseChangePrecompAddHom s G₀ T₁ α₁).comp (precompAddHom (G := (Over.pullback s).mapCommGrp.obj G₀) f) := by
  refine AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| (commGrpBaseChangeEquiv s G₀ T₁).injective ?_
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, show Additive.toMul (precompAddHom f _) = f ≫ _ from rfl, commGrpBaseChangeEquiv_naturality, commGrpBaseChangeEquiv_baseChangePrecomp, commGrpBaseChangeEquiv_baseChangePrecomp, show Additive.toMul (precompAddHom f x) = f ≫ Additive.toMul x from rfl, commGrpBaseChangeEquiv_naturality, ← Category.assoc, hcomm, Category.assoc]
end PointHoms
theorem isUnit_natCast_of_residueField_ne_zero {R : Type u} [CommRing R] [IsLocalRing R] {m : ℕ} (hm : (m : IsLocalRing.ResidueField R) ≠ 0) : IsUnit (m : R) :=
  (IsLocalRing.residue_ne_zero_iff_isUnit (m : R)).mp (by simpa only [map_natCast] using hm)
/-- Unique lifting of a residue-field point along an étale morphism over a Henselian local ring. -/
theorem existsUnique_lift_residue (R : Type u) [CommRing R] [HenselianLocalRing R] {U : Scheme.{u}} (f : U ⟶ Spec (.of R)) [Etale f] (s : Spec (.of (IsLocalRing.ResidueField R)) ⟶ U)
    (hs : s ≫ f = Spec.algebraMap R (IsLocalRing.ResidueField R)) : ∃! g : Spec (.of R) ⟶ U, g ≫ f = 𝟙 _ ∧ Spec.algebraMap R (IsLocalRing.ResidueField R) ≫ g = s := by
  obtain ⟨B, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := s default) (U := ⊤) (by simp)
  have hsR : Set.range s ⊆ Set.range j := by rintro _ ⟨x, rfl⟩; rwa [Subsingleton.elim x default]
  let s' := IsOpenImmersion.lift j s hsR; have hs' : s' ≫ j = s := IsOpenImmersion.lift_fac j s hsR
  obtain ⟨f', hf'⟩ := Spec.map_surjective (j ≫ f); have hEt' : Etale (Spec.map f') := hf'.symm ▸ (inferInstance : Etale (j ≫ f)); obtain ⟨ψ, hψ_eq⟩ := Spec.map_surjective s'
  have hψ : f' ≫ ψ = CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)) := Spec.map_injective (by rw [Spec.map_comp, hψ_eq, hf', ← Category.assoc, hs', hs])
  let : Algebra R B := f'.hom.toAlgebra; have : Algebra.Etale R B := RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt')
  obtain ⟨g, hg, hg_uniq⟩ := TauCeti.HenselianLocalRing.existsUnique_algHom_comp_eq ({ toRingHom := ψ.hom, commutes' r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hψ) r } : B →ₐ[R] IsLocalRing.ResidueField R)
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ j, ⟨by rw [Category.assoc, ← hf', ← Spec.map_comp, (CommRingCat.hom_ext (RingHom.ext g.commutes) : f' ≫ CommRingCat.ofHom g.toRingHom = 𝟙 _), Spec.map_id],
    by rw [← Category.assoc, ← hs', ← hψ_eq, ← (CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun hg)) : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (algebraMap R _) = ψ), Spec.map_comp]⟩, fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  have hcl : Spec.algebraMap R (IsLocalRing.ResidueField R) default = IsLocalRing.closedPoint R := PrimeSpectrum.ext (by change Ideal.comap (IsLocalRing.residue R) (⊥ : Ideal _) = IsLocalRing.maximalIdeal R; rw [← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue])
  have htR : Set.range t ⊆ Set.range j := fun _ ⟨x, hx⟩ ↦ hx ▸ (IsLocalRing.specializes_closedPoint x).mem_open (j.isOpenEmbedding.isOpen_range.preimage t.continuous)
    (show t (IsLocalRing.closedPoint R) ∈ Set.range j by rwa [show t (IsLocalRing.closedPoint R) = s default by simpa only [Scheme.Hom.comp_apply, hcl] using congrArg (fun k : Spec (.of (IsLocalRing.ResidueField R)) ⟶ U ↦ k default) ht₂])
  let t' := IsOpenImmersion.lift j t htR; have ht' : t' ≫ j = t := IsOpenImmersion.lift_fac j t htR; obtain ⟨k, hk_eq⟩ := Spec.map_surjective t'
  have hk₁ : f' ≫ k = 𝟙 _ := Spec.map_injective (by rw [Spec.map_comp, hk_eq, hf', ← Category.assoc, ht', ht₁, Spec.map_id])
  have hk₂ : k ≫ CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)) = ψ := Spec.map_injective (by rw [Spec.map_comp, hk_eq, hψ_eq, ← cancel_mono j, Category.assoc, ht', hs', ht₂])
  rw [← ht', ← hk_eq, ← CommRingCat.ofHom_hom k]; exact congrArg (· ≫ j) (congrArg (fun h : B →ₐ[R] R ↦ Spec.map (CommRingCat.ofHom h.toRingHom)) (hg_uniq { toRingHom := k.hom, commutes' r := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hk₁) r } (AlgHom.ext fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hk₂) r)))
private lemma specMap_residue_equiv {R : Type u} [CommRing R] [IsLocalRing R] (σ : R ≃+* R) : Spec.algebraMap R (IsLocalRing.ResidueField R) ≫ Spec.map (CommRingCat.ofHom (σ : R →+* R)) = Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv σ : _ →+* _)) ≫ Spec.algebraMap R (IsLocalRing.ResidueField R) := by
  dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
section HenselTorsion
variable {R : Type u} [CommRing R] [HenselianLocalRing R]
theorem bijective_precomp_torsionBy (G : CommGrp (Over (Spec (.of R)))) [Smooth G.X.hom] {m : ℕ} (hm : IsUnit (m : R)) :
    Function.Bijective (torsionByMap (precompAddHom (G := G) (toUnit (Over.mk (Spec.algebraMap R (IsLocalRing.ResidueField R))))) m) := by
  have : Etale (TauCeti.GroupScheme.torsion G (m : ℤ)).X.hom := etale_torsion_of_smooth_of_isUnit G hm
  let c : Over.mk (Spec.algebraMap R (IsLocalRing.ResidueField R)) ⟶ 𝟙_ (Over (Spec (.of R))) := toUnit _
  have hbij : Function.Bijective (fun y : 𝟙_ (Over (Spec (.of R))) ⟶ (TauCeti.GroupScheme.torsion G (m : ℤ)).X ↦ c ≫ y) := by
    rw [Function.bijective_iff_existsUnique]; intro s; obtain ⟨g, ⟨hg₁, hg₂⟩, huniq⟩ := existsUnique_lift_residue R (TauCeti.GroupScheme.torsion G (m : ℤ)).X.hom s.left (Over.w s)
    exact ⟨Over.homMk g hg₁, Over.OverMorphism.ext hg₂, fun y hy ↦ Over.OverMorphism.ext (huniq y.left ⟨Over.w y, congrArg Over.Hom.left hy⟩)⟩
  have toPow {Z : Over (Spec (.of R))} (z : AddSubgroup.torsionBy (Additive (Z ⟶ G.X)) (m : ℤ)) : (Additive.toMul z.val) ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact AddSubgroup.torsionBy.nsmul_iff.mp z.property
  refine ⟨fun x₁ x₂ h ↦ Subtype.ext (congrArg Additive.ofMul (by simpa using congrArg (· ≫ TauCeti.GroupScheme.torsionι G (m : ℤ)) (hbij.1 (TauCeti.GroupScheme.torsion_hom_ext G (by simpa [Category.assoc, c, torsionByMap, precompAddHom] using congrArg (fun z ↦ Additive.toMul z.val) h) : c ≫ TauCeti.GroupScheme.torsionLift _ (toPow x₁) = c ≫ TauCeti.GroupScheme.torsionLift _ (toPow x₂))))), fun s ↦ ?_⟩
  obtain ⟨y, hy⟩ := hbij.2 (TauCeti.GroupScheme.torsionLift (Additive.toMul s.val) (toPow s))
  exact ⟨⟨Additive.ofMul (y ≫ TauCeti.GroupScheme.torsionι G (m : ℤ)), AddSubgroup.torsionBy.nsmul_iff.mpr <| by change (y ≫ TauCeti.GroupScheme.torsionι G (m : ℤ)) ^ m = 1; rw [← zpow_natCast, ← GrpObj.comp_zpow, TauCeti.GroupScheme.torsionι_zpow, MonObj.comp_one]⟩,
    Subtype.ext (by simpa [c, Category.assoc, torsionByMap, precompAddHom] using congrArg (fun k ↦ Additive.ofMul (k ≫ TauCeti.GroupScheme.torsionι G (m : ℤ))) hy)⟩
/-- **Henselian torsion reduction isomorphism** on `m`-torsion of a smooth commutative group scheme. -/
def henselTorsionEquiv (G : CommGrp (Over (Spec (.of R)))) [Smooth G.X.hom] {m : ℕ} (hm : IsUnit (m : R)) :
    AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (.of R))) ⟶ G.X)) (m : ℤ) ≃+ AddSubgroup.torsionBy (Additive (Over.mk (Spec.algebraMap R (IsLocalRing.ResidueField R)) ⟶ G.X)) (m : ℤ) := AddEquiv.ofBijective _ (bijective_precomp_torsionBy G hm)
@[simp] theorem henselTorsionEquiv_apply (G : CommGrp (Over (Spec (.of R)))) [Smooth G.X.hom] {m : ℕ} (hm : IsUnit (m : R)) (x : AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (.of R))) ⟶ G.X)) (m : ℤ)) :
    (henselTorsionEquiv G hm x : Additive (Over.mk (Spec.algebraMap R (IsLocalRing.ResidueField R)) ⟶ G.X)) = precompAddHom (toUnit (Over.mk (Spec.algebraMap R (IsLocalRing.ResidueField R)))) x.val := rfl
theorem henselTorsionEquiv_natural {G H : CommGrp (Over (Spec (.of R)))} [Smooth G.X.hom] [Smooth H.X.hom] (φ : G ⟶ H) {m : ℕ} (hm : IsUnit (m : R)) :
    (henselTorsionEquiv H hm).toAddMonoidHom.comp (torsionByMap (postcompAddHom _ φ) m) = (torsionByMap (postcompAddHom _ φ) m).comp (henselTorsionEquiv G hm).toAddMonoidHom := AddMonoidHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (precompAddHom_comp_postcompAddHom (toUnit _) φ) x.val)
theorem henselTorsionEquiv_aut_compat {S : Scheme.{u}} (s : Spec (.of R) ⟶ S) (G₀ : CommGrp (Over S)) [Smooth G₀.X.hom] (σ : R ≃+* R) (hσ : Spec.map (CommRingCat.ofHom (σ : R →+* R)) ≫ s = s) {m : ℕ} (hm : IsUnit (m : R)) :
    let αR : (Over.map s).obj (𝟙_ (Over (Spec (.of R)))) ⟶ (Over.map s).obj (𝟙_ (Over (Spec (.of R)))) := Over.homMk (Spec.map (CommRingCat.ofHom (σ : R →+* R))) (by simpa using hσ)
    let αk : (Over.map s).obj (Over.mk (Spec.algebraMap R (IsLocalRing.ResidueField R))) ⟶ (Over.map s).obj (Over.mk (Spec.algebraMap R (IsLocalRing.ResidueField R))) := Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv σ : _ →+* _))) (by dsimp; rw [← Category.assoc, ← specMap_residue_equiv σ, Category.assoc, hσ])
    have : Smooth ((Over.pullback s).mapCommGrp.obj G₀).X.hom := by rw [Functor.mapCommGrp_obj_X]; dsimp; infer_instance
    (henselTorsionEquiv ((Over.pullback s).mapCommGrp.obj G₀) hm).toAddMonoidHom.comp (torsionByMap (baseChangePrecompAddHom s G₀ _ αR) m) = (torsionByMap (baseChangePrecompAddHom s G₀ _ αk) m).comp (henselTorsionEquiv ((Over.pullback s).mapCommGrp.obj G₀) hm).toAddMonoidHom := by
  intro αR αk _; exact AddMonoidHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (precompAddHom_comp_baseChangePrecompAddHom s G₀ (toUnit _) αk αR (Over.OverMorphism.ext (specMap_residue_equiv σ))) x.val)
end HenselTorsion

/-! ### Section 3: Néron–Hensel Tate module isomorphism and Frobenius compatibility -/
private lemma tateMap_comm {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] {ℓ : ℕ} [Fact ℓ.Prime] {f : A →+ B} {g : C →+ D} {h₁ : A →+ C} {h₂ : B →+ D}
    (h : g.comp h₁ = h₂.comp f) (x : TauCeti.TateModule ℓ A) : TauCeti.TateModule.map (p := ℓ) g (TauCeti.TateModule.map (p := ℓ) h₁ x) = TauCeti.TateModule.map (p := ℓ) h₂ (TauCeti.TateModule.map (p := ℓ) f x) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← TauCeti.TateModule.map_comp, ← TauCeti.TateModule.map_comp, h]
def neronGenericPointEquiv {Vsh : Type u} [CommRing Vsh] [IsDomain Vsh] (𝒜 : CommGrp (Over (Spec (.of Vsh)))) (hN : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap Vsh (FractionRing Vsh)) 𝒜.X) :
    Additive (𝟙_ (Over (Spec (.of Vsh))) ⟶ 𝒜.X) ≃+ Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ 𝒜.X) := by
  let j := Spec.algebraMap Vsh (FractionRing Vsh); let Y := 𝟙_ (Over (Spec (.of Vsh)))
  have hbij := (TauCeti.AlgebraicGeometry.Neron.mappingProperty_iff_bijective_counit_comp.1 hN) Y (by dsimp [Y]; infer_instance)
  let e : Over.mk j ≅ (Over.map j).obj ((Over.pullback j).obj Y) := Over.isoMk (asIso (pullback.snd (𝟙 (Spec (.of Vsh))) j)).symm (by simp [Y])
  have he : e.hom ≫ (Over.mapPullbackAdj j).counit.app Y = toUnit (Over.mk j) := Over.OverMorphism.ext <| by change inv (pullback.snd (𝟙 _) j) ≫ pullback.fst (𝟙 _) j = j; rw [show pullback.fst (𝟙 (Spec (.of Vsh))) j = pullback.snd (𝟙 (Spec (.of Vsh))) j ≫ j by simpa using pullback.condition (f := 𝟙 (Spec (.of Vsh))) (g := j), IsIso.inv_hom_id_assoc]
  refine AddEquiv.ofBijective (precompAddHom (toUnit (Over.mk j))) ?_
  rw [show (precompAddHom (G := 𝒜) (toUnit (Over.mk j)) : Additive (Y ⟶ 𝒜.X) → Additive (Over.mk j ⟶ 𝒜.X)) = (fun g ↦ Additive.ofMul (e.hom ≫ Additive.toMul g)) ∘ (fun f ↦ Additive.ofMul ((Over.mapPullbackAdj j).counit.app Y ≫ Additive.toMul f)) by ext f; simp [← he, precompAddHom]]
  exact Function.Bijective.comp ⟨fun _ _ h ↦ Additive.toMul.injective ((cancel_epi e.hom).1 (Additive.ofMul.injective h)), fun y ↦ ⟨Additive.ofMul (e.inv ≫ Additive.toMul y), by change Additive.ofMul (e.hom ≫ e.inv ≫ Additive.toMul y) = y; rw [Iso.hom_inv_id_assoc]; rfl⟩⟩ hbij
def henselTateEquiv {Vsh : Type u} [CommRing Vsh] [HenselianLocalRing Vsh] (𝒜 : CommGrp (Over (Spec (.of Vsh)))) [Smooth 𝒜.X.hom] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Vsh)) :
    TauCeti.TateModule ℓ (Additive (𝟙_ (Over (Spec (.of Vsh))) ⟶ 𝒜.X)) ≃ₗ[ℤ_[ℓ]] TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh)) ⟶ 𝒜.X)) := by
  let red := precompAddHom (G := 𝒜) (toUnit (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh))))
  have hlevel (n : ℕ) : Function.Bijective (TauCeti.TateModule.levelMap (p := ℓ) red n) := by convert bijective_precomp_torsionBy 𝒜 (by rw [Nat.cast_pow]; exact hℓ.pow n : IsUnit ((ℓ ^ n : ℕ) : Vsh)) using 1; funext x; exact Subtype.ext (TauCeti.TateModule.levelMap_apply red n x)
  refine LinearEquiv.ofBijective (TauCeti.TateModule.mapLinearMap (p := ℓ) red) ⟨fun x y h ↦ TauCeti.TateModule.map_injective red (fun n ↦ (hlevel n).1) (by simpa only [TauCeti.TateModule.mapLinearMap_apply] using h), fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := (TauCeti.TateModule.mem_range_map_iff red (fun n ↦ (hlevel n).1) x).2 fun n ↦ (hlevel n).2 (TauCeti.TateModule.proj n x); exact ⟨y, by simpa only [TauCeti.TateModule.mapLinearMap_apply] using hy⟩
@[simp] theorem henselTateEquiv_apply {Vsh : Type u} [CommRing Vsh] [HenselianLocalRing Vsh] (𝒜 : CommGrp (Over (Spec (.of Vsh)))) [Smooth 𝒜.X.hom] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Vsh))
    (x : TauCeti.TateModule ℓ (Additive (𝟙_ (Over (Spec (.of Vsh))) ⟶ 𝒜.X))) : henselTateEquiv 𝒜 hℓ x = TauCeti.TateModule.mapLinearMap (precompAddHom (G := 𝒜) (toUnit (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh))))) x := rfl
/-- **Néron–Hensel Tate module isomorphism** between `T_ℓ(𝒜(Esh))` and `T_ℓ(𝒜(kbar))`. -/
def neronHenselTateEquiv {Vsh : Type u} [CommRing Vsh] [IsDomain Vsh] [HenselianLocalRing Vsh] (𝒜 : CommGrp (Over (Spec (.of Vsh)))) [Smooth 𝒜.X.hom]
    (hN : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap Vsh (FractionRing Vsh)) 𝒜.X) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Vsh)) :
    TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ 𝒜.X)) ≃ₗ[ℤ_[ℓ]] TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh)) ⟶ 𝒜.X)) :=
  (TauCeti.TateModule.mapLinearEquiv (neronGenericPointEquiv 𝒜 hN)).symm.trans (henselTateEquiv 𝒜 hℓ)
private lemma neronHenselTateEquiv_comm {Vsh : Type u} [CommRing Vsh] [IsDomain Vsh] [HenselianLocalRing Vsh] {𝒜 ℬ : CommGrp (Over (Spec (.of Vsh)))} [Smooth 𝒜.X.hom] [Smooth ℬ.X.hom]
    (hN𝒜 : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap Vsh (FractionRing Vsh)) 𝒜.X) (hNℬ : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap Vsh (FractionRing Vsh)) ℬ.X) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Vsh))
    {f_int : Additive (𝟙_ (Over (Spec (.of Vsh))) ⟶ 𝒜.X) →+ Additive (𝟙_ (Over (Spec (.of Vsh))) ⟶ ℬ.X)} {f_gen : Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ 𝒜.X) →+ Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ ℬ.X)}
    {f_res : Additive (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh)) ⟶ 𝒜.X) →+ Additive (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh)) ⟶ ℬ.X)}
    (h1 : (neronGenericPointEquiv ℬ hNℬ).toAddMonoidHom.comp f_int = f_gen.comp (neronGenericPointEquiv 𝒜 hN𝒜).toAddMonoidHom) (h2 : (precompAddHom (G := ℬ) (toUnit _)).comp f_int = f_res.comp (precompAddHom (G := 𝒜) (toUnit _)))
    (x : TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ 𝒜.X))) : neronHenselTateEquiv ℬ hNℬ hℓ (TauCeti.TateModule.mapLinearMap f_gen x) = TauCeti.TateModule.mapLinearMap f_res (neronHenselTateEquiv 𝒜 hN𝒜 hℓ x) := by
  let e𝒜 := TauCeti.TateModule.mapLinearEquiv (p := ℓ) (neronGenericPointEquiv 𝒜 hN𝒜); let eℬ := TauCeti.TateModule.mapLinearEquiv (p := ℓ) (neronGenericPointEquiv ℬ hNℬ); obtain ⟨y, rfl⟩ := e𝒜.surjective x
  rw [← (by simp only [e𝒜, eℬ, TauCeti.TateModule.mapLinearEquiv_apply, TauCeti.TateModule.mapLinearMap_apply]; exact tateMap_comm h1 y : eℬ (TauCeti.TateModule.mapLinearMap f_int y) = TauCeti.TateModule.mapLinearMap f_gen (e𝒜 y))]
  simp only [neronHenselTateEquiv, LinearEquiv.trans_apply, e𝒜, eℬ, LinearEquiv.symm_apply_apply]; simp only [henselTateEquiv_apply, TauCeti.TateModule.mapLinearMap_apply]; exact tateMap_comm h2 y
theorem neronHenselTateEquiv_natural {Vsh : Type u} [CommRing Vsh] [IsDomain Vsh] [HenselianLocalRing Vsh] {𝒜 ℬ : CommGrp (Over (Spec (.of Vsh)))} [Smooth 𝒜.X.hom] [Smooth ℬ.X.hom]
    (hN𝒜 : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap Vsh (FractionRing Vsh)) 𝒜.X) (hNℬ : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap Vsh (FractionRing Vsh)) ℬ.X)
    (φ : 𝒜 ⟶ ℬ) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Vsh)) (x : TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ 𝒜.X))) :
    neronHenselTateEquiv ℬ hNℬ hℓ (TauCeti.TateModule.mapLinearMap (postcompAddHom _ φ) x) = TauCeti.TateModule.mapLinearMap (postcompAddHom _ φ) (neronHenselTateEquiv 𝒜 hN𝒜 hℓ x) :=
  neronHenselTateEquiv_comm hN𝒜 hNℬ hℓ (precompAddHom_comp_postcompAddHom (toUnit _) φ) (precompAddHom_comp_postcompAddHom (toUnit _) φ) x
section Frobenius
variable (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (a : ℕ) (ha : Nat.card k = p ^ a)
def qPowerFrobeniusOver (X : Over (Spec (CommRingCat.of k))) : X ⟶ X := Over.homMk (Scheme.qPowerFrobenius k X.hom a ha) (Scheme.qPowerFrobenius_over k X.hom a ha)
theorem comp_qPowerFrobeniusOver {T X : Over (Spec (CommRingCat.of k))} (x : T ⟶ X) : x ≫ qPowerFrobeniusOver k a ha X = qPowerFrobeniusOver k a ha T ≫ x := Over.OverMorphism.ext (Scheme.qPowerFrobenius_naturality k T.hom X.hom x.left a ha).symm
def qPowerFrobeniusCommGrpHom (G : CommGrp (Over (Spec (CommRingCat.of k)))) : G ⟶ G :=
  let F : 𝟭 (Over (Spec (CommRingCat.of k))) ⟶ 𝟭 (Over (Spec (CommRingCat.of k))) := { app := qPowerFrobeniusOver k a ha, naturality _ _ g := comp_qPowerFrobeniusOver k a ha g }
  Functor.mapCommGrpIdIso.inv.app G ≫ (Functor.mapCommGrpNatTrans F).app G ≫ Functor.mapCommGrpIdIso.hom.app G
@[simp] theorem qPowerFrobeniusCommGrpHom_hom_hom_hom (G : CommGrp (Over (Spec (CommRingCat.of k)))) : (qPowerFrobeniusCommGrpHom k a ha G).hom.hom.hom = qPowerFrobeniusOver k a ha G.X := rfl
end Frobenius
section SpecialFiber
variable {V Vsh : Type u} [CommRing V] [IsLocalRing V] [CommRing Vsh] [IsLocalRing Vsh] [Algebra V Vsh] [IsLocalHom (algebraMap V Vsh)]
def specResidueTrans : (Over.map (Spec.algebraMap V Vsh)).obj (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh))) ≅ (Over.map (Spec.algebraMap V (IsLocalRing.ResidueField V))).obj (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap V Vsh))))) where
  hom := Over.homMk (𝟙 (Spec (.of (IsLocalRing.ResidueField Vsh)))) (by dsimp [Spec.algebraMap]; rw [Category.id_comp, ← Spec.map_comp, ← Spec.map_comp]; congr 1)
  inv := Over.homMk (𝟙 (Spec (.of (IsLocalRing.ResidueField Vsh)))) (by dsimp [Spec.algebraMap]; rw [Category.id_comp, ← Spec.map_comp, ← Spec.map_comp]; congr 1)
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp
def specialFiberPointEquiv (𝒜₀ : CommGrp (Over (Spec (.of V)))) :
    Additive (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh)) ⟶ ((Over.pullback (Spec.algebraMap V Vsh)).mapCommGrp.obj 𝒜₀).X) ≃+ Additive (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap V Vsh)))) ⟶ ((Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).mapCommGrp.obj 𝒜₀).X) :=
  let e₁ := commGrpBaseChangeEquiv (Spec.algebraMap V Vsh) 𝒜₀ (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh))); let e₂ := commGrpBaseChangeEquiv (Spec.algebraMap V (IsLocalRing.ResidueField V)) 𝒜₀ (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap V Vsh))))); let tr := specResidueTrans (V := V) (Vsh := Vsh)
  MulEquiv.toAdditive <| (e₁.trans { toFun p := tr.inv ≫ p, invFun q := tr.hom ≫ q, left_inv p := by simp, right_inv q := by simp, map_mul' p q := MonObj.comp_mul tr.inv p q }).trans e₂.symm
private lemma commGrpBaseChangeEquiv_specialFiberPointEquiv (𝒜₀ : CommGrp (Over (Spec (.of V)))) (z : Additive (Over.mk (Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh)) ⟶ ((Over.pullback (Spec.algebraMap V Vsh)).mapCommGrp.obj 𝒜₀).X)) :
    commGrpBaseChangeEquiv (Spec.algebraMap V (IsLocalRing.ResidueField V)) 𝒜₀ _ (Additive.toMul (specialFiberPointEquiv (Vsh := Vsh) 𝒜₀ z)) = (specResidueTrans (V := V) (Vsh := Vsh)).inv ≫ commGrpBaseChangeEquiv (Spec.algebraMap V Vsh) 𝒜₀ _ (Additive.toMul z) :=
  (commGrpBaseChangeEquiv (Spec.algebraMap V (IsLocalRing.ResidueField V)) 𝒜₀ _).apply_symm_apply _
end SpecialFiber
def galoisActionEsh {V Vsh : Type u} [CommRing V] [CommRing Vsh] [IsDomain Vsh] [Algebra V Vsh] (𝒜₀ : CommGrp (Over (Spec (.of V)))) (σ : Vsh ≃ₐ[V] Vsh) :
    Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ ((Over.pullback (Spec.algebraMap V Vsh)).mapCommGrp.obj 𝒜₀).X) →+ Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ ((Over.pullback (Spec.algebraMap V Vsh)).mapCommGrp.obj 𝒜₀).X) :=
  let σE : FractionRing Vsh ≃+* FractionRing Vsh := IsFractionRing.ringEquivOfRingEquiv σ.toRingEquiv
  baseChangePrecompAddHom (Spec.algebraMap V Vsh) 𝒜₀ (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh))) (Over.homMk (Spec.map (CommRingCat.ofHom (σE : _ →+* _))) (by dsimp [Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp]; exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun v ↦ by simp [σE, σ.commutes]))
/-- **Frobenius compatibility of `neronHenselTateEquiv`**. -/
theorem neronHenselTateEquiv_frobenius_compat {V Vsh : Type u} [CommRing V] [IsLocalRing V] [CommRing Vsh] [IsDomain Vsh] [HenselianLocalRing Vsh] [Algebra V Vsh] [IsLocalHom (algebraMap V Vsh)]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField V) p] (a : ℕ) (ha : Nat.card (IsLocalRing.ResidueField V) = p ^ a) (𝒜₀ : CommGrp (Over (Spec (.of V)))) [Smooth 𝒜₀.X.hom]
    (hN : TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap Vsh (FractionRing Vsh)) ((Over.pullback (Spec.algebraMap V Vsh)).mapCommGrp.obj 𝒜₀).X)
    (σ : Vsh ≃ₐ[V] Vsh) (hσ : ∀ x : IsLocalRing.ResidueField Vsh, IsLocalRing.ResidueField.mapEquiv σ.toRingEquiv x = x ^ p ^ a) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : Vsh))
    (x : TauCeti.TateModule ℓ (Additive (Over.mk (Spec.algebraMap Vsh (FractionRing Vsh)) ⟶ ((Over.pullback (Spec.algebraMap V Vsh)).mapCommGrp.obj 𝒜₀).X))) :
    let 𝒜 := (Over.pullback (Spec.algebraMap V Vsh)).mapCommGrp.obj 𝒜₀; let 𝒜k := (Over.pullback (Spec.algebraMap V (IsLocalRing.ResidueField V))).mapCommGrp.obj 𝒜₀
    have : Smooth 𝒜.X.hom := by dsimp [𝒜]; rw [Functor.mapCommGrp_obj_X]; dsimp; infer_instance
    let Φ := (neronHenselTateEquiv 𝒜 hN hℓ).trans (TauCeti.TateModule.mapLinearEquiv (specialFiberPointEquiv (Vsh := Vsh) 𝒜₀))
    Φ (TauCeti.TateModule.mapLinearMap (galoisActionEsh 𝒜₀ σ) x) = TauCeti.TateModule.mapLinearMap (postcompAddHom _ (qPowerFrobeniusCommGrpHom (IsLocalRing.ResidueField V) a ha 𝒜k)) (Φ x) := by
  intro 𝒜 𝒜k _ Φ
  let sV := Spec.algebraMap V Vsh; let j := Spec.algebraMap Vsh (FractionRing Vsh); let ik := Spec.algebraMap V (IsLocalRing.ResidueField V); let ikbar := Spec.algebraMap Vsh (IsLocalRing.ResidueField Vsh); let πk := Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map (algebraMap V Vsh)))
  have hσ_sV : Spec.map (CommRingCat.ofHom (σ.toRingEquiv : _ →+* _)) ≫ sV = sV := by dsimp [sV, Spec.algebraMap]; rw [← Spec.map_comp]; exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes))
  let αV : (Over.map sV).obj (𝟙_ (Over (Spec (.of Vsh)))) ⟶ (Over.map sV).obj (𝟙_ (Over (Spec (.of Vsh)))) := Over.homMk (Spec.map (CommRingCat.ofHom (σ.toRingEquiv : _ →+* _))) (by dsimp; rw [Category.id_comp]; exact hσ_sV)
  let σE : FractionRing Vsh ≃+* FractionRing Vsh := IsFractionRing.ringEquivOfRingEquiv σ.toRingEquiv
  let αE : (Over.map sV).obj (Over.mk j) ⟶ (Over.map sV).obj (Over.mk j) := Over.homMk (Spec.map (CommRingCat.ofHom (σE : _ →+* _))) (by dsimp [sV, j, Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp]; exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun v ↦ by simp [σE, σ.commutes])
  let αkbar : (Over.map sV).obj (Over.mk ikbar) ⟶ (Over.map sV).obj (Over.mk ikbar) := Over.homMk (Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv σ.toRingEquiv : _ →+* _))) (by dsimp [ikbar]; rw [← Category.assoc, ← specMap_residue_equiv σ.toRingEquiv, Category.assoc, hσ_sV])
  have hsq1 : (neronGenericPointEquiv 𝒜 hN).toAddMonoidHom.comp (baseChangePrecompAddHom sV 𝒜₀ _ αV) = (galoisActionEsh 𝒜₀ σ).comp (neronGenericPointEquiv 𝒜 hN).toAddMonoidHom :=
    precompAddHom_comp_baseChangePrecompAddHom sV 𝒜₀ (toUnit (Over.mk j)) αE αV <| Over.OverMorphism.ext <| by change j ≫ Spec.map (CommRingCat.ofHom (σ.toRingEquiv : _ →+* _)) = Spec.map (CommRingCat.ofHom (σE : _ →+* _)) ≫ j; dsimp [j, Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp]; exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun v ↦ by simp [σE]
  have hsq2 : (precompAddHom (G := 𝒜) (toUnit (Over.mk ikbar))).comp (baseChangePrecompAddHom sV 𝒜₀ _ αV) = (baseChangePrecompAddHom sV 𝒜₀ _ αkbar).comp (precompAddHom (G := 𝒜) (toUnit (Over.mk ikbar))) :=
    precompAddHom_comp_baseChangePrecompAddHom sV 𝒜₀ (toUnit (Over.mk ikbar)) αkbar αV (Over.OverMorphism.ext (specMap_residue_equiv σ.toRingEquiv))
  have hsq3 : (specialFiberPointEquiv (Vsh := Vsh) 𝒜₀).toAddMonoidHom.comp (baseChangePrecompAddHom sV 𝒜₀ _ αkbar) = (postcompAddHom (Over.mk πk) (qPowerFrobeniusCommGrpHom (IsLocalRing.ResidueField V) a ha 𝒜k)).comp (specialFiberPointEquiv (Vsh := Vsh) 𝒜₀).toAddMonoidHom := by
    have : CharP (IsLocalRing.ResidueField Vsh) p := charP_of_injective_ringHom (IsLocalRing.ResidueField.map (algebraMap V Vsh)).injective p
    have hFrob : (qPowerFrobeniusOver (IsLocalRing.ResidueField V) a ha (Over.mk πk)).left = Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapEquiv σ.toRingEquiv : _ →+* _)) := by
      change Scheme.qPowerFrobenius (IsLocalRing.ResidueField V) (Over.mk πk).hom a ha = _; rw [Scheme.qPowerFrobenius_eq_iterated]
      change (Spec (.of (IsLocalRing.ResidueField Vsh))).iterateFrobenius p _ a = _; rw [← Scheme.Spec_map_iterateFrobenius (IsLocalRing.ResidueField Vsh) a]
      exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun z ↦ by rw [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, _root_.iterateFrobenius_def, RingEquiv.coe_toRingHom, hσ z]
    refine AddMonoidHom.ext fun z ↦ Additive.toMul.injective <| (commGrpBaseChangeEquiv ik 𝒜₀ (Over.mk πk)).injective ?_
    dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [show Additive.toMul (postcompAddHom _ _ _) = _ ≫ (qPowerFrobeniusCommGrpHom (IsLocalRing.ResidueField V) a ha 𝒜k).hom.hom.hom from rfl, qPowerFrobeniusCommGrpHom_hom_hom_hom,
      comp_qPowerFrobeniusOver, commGrpBaseChangeEquiv_naturality, commGrpBaseChangeEquiv_specialFiberPointEquiv, commGrpBaseChangeEquiv_specialFiberPointEquiv, commGrpBaseChangeEquiv_baseChangePrecomp, ← Category.assoc, ← Category.assoc]
    congr 1; exact Over.OverMorphism.ext (by simp only [Over.comp_left, Over.map_map_left, specResidueTrans, αkbar, Over.homMk_left]; erw [Category.id_comp, Category.comp_id]; exact hFrob.symm)
  simp only [Φ, LinearEquiv.trans_apply]; rw [neronHenselTateEquiv_comm hN hN hℓ hsq1 hsq2 x]; simp only [TauCeti.TateModule.mapLinearEquiv_apply, TauCeti.TateModule.mapLinearMap_apply]; exact tateMap_comm hsq3 _

/-! ### Section 4: Component-group invariance of `T_ℓ` -/
/-- An injective homomorphism of abelian groups with finite cokernel induces a `ℤ_[ℓ]`-linear isomorphism on `T_ℓ`. -/
def tateModuleEquivOfFiniteCokernel {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf_inj : Function.Injective f) (hfin : Finite (B ⧸ f.range)) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    TauCeti.TateModule ℓ A ≃ₗ[ℤ_[ℓ]] TauCeti.TateModule ℓ B := by
  have hlevel_inj (n : ℕ) : Function.Injective (TauCeti.TateModule.levelMap (p := ℓ) f n) := fun x y h ↦ Subtype.ext (hf_inj (by simpa only [TauCeti.TateModule.levelMap_apply] using congrArg Subtype.val h))
  refine LinearEquiv.ofBijective (TauCeti.TateModule.mapLinearMap (p := ℓ) f) ⟨TauCeti.TateModule.mapLinearMap_injective hf_inj, fun x ↦ ?_⟩
  have hmem (n : ℕ) : TauCeti.TateModule.proj n x ∈ Set.range (TauCeti.TateModule.levelMap (p := ℓ) f n) := by
    let c := Nat.card (B ⧸ f.range); let a := c.factorization ℓ; let c' := ordCompl[ℓ] c; have hfac : ℓ ^ a * c' = c := Nat.ordProj_mul_ordCompl_eq_self c ℓ
    obtain ⟨u, v, huv⟩ := ((Nat.coprime_ordCompl hℓ.out (Nat.card_pos (α := B ⧸ f.range)).ne').pow_left n).isCoprime
    let q : B →+ B ⧸ f.range := QuotientAddGroup.mk' f.range; let z := q (TauCeti.TateModule.proj (n + a) x : B)
    have h1 : ((ℓ ^ n : ℕ) : ℤ) • (ℓ ^ a • z) = 0 := by rw [← natCast_zsmul z (ℓ ^ a), ← mul_zsmul, ← Nat.cast_mul, ← pow_add, natCast_zsmul, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj (n + a) x).property, map_zero]
    have h2 : (c' : ℤ) • (ℓ ^ a • z) = 0 := by rw [← natCast_zsmul z (ℓ ^ a), ← mul_zsmul, mul_comm, ← Nat.cast_mul, hfac, natCast_zsmul]; exact card_nsmul_eq_zero'
    have haz : ℓ ^ a • z = 0 := by change u * ((ℓ ^ n : ℕ) : ℤ) + v * (c' : ℤ) = 1 at huv; rw [← one_zsmul (ℓ ^ a • z), ← huv, add_zsmul, mul_zsmul, mul_zsmul, h1, h2, zsmul_zero, zsmul_zero, add_zero]
    obtain ⟨w, hw⟩ : (TauCeti.TateModule.proj n x : B) ∈ f.range := by rw [← QuotientAddGroup.eq_zero_iff]; change q (TauCeti.TateModule.proj n x : B) = 0; rw [TauCeti.TateModule.coe_proj_eq_pow_nsmul x n a, map_nsmul]; exact haz
    have hw_tor : w ∈ AddSubgroup.torsionBy A ((ℓ ^ n : ℕ) : ℤ) := AddSubgroup.torsionBy.nsmul_iff.mpr (hf_inj (by rw [map_nsmul, hw, map_zero]; exact AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj n x).property))
    exact ⟨⟨w, hw_tor⟩, Subtype.ext (by simpa only [TauCeti.TateModule.levelMap_apply] using hw)⟩
  obtain ⟨y, hy⟩ := (TauCeti.TateModule.mem_range_map_iff f hlevel_inj x).2 hmem; exact ⟨y, by simpa only [TauCeti.TateModule.mapLinearMap_apply] using hy⟩
@[simp] theorem tateModuleEquivOfFiniteCokernel_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf_inj : Function.Injective f) (hfin : Finite (B ⧸ f.range)) (ℓ : ℕ) [Fact ℓ.Prime]
    (x : TauCeti.TateModule ℓ A) : tateModuleEquivOfFiniteCokernel f hf_inj hfin ℓ x = TauCeti.TateModule.mapLinearMap (p := ℓ) f x := rfl
theorem tateModule_equiv_of_finite_cokernel {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf_inj : Function.Injective f) (hfin : Finite (B ⧸ f.range)) (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (TauCeti.TateModule ℓ A ≃ₗ[ℤ_[ℓ]] TauCeti.TateModule ℓ B) := ⟨tateModuleEquivOfFiniteCokernel f hf_inj hfin ℓ⟩

end Lib.NumberTheory.SemistableReduction
