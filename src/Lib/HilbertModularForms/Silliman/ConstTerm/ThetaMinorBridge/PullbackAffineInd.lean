module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Ring-Generation Induction on Base-Changed Affine Opens

Proves `sections_pullback_affine_open_induction`: for any `sY : Y ⟶ Spec R`, `toS : R →+* S`, and
affine open `W ⊆ Y`, any predicate on `Γ(Y ×_{Spec R} Spec S, fst ⁻¹ᵁ W)` closed under `+`, `*`,
holding on pullbacks of `Γ(Y, W)` and constants from `S`, holds for all sections.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

/-- Ring-generation induction on `Γ(Y ×_{Spec R} Spec S, fst ⁻¹ᵁ W)` for an affine open `W ⊆ Y`. -/
lemma sections_pullback_affine_open_induction {Y : Scheme.{0}} {R S : Type}
    [CommRing R] [CommRing S] (toS : R →+* S) (sY : Y ⟶ Spec (.of R))
    (W : Y.Opens) (hW : IsAffineOpen W) :
    let g := Spec.map (CommRingCat.ofHom toS)
    let pr : pullback sY g ⟶ Y := pullback.fst sY g
    let sb : pullback sY g ⟶ Spec (.of S) := pullback.snd sY g
    let W_u : (pullback sY g).Opens := pr ⁻¹ᵁ W
    ∀ (P : Γ(pullback sY g, W_u) → Prop),
      (∀ x y, P x → P y → P (x + y)) →
      (∀ x y, P x → P y → P (x * y)) →
      (∀ f : Γ(Y, W), P ((pr.app W).hom f)) →
      (∀ s : S, P ((sb.appLE ⊤ W_u (fun _ _ ↦ Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of S)).inv s))) →
      ∀ a : Γ(pullback sY g, W_u), P a := by
  intro g pr sb W_u P hadd hmul hfst hsnd a
  let : IsAffine W.toScheme := hW
  let sW : W.toScheme ⟶ Spec (.of R) := W.ι ≫ sY
  let A := Γ(W.toScheme, ⊤)
  let : Algebra R A := (sW.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
  let : Algebra R S := toS.toAlgebra
  let toW : W_u.toScheme ⟶ W.toScheme := pr.resLE W W_u le_rfl
  let hom₁ : W_u.toScheme ⟶ pullback sW g := pullback.lift toW (W_u.ι ≫ sb) (by
    dsimp only [sW]; rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc]
    exact congrArg (W_u.ι ≫ ·) pullback.condition)
  let toP : pullback sW g ⟶ pullback sY g :=
    pullback.lift (pullback.fst sW g ≫ W.ι) (pullback.snd sW g)
      (by rw [Category.assoc]; exact pullback.condition)
  have htoP_rng : Set.range toP ⊆ Set.range W_u.ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨toP x, ?_⟩, rfl⟩
    change pr (toP x) ∈ W
    rw [← Scheme.Hom.comp_apply, show toP ≫ pr = pullback.fst sW g ≫ W.ι from pullback.lift_fst _ _ _]
    exact (pullback.fst sW g x).2
  let inv₁ : pullback sW g ⟶ W_u.toScheme := IsOpenImmersion.lift W_u.ι toP htoP_rng
  have hinv₁_ι : inv₁ ≫ W_u.ι = toP := IsOpenImmersion.lift_fac _ _ _
  let e₁ : W_u.toScheme ≅ pullback sW g :=
    { hom := hom₁, inv := inv₁
      hom_inv_id := by
        apply (cancel_mono W_u.ι).mp
        rw [Category.assoc, hinv₁_ι, Category.id_comp]
        apply pullback.hom_ext
        · change hom₁ ≫ (toP ≫ pr) = W_u.ι ≫ pr
          rw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
          exact Scheme.Hom.resLE_comp_ι pr le_rfl
        · change hom₁ ≫ (toP ≫ sb) = W_u.ι ≫ sb
          rw [pullback.lift_snd, pullback.lift_snd]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          apply (cancel_mono W.ι).mp
          rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hinv₁_ι]
          exact pullback.lift_fst _ _ _
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc, hinv₁_ι]
          exact pullback.lift_snd _ _ _ }
  let e₂ : pullback sW g ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    pullbackIsoLeft' W.toScheme.isoSpec sW _ g (isoSpec_comp_base sW)
  let e : W_u.toScheme ≅ Spec (.of (A ⊗[R] S)) := e₁ ≪≫ e₂ ≪≫ pullbackSpecIso R A S
  have he_fst : e.inv ≫ W_u.ι ≫ pr =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] S).toRingHom) ≫
        W.toScheme.isoSpec.inv ≫ W.ι := by
    change ((pullbackSpecIso R A S).inv ≫ e₂.inv ≫ inv₁) ≫ W_u.ι ≫ pr = _
    rw [Category.assoc, Category.assoc, ← Category.assoc inv₁, hinv₁_ι, pullback.lift_fst,
      ← Category.assoc e₂.inv, show e₂.inv ≫ pullback.fst sW g =
        pullback.fst _ _ ≫ W.toScheme.isoSpec.inv from pullback.lift_fst _ _ _,
      Category.assoc, ← Category.assoc (pullbackSpecIso R A S).inv, pullbackSpecIso_inv_fst]; rfl
  have he_snd : e.inv ≫ W_u.ι ≫ sb =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S).toRingHom) := by
    change ((pullbackSpecIso R A S).inv ≫ e₂.inv ≫ inv₁) ≫ W_u.ι ≫ sb = _
    rw [Category.assoc, Category.assoc, ← Category.assoc inv₁, hinv₁_ι, pullback.lift_snd,
      show e₂.inv ≫ pullback.snd sW g = pullback.snd _ _ ≫ 𝟙 _ from pullback.lift_snd _ _ _,
      Category.comp_id, pullbackSpecIso_inv_snd]; rfl
  let eΓ : Γ(Spec (.of (A ⊗[R] S)), ⊤) ≅ Γ(W_u.toScheme, ⊤) :=
    Scheme.Γ.mapIso e.op
  let ψ_iso : (CommRingCat.of (A ⊗[R] S)) ≅ Γ(pullback sY g, W_u) :=
    (Scheme.ΓSpecIso (.of (A ⊗[R] S))).symm ≪≫ eΓ ≪≫ W_u.topIso
  let ψ : A ⊗[R] S →+* Γ(pullback sY g, W_u) := ψ_iso.hom.hom
  have hψ_inv (x : Γ(pullback sY g, W_u)) (t : A ⊗[R] S)
      (h : e.inv.appTop (W_u.topIso.inv x) = (Scheme.ΓSpecIso (.of (A ⊗[R] S))).inv t) :
      ψ t = x := by
    have hinv_x : ψ_iso.inv x = t := by
      change (Scheme.ΓSpecIso (.of (A ⊗[R] S))).hom (e.inv.appTop (W_u.topIso.inv x)) = t
      rw [h]; exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (A ⊗[R] S))).inv_hom_id t
    rw [← hinv_x]; exact ConcreteCategory.congr_hom ψ_iso.inv_hom_id x
  have hW_ι : W.ι.appLE W ⊤ (fun z _ ↦ z.2) = W.topIso.inv := (Y.presheaf.map_comp _ _).symm
  have hWu_ι : W_u.ι.appLE W_u ⊤ (fun z _ ↦ z.2) = W_u.topIso.inv :=
    ((pullback sY g).presheaf.map_comp _ _).symm
  have hψ_left (f : A) : ψ (f ⊗ₜ[R] (1 : S)) = (pr.app W).hom (W.topIso.hom f) := by
    refine hψ_inv _ _ ?_
    have hL : e.inv.appTop (W_u.topIso.inv ((pr.app W).hom (W.topIso.hom f))) =
        ((e.inv ≫ W_u.ι ≫ pr).appLE W ⊤ (fun z _ ↦ (e.inv z).2)).hom (W.topIso.hom f) := by
      rw [← appLE_comp_theta e.inv (W_u.ι ≫ pr) (V := ⊤) (fun z _ ↦ z.2) (fun _ _ ↦ Set.mem_univ _),
        ← appLE_comp_theta W_u.ι pr (V := W_u) le_rfl (fun z _ ↦ z.2), hWu_ι]
      change e.inv.appTop (W_u.topIso.inv ((pr.app W).hom (W.topIso.hom f))) =
        e.inv.appTop (W_u.topIso.inv ((pr.app W ≫ (pullback sY g).presheaf.map (𝟙 _)).hom (W.topIso.hom f)))
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hL]
    have hR : ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] S).toRingHom) ≫
            W.toScheme.isoSpec.inv ≫ W.ι).appLE W ⊤ (fun z _ ↦ (W.toScheme.isoSpec.inv _).2)).hom
          (W.topIso.hom f) =
        (Scheme.ΓSpecIso (.of (A ⊗[R] S))).inv (f ⊗ₜ[R] (1 : S)) := by
      rw [← appLE_comp_theta (Spec.map _) (W.toScheme.isoSpec.inv ≫ W.ι) (V := ⊤)
          (fun z _ ↦ (W.toScheme.isoSpec.inv z).2) (fun _ _ ↦ Set.mem_univ _),
        ← appLE_comp_theta W.toScheme.isoSpec.inv W.ι (V := ⊤)
          (fun z _ ↦ z.2) (fun _ _ ↦ Set.mem_univ _), hW_ι,
        show W.topIso.inv.hom (W.topIso.hom f) = f from ConcreteCategory.congr_hom W.topIso.hom_inv_id f,
        show (W.toScheme.isoSpec.inv.appLE ⊤ ⊤ (fun _ _ ↦ Set.mem_univ _)).hom f =
            (Scheme.ΓSpecIso A).inv f from
          ConcreteCategory.congr_hom W.toScheme.isoSpec_inv_appTop f]
      exact (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] S).toRingHom)) f).symm
    have hc : ∀ {m₁ m₂ : Spec (.of (A ⊗[R] S)) ⟶ Y} (hm : m₁ = m₂)
        (h1 : (⊤ : (Spec _).Opens) ≤ m₁ ⁻¹ᵁ W) (h2 : (⊤ : (Spec _).Opens) ≤ m₂ ⁻¹ᵁ W),
        (m₁.appLE W ⊤ h1).hom (W.topIso.hom f) = (m₂.appLE W ⊤ h2).hom (W.topIso.hom f) := by
      rintro _ _ rfl _ _; rfl
    exact (hc he_fst _ _).trans hR
  have hψ_right (s : S) :
      ψ ((1 : A) ⊗ₜ[R] s) =
        (sb.appLE ⊤ W_u (fun _ _ ↦ Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of S)).inv s) := by
    refine hψ_inv _ _ ?_
    have hL : e.inv.appTop (W_u.topIso.inv
          ((sb.appLE ⊤ W_u (fun _ _ ↦ Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of S)).inv s))) =
        ((e.inv ≫ W_u.ι ≫ sb).appLE ⊤ ⊤ (fun _ _ ↦ Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of S)).inv s) := by
      rw [← appLE_comp_theta e.inv (W_u.ι ≫ sb) (V := ⊤)
          (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _),
        ← appLE_comp_theta W_u.ι sb (V := W_u) (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ z.2), hWu_ι]
      rfl
    rw [hL]
    have hc : ∀ {m₁ m₂ : Spec (.of (A ⊗[R] S)) ⟶ Spec (.of S)} (hm : m₁ = m₂),
        (m₁.appLE ⊤ ⊤ (fun _ _ ↦ Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of S)).inv s) =
          (m₂.appLE ⊤ ⊤ (fun _ _ ↦ Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of S)).inv s) := by
      rintro _ _ rfl; rfl
    rw [hc he_snd]
    exact (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S).toRingHom)) s).symm
  have hP_all (t : A ⊗[R] S) : P (ψ t) := by
    induction t using TensorProduct.inductionOn with
    | tmul f s =>
      have hmul_t : f ⊗ₜ[R] s = (f ⊗ₜ[R] (1 : S)) * ((1 : A) ⊗ₜ[R] s) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hmul_t, map_mul, hψ_left, hψ_right]
      exact hmul _ _ (hfst _) (hsnd _)
    | add u v hu hv => rw [map_add]; exact hadd _ _ hu hv
  have ha : ψ (ψ_iso.inv a) = a := ConcreteCategory.congr_hom ψ_iso.inv_hom_id a
  rw [← ha]; exact hP_all _

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
