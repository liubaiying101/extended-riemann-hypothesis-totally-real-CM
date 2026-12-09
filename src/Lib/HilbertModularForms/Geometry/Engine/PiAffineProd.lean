module

public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite Products of Affine Schemes Over `Spec R`

Proves that a finite fibered product `∏ᶜ X` over `Spec R` of affine schemes `X i = Spec (A i)`
is affine and its ring of global sections is generated as an `R`-algebra by the pullbacks along
the projections `(Pi.π X i).left`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

private def finZeroProdIso {S : Scheme.{0}} (X : Fin 0 → Over S) :
    (∏ᶜ X) ≅ Over.mk (𝟙 S) where
  hom := Over.homMk (∏ᶜ X).hom (by simp)
  inv := Pi.lift fun k ↦ Fin.elim0 k
  hom_inv_id := Pi.hom_ext _ _ fun k ↦ Fin.elim0 k
  inv_hom_id := Over.OverMorphism.ext (by simp)

private def finSuccProdIso {S : Scheme.{0}} {n : ℕ} (X : Fin (n + 1) → Over S) :
    (∏ᶜ X) ≅ (X 0 ⨯ ∏ᶜ fun k : Fin n ↦ X k.succ) where
  hom := prod.lift (Pi.π X 0) (Pi.lift fun k ↦ Pi.π X k.succ)
  inv := Pi.lift (Fin.cases prod.fst (fun k ↦ prod.snd ≫ Pi.π _ k))
  hom_inv_id := by
    apply Pi.hom_ext
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp
  inv_hom_id := by
    apply prod.hom_ext
    · simp
    · apply Pi.hom_ext; intro j; simp

/-- Reindexing equivalence between finite products in `Over S`. -/
def piEquivProdIso {S : Scheme.{0}} {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (X : I → Over S) :
    (∏ᶜ X) ≅ (∏ᶜ fun j : J ↦ X (e.symm j)) where
  hom := Pi.lift fun j ↦ Pi.π X (e.symm j)
  inv := Pi.lift fun i ↦ Pi.π (fun j ↦ X (e.symm j)) (e i) ≫ eqToHom (by rw [e.symm_apply_apply])
  hom_inv_id := by
    apply Pi.hom_ext; intro i
    simp
  inv_hom_id := by
    apply Pi.hom_ext; intro j
    simp

private lemma adjoin_tmul_eq_top {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    Algebra.adjoin R (Set.range (fun a : A ↦ a ⊗ₜ[R] (1 : B)) ∪
      Set.range (fun b : B ↦ (1 : A) ⊗ₜ[R] b)) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [show a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩))
      (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

private lemma toSpecΓ_appTop_eq {Y : Scheme.{0}} :
    (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop = 𝟙 Γ(Y, ⊤) := by
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]

private lemma isAffine_and_adjoin_piFin {R : Type} [CommRing R] (n : ℕ)
    (A : Fin n → Type) [∀ k, CommRing (A k)] [∀ k, Algebra R (A k)] :
    let X : Fin n → Over (Spec (.of R)) :=
      fun k ↦ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (A k))))
    IsAffine (∏ᶜ X).left ∧
      letI : Algebra R Γ((∏ᶜ X).left, ⊤) :=
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop).hom.toAlgebra
      Algebra.adjoin R (⋃ k : Fin n, Set.range
        (fun a : A k ↦ ((Scheme.ΓSpecIso (.of (A k))).inv ≫ (Pi.π X k).left.appTop).hom a)) = ⊤ := by
  induction n with
  | zero =>
    intro X
    let e := finZeroProdIso X
    let _ : IsAffine (Over.mk (𝟙 (Spec (.of R)))).left := inferInstanceAs (IsAffine (Spec (.of R)))
    have haff : IsAffine (∏ᶜ X).left := IsAffine.of_isIso e.hom.left
    refine ⟨haff, top_unique fun x _ ↦ ?_⟩
    let : Algebra R Γ((∏ᶜ X).left, ⊤) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop).hom.toAlgebra
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    have he_eq : (∏ᶜ X).hom = e.hom.left := (Over.w e.hom).symm.trans (Category.comp_id _)
    have he_iso : IsIso ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop) := by
      rw [he_eq]
      have : IsIso e.hom.left.appTop := Scheme.Γ.map_isIso e.hom.left.op
      infer_instance
    obtain ⟨r, hr⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp he_iso).2 x
    rw [← hr]
    exact algebraMap_mem _ r
  | succ n ih =>
    intro X
    let X' : Fin n → Over (Spec (.of R)) := fun k ↦ X k.succ
    obtain ⟨haff', hadj'⟩ := ih (fun k ↦ A k.succ)
    let _ : IsAffine (∏ᶜ X').left := haff'
    let _ : Algebra R Γ((∏ᶜ X').left, ⊤) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X').hom.appTop).hom.toAlgebra
    let B := Γ((∏ᶜ X').left, ⊤)
    let eB : ∏ᶜ X' ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      Over.isoMk (∏ᶜ X').left.isoSpec (by
        dsimp only [Over.mk_hom]
        rw [show CommRingCat.ofHom (algebraMap R B) =
            (Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X').hom.appTop from rfl,
          Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom,
          ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id])
    let e₁ : (∏ᶜ X) ≅ X 0 ⨯ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      finSuccProdIso X ≪≫ Limits.prod.mapIso (Iso.refl (X 0)) eB
    let e_pb := Over.prodLeftIsoPullback (X 0)
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    let e_sp := pullbackSpecIso R (A 0) B
    let e_tot : (∏ᶜ X).left ≅ Spec (.of (A 0 ⊗[R] B)) :=
      ((Over.forget _).mapIso e₁) ≪≫ e_pb ≪≫ e_sp
    have haff : IsAffine (∏ᶜ X).left := IsAffine.of_isIso e_tot.hom
    refine ⟨haff, top_unique fun x _ ↦ ?_⟩
    let : Algebra R Γ((∏ᶜ X).left, ⊤) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop).hom.toAlgebra
    have h_fst : e_tot.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := R))) = (Pi.π X 0).left := by
      dsimp [e_tot]
      rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_fst]
      change e₁.hom.left ≫ (e_pb.hom ≫ pullback.fst (X 0).hom _) = (Pi.π X 0).left
      rw [Over.prodLeftIsoPullback_hom_fst]
      change (e₁.hom ≫ Limits.prod.fst).left = (Pi.π X 0).left
      simp [e₁, finSuccProdIso]
    let p_tail : ∏ᶜ X ⟶ ∏ᶜ X' := Pi.lift fun k : Fin n ↦ Pi.π X k.succ
    have h_snd : e_tot.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R)).toRingHom) =
        p_tail.left ≫ (∏ᶜ X').left.toSpecΓ := by
      dsimp [e_tot]
      rw [Category.assoc, Category.assoc, pullbackSpecIso_hom_snd]
      change e₁.hom.left ≫ (e_pb.hom ≫ pullback.snd (X 0).hom _) = _
      rw [Over.prodLeftIsoPullback_hom_snd]
      change (e₁.hom ≫ Limits.prod.snd).left = _
      simp [e₁, finSuccProdIso, eB, p_tail]
      rw [Scheme.isoSpec_hom]
    have h_over : e_tot.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A 0 ⊗[R] B))) =
        (∏ᶜ X).hom := by
      rw [show algebraMap R (A 0 ⊗[R] B) =
          (Algebra.TensorProduct.includeLeftRingHom (R := R)).comp (algebraMap R (A 0)) from rfl,
        CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, h_fst]
      exact (Pi.π X 0).w
    let φ : (A 0 ⊗[R] B) →ₐ[R] Γ((∏ᶜ X).left, ⊤) :=
      { toRingHom := ((Scheme.ΓSpecIso (.of (A 0 ⊗[R] B))).inv ≫ e_tot.hom.appTop).hom
        commutes' := fun r ↦ by
          have hc : ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop) =
              CommRingCat.ofHom (algebraMap R (A 0 ⊗[R] B)) ≫
                (Scheme.ΓSpecIso (.of (A 0 ⊗[R] B))).inv ≫ e_tot.hom.appTop := by
            rw [← h_over, Scheme.Hom.comp_appTop, ← Category.assoc,
              ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
          exact congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f.hom r) hc.symm }
    have hφ_surj : Function.Surjective φ := by
      have : IsIso e_tot.hom.appTop := Scheme.Γ.map_isIso e_tot.hom.op
      have : IsIso ((Scheme.ΓSpecIso (.of (A 0 ⊗[R] B))).inv ≫ e_tot.hom.appTop) := inferInstance
      exact ((ConcreteCategory.isIso_iff_bijective _).mp this).2
    obtain ⟨y, rfl⟩ := hφ_surj x
    have hy : y ∈ Algebra.adjoin R (Set.range (fun a : A 0 ↦ a ⊗ₜ[R] (1 : B)) ∪
        Set.range (fun b : B ↦ (1 : A 0) ⊗ₜ[R] b)) := by
      rw [adjoin_tmul_eq_top (R := R) (A := A 0) (B := B)]; trivial
    have himg : φ y ∈ Algebra.adjoin R (φ '' (Set.range (fun a : A 0 ↦ a ⊗ₜ[R] (1 : B)) ∪
        Set.range (fun b : B ↦ (1 : A 0) ⊗ₜ[R] b))) := by
      rw [← AlgHom.map_adjoin]; exact Set.mem_image_of_mem φ hy
    refine Algebra.adjoin_le ?_ himg
    rintro _ ⟨z, (⟨a, rfl⟩ | ⟨b, rfl⟩), rfl⟩
    · refine Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨0, ⟨a, ?_⟩⟩)
      have hc : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R)) ≫
          (Scheme.ΓSpecIso (.of (A 0 ⊗[R] B))).inv ≫ e_tot.hom.appTop =
          (Scheme.ΓSpecIso (.of (A 0))).inv ≫ (Pi.π X 0).left.appTop := by
        rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, h_fst]
      exact congrArg (fun f : CommRingCat.of (A 0) ⟶ _ ↦ f.hom a) hc.symm
    · have hb : b ∈ Algebra.adjoin R (⋃ k : Fin n, Set.range (fun c : A k.succ ↦
          ((Scheme.ΓSpecIso (.of (A k.succ))).inv ≫ (Pi.π X' k).left.appTop).hom c)) :=
        hadj' ▸ trivial
      let ψ : B →ₐ[R] Γ((∏ᶜ X).left, ⊤) :=
        { toRingHom := p_tail.left.appTop.hom
          commutes' := fun r ↦ by
            have hc : (Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X').hom.appTop ≫ p_tail.left.appTop =
                (Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop := by
              rw [← Scheme.Hom.comp_appTop, p_tail.w]
            exact congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f.hom r) hc }
      have hφb : φ (1 ⊗ₜ[R] b) = ψ b := by
        change ((Scheme.ΓSpecIso (.of (A 0 ⊗[R] B))).inv ≫ e_tot.hom.appTop).hom
            ((Algebra.TensorProduct.includeRight (R := R)) b) = p_tail.left.appTop b
        have hc : CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)).toRingHom ≫
            (Scheme.ΓSpecIso (.of (A 0 ⊗[R] B))).inv ≫ e_tot.hom.appTop =
            p_tail.left.appTop := by
          rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, h_snd,
            Scheme.Hom.comp_appTop, ← Category.assoc]
          change ((Scheme.ΓSpecIso Γ((∏ᶜ X').left, ⊤)).inv ≫ (∏ᶜ X').left.toSpecΓ.appTop) ≫
            p_tail.left.appTop = p_tail.left.appTop
          rw [toSpecΓ_appTop_eq, Category.id_comp]
        exact congrArg (fun f : B ⟶ _ ↦ f.hom b) hc
      rw [hφb]
      have hψb : ψ b ∈ Algebra.adjoin R (ψ '' (⋃ k : Fin n, Set.range (fun c : A k.succ ↦
          ((Scheme.ΓSpecIso (.of (A k.succ))).inv ≫ (Pi.π X' k).left.appTop).hom c))) := by
        rw [← AlgHom.map_adjoin]; exact Set.mem_image_of_mem ψ hb
      refine Algebra.adjoin_le ?_ hψb
      rintro _ ⟨_, hk, rfl⟩
      obtain ⟨k, ⟨c, rfl⟩⟩ := Set.mem_iUnion.mp hk
      refine Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨k.succ, ⟨c, ?_⟩⟩)
      have hπ : p_tail.left ≫ (Pi.π X' k).left = (Pi.π X k.succ).left := by
        change (p_tail ≫ Pi.π X' k).left = _; simp [p_tail]
      have hc : ((Scheme.ΓSpecIso (.of (A k.succ))).inv ≫ (Pi.π X' k).left.appTop) ≫
          p_tail.left.appTop = (Scheme.ΓSpecIso (.of (A k.succ))).inv ≫ (Pi.π X k.succ).left.appTop := by
        rw [Category.assoc, ← Scheme.Hom.comp_appTop, hπ]
      exact congrArg (fun f : CommRingCat.of (A k.succ) ⟶ _ ↦ f.hom c) hc.symm

/-- A finite product over `Spec R` of affine schemes `Spec (A g)` is affine and its global
sections are generated over `R` by the images of `A g`. -/
theorem isAffine_and_adjoin_pi {R I : Type} [CommRing R] [Fintype I]
    (A : I → Type) [∀ g, CommRing (A g)] [∀ g, Algebra R (A g)] :
    let X : I → Over (Spec (.of R)) :=
      fun g ↦ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (A g))))
    IsAffine (∏ᶜ X).left ∧
      letI : Algebra R Γ((∏ᶜ X).left, ⊤) :=
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop).hom.toAlgebra
      Algebra.adjoin R (⋃ g : I, Set.range
        (fun a : A g ↦ ((Scheme.ΓSpecIso (.of (A g))).inv ≫ (Pi.π X g).left.appTop).hom a)) = ⊤ := by
  intro X
  let e := Fintype.equivFin I
  let iso := piEquivProdIso e X
  obtain ⟨haff_fin, hadj_fin⟩ :=
    isAffine_and_adjoin_piFin (R := R) (Fintype.card I) (fun k ↦ A (e.symm k))
  have : IsIso iso.hom.left := inferInstanceAs (IsIso ((Over.forget _).map iso.hom))
  have haff : IsAffine (∏ᶜ X).left := IsAffine.of_isIso iso.hom.left
  refine ⟨haff, top_unique fun x _ ↦ ?_⟩
  let : Algebra R Γ((∏ᶜ X).left, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop).hom.toAlgebra
  let X_fin : Fin (Fintype.card I) → Over (Spec (.of R)) :=
    fun k ↦ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (A (e.symm k)))))
  let : Algebra R Γ((∏ᶜ X_fin).left, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X_fin).hom.appTop).hom.toAlgebra
  let ψ : Γ((∏ᶜ X_fin).left, ⊤) →ₐ[R] Γ((∏ᶜ X).left, ⊤) :=
    { toRingHom := iso.hom.left.appTop.hom
      commutes' := fun r ↦ by
        have hc : (Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X_fin).hom.appTop ≫
            iso.hom.left.appTop = (Scheme.ΓSpecIso (.of R)).inv ≫ (∏ᶜ X).hom.appTop := by
          rw [← Scheme.Hom.comp_appTop, iso.hom.w]
        exact congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f.hom r) hc }
  have hψ_surj : Function.Surjective ψ := by
    have : IsIso iso.hom.left.appTop := Scheme.Γ.map_isIso iso.hom.left.op
    exact ((ConcreteCategory.isIso_iff_bijective _).mp this).2
  obtain ⟨y, rfl⟩ := hψ_surj x
  have hy : y ∈ Algebra.adjoin R (⋃ k : Fin (Fintype.card I), Set.range
      (fun a : A (e.symm k) ↦
        ((Scheme.ΓSpecIso (.of (A (e.symm k)))).inv ≫ (Pi.π X_fin k).left.appTop).hom a)) :=
    hadj_fin ▸ trivial
  have hψy : ψ y ∈ Algebra.adjoin R (ψ '' (⋃ k : Fin (Fintype.card I), Set.range
      (fun a : A (e.symm k) ↦
        ((Scheme.ΓSpecIso (.of (A (e.symm k)))).inv ≫ (Pi.π X_fin k).left.appTop).hom a))) := by
    rw [← AlgHom.map_adjoin]; exact Set.mem_image_of_mem ψ hy
  refine Algebra.adjoin_le ?_ hψy
  rintro _ ⟨_, hk, rfl⟩
  obtain ⟨k, ⟨a, rfl⟩⟩ := Set.mem_iUnion.mp hk
  refine Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨e.symm k, ⟨a, ?_⟩⟩)
  have hπ : iso.hom.left ≫ (Pi.π X_fin k).left = (Pi.π X (e.symm k)).left := by
    change (iso.hom ≫ Pi.π (fun j ↦ X (e.symm j)) k).left = _
    simp [iso, piEquivProdIso]
  have hc : ((Scheme.ΓSpecIso (.of (A (e.symm k)))).inv ≫ (Pi.π X_fin k).left.appTop) ≫
      iso.hom.left.appTop =
      (Scheme.ΓSpecIso (.of (A (e.symm k)))).inv ≫ (Pi.π X (e.symm k)).left.appTop := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hπ]
  exact congrArg (fun f : CommRingCat.of (A (e.symm k)) ⟶ _ ↦ f.hom a) hc.symm

end Lib.HilbertModularForms.Geometry.Engine
