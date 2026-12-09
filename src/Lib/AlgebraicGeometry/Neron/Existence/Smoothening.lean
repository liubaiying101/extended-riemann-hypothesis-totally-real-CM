module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronDefect
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Lib.AlgebraicGeometry.Neron.Existence.SmootheningStep
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.CategoryTheory.Comma.Over

/-!
# Global Smoothening over a Discrete Valuation Ring (BLR §3.4, Theorem 2)

Proves the global smoothening theorem for flat schemes of finite type over a discrete valuation
ring `R` with smooth generic fibre of relative dimension `d`, by well-founded induction on
`(e, Y)` where `e : ℕ` bounds the Néron defect of the given section family `E` and `Y : Closeds X`
is a closed subset of the special fibre containing all reductions of sections with positive defect.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct
universe u
namespace Lib.AlgebraicGeometry.Neron.Existence

section Helpers

private lemma isIso_morphismRestrict_of_le {X₁ X : Scheme.{u}} (b : X₁ ⟶ X) {W' W : X.Opens} (hW : W' ≤ W) [IsIso (b ∣_ W)] : IsIso (b ∣_ W') := by
  let invW := inv (b ∣_ W); have hinv_b : invW ≫ (b ⁻¹ᵁ W).ι ≫ b = W.ι := by rw [← morphismRestrict_ι, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hrange : Set.range (X.homOfLE hW ≫ invW ≫ (b ⁻¹ᵁ W).ι) ⊆ Set.range (b ⁻¹ᵁ W').ι := by
    rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, hinv_b, Scheme.homOfLE_ι]; exact x.property
  let j := IsOpenImmersion.lift (b ⁻¹ᵁ W').ι (X.homOfLE hW ≫ invW ≫ (b ⁻¹ᵁ W).ι) hrange; have hj : j ≫ (b ⁻¹ᵁ W').ι = X.homOfLE hW ≫ invW ≫ (b ⁻¹ᵁ W).ι := IsOpenImmersion.lift_fac _ _ _
  have hcomm : (b ∣_ W') ≫ X.homOfLE hW = X₁.homOfLE (Scheme.Hom.preimage_mono b hW) ≫ (b ∣_ W) := by
    rw [← cancel_mono W.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
  refine ⟨j, (cancel_mono (b ⁻¹ᵁ W').ι).mp ?_, (cancel_mono W'.ι).mp ?_⟩
  · calc ((b ∣_ W') ≫ j) ≫ (b ⁻¹ᵁ W').ι = ((b ∣_ W') ≫ X.homOfLE hW) ≫ invW ≫ (b ⁻¹ᵁ W).ι := by rw [Category.assoc, hj, Category.assoc]
      _ = X₁.homOfLE (Scheme.Hom.preimage_mono b hW) ≫ ((b ∣_ W) ≫ invW) ≫ (b ⁻¹ᵁ W).ι := by rw [hcomm, Category.assoc, Category.assoc]
      _ = 𝟙 _ ≫ (b ⁻¹ᵁ W').ι := by rw [IsIso.hom_inv_id, Category.id_comp, Scheme.homOfLE_ι, Category.id_comp]
  · calc (j ≫ (b ∣_ W')) ≫ W'.ι = j ≫ (b ⁻¹ᵁ W').ι ≫ b := by rw [Category.assoc, morphismRestrict_ι]
      _ = X.homOfLE hW ≫ invW ≫ (b ⁻¹ᵁ W).ι ≫ b := by rw [← Category.assoc j, hj, Category.assoc, Category.assoc]
      _ = 𝟙 _ ≫ W'.ι := by rw [hinv_b, Scheme.homOfLE_ι, Category.id_comp]

private lemma isIso_morphismRestrict_comp {X₂ X₁ X : Scheme.{u}} (b₂ : X₂ ⟶ X₁) (b₁ : X₁ ⟶ X) (W : X.Opens) [h1 : IsIso (b₁ ∣_ W)] [h2 : IsIso (b₂ ∣_ (b₁ ⁻¹ᵁ W))] : IsIso ((b₂ ≫ b₁) ∣_ W) := by
  rw [morphismRestrict_comp b₂ b₁ W]; exact @IsIso.comp_isIso _ _ _ _ _ (b₂ ∣_ b₁ ⁻¹ᵁ W) (b₁ ∣_ W) h2 h1

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]

private lemma isClosed_specialFiber_set {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) : IsClosed { x : X | f x = closedPoint R } := by
  rw [show { x : X | f x = closedPoint R } = Set.range (TauCeti.specialFiberι R f) from (TauCeti.range_specialFiberι R f).symm]
  exact (TauCeti.isClosedImmersion_specialFiberι R f).isClosedEmbedding.isClosed_range

private lemma range_genericFiberι_subset_compl {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (Y : Closeds X) (hYs : ∀ x ∈ Y, f x = closedPoint R) : Set.range (TauCeti.genericFiberι R K f) ⊆ (Y.compl : Set X) := by
  rintro _ ⟨z, rfl⟩ hy; have h2 : TauCeti.genericFiberι R K f z ∈ Set.range (TauCeti.genericFiberι R K f) := ⟨z, rfl⟩; rw [TauCeti.range_genericFiberι R K f] at h2
  have hne : genericPoint (Spec (.of R)) ≠ closedPoint R := by rw [genericPoint_spec_eq_specAlgebraMap R K]; intro heq; exact (mem_opensRange_specAlgebraMap_iff R K (closedPoint R)).mp (heq ▸ ⟨closedPoint K, rfl⟩) rfl
  exact hne (h2.symm.trans (hYs _ hy))

private def genericFiberIsoOfIsIsoRestrict {X' X : Scheme.{u}} [X'.Over (Spec (.of R))] [X.Over (Spec (.of R))] (b : X' ⟶ X) (hb : b ≫ (X ↘ Spec (.of R)) = (X' ↘ Spec (.of R))) (W : X.Opens)
    (hKW : Set.range (TauCeti.genericFiberι R K (X ↘ Spec (.of R))) ⊆ (W : Set X)) [IsIso (b ∣_ W)] :
    { e : TauCeti.genericFiber R K (X' ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (X ↘ Spec (.of R)) // e.hom.left ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) = TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) ≫ b } := by
  let gK := TauCeti.genericFiberι R K (X ↘ Spec (.of R)); let gK' := TauCeti.genericFiberι R K (X' ↘ Spec (.of R))
  let homLeft := Limits.pullback.lift (gK' ≫ b) (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).hom (by dsimp; rw [Category.assoc, hb]; exact TauCeti.genericFiberι_toBase R K _)
  have hhomL : homLeft ≫ gK = gK' ≫ b := Limits.pullback.lift_fst _ _ _; let gW := IsOpenImmersion.lift W.ι gK (by rwa [Scheme.Opens.range_ι]); have hgW : gW ≫ W.ι = gK := IsOpenImmersion.lift_fac _ _ _
  let invToX' := gW ≫ inv (b ∣_ W) ≫ (b ⁻¹ᵁ W).ι; have hinv_b : invToX' ≫ b = gK := by rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc (inv (b ∣_ W)), IsIso.inv_hom_id, Category.id_comp, hgW]
  let invLeft : (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left ⟶ (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left :=
    Limits.pullback.lift invToX' (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom (by dsimp; rw [← hb, ← Category.assoc, hinv_b]; exact TauCeti.genericFiberι_toBase R K _)
  have hinvL : invLeft ≫ gK' = invToX' := Limits.pullback.lift_fst _ _ _
  have hmem' : ∀ z, gK' z ∈ b ⁻¹ᵁ W := fun z ↦ by change b (gK' z) ∈ (W : Set X); rw [(Scheme.Hom.comp_apply gK' b z).symm.trans ((congrArg (· z) hhomL.symm).trans (Scheme.Hom.comp_apply homLeft gK z))]; exact hKW ⟨homLeft z, rfl⟩
  let gW' := IsOpenImmersion.lift (b ⁻¹ᵁ W).ι gK' fun _ ⟨z, hz⟩ ↦ by rw [← hz, Scheme.Opens.range_ι]; exact hmem' z
  have hgW' : gW' ≫ (b ⁻¹ᵁ W).ι = gK' := IsOpenImmersion.lift_fac _ _ _; have hgW_eq : gW' ≫ (b ∣_ W) = homLeft ≫ gW := by rw [← cancel_mono W.ι, Category.assoc, Category.assoc, morphismRestrict_ι, hgW, ← Category.assoc, hgW', hhomL]
  refine ⟨Over.isoMk { hom := homLeft, inv := invLeft, hom_inv_id := ?_, inv_hom_id := ?_ } (by simp [homLeft]), hhomL⟩
  · apply Limits.pullback.hom_ext
    · calc (homLeft ≫ invLeft) ≫ gK' = homLeft ≫ (invLeft ≫ gK') := Category.assoc _ _ _
        _ = (homLeft ≫ gW) ≫ inv (b ∣_ W) ≫ (b ⁻¹ᵁ W).ι := by rw [hinvL]; rfl
        _ = 𝟙 _ ≫ gK' := by rw [← hgW_eq, Category.assoc gW' (b ∣_ W), ← Category.assoc (b ∣_ W), IsIso.hom_inv_id, Category.id_comp, hgW', Category.id_comp]
    · simp [homLeft, invLeft]
  · apply Limits.pullback.hom_ext
    · calc (invLeft ≫ homLeft) ≫ gK = (invLeft ≫ gK') ≫ b := by rw [Category.assoc, hhomL, Category.assoc]
        _ = 𝟙 _ ≫ gK := by rw [hinvL, hinv_b, Category.id_comp]
    · simp [homLeft, invLeft]

private lemma smoothOfRelativeDimension_of_overIso {S : Scheme.{u}} {A B : Over S} (e : A ≅ B) (d : ℕ) [SmoothOfRelativeDimension d B.hom] : SmoothOfRelativeDimension d A.hom := by
  rw [← Over.w e.hom]; have : SmoothOfRelativeDimension (0 + d) (e.hom.left ≫ B.hom) := inferInstance; rwa [Nat.zero_add] at this

private lemma mem_smoothLocusOfDim_genericPoint_of_section {X : Scheme.{u}} [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
    (d : ℕ) [SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom] (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) :
    a (genericPoint (Spec (.of R))) ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R X d := by
  let gK := TauCeti.genericFiberι R K (X ↘ Spec (.of R))
  obtain ⟨z, hz⟩ : a (genericPoint (Spec (.of R))) ∈ Set.range gK := by rw [TauCeti.range_genericFiberι R K (X ↘ Spec (.of R))]; exact (Scheme.Hom.comp_apply a (X ↘ Spec (.of R)) (genericPoint (Spec (.of R)))).symm.trans (congrArg (· (genericPoint (Spec (.of R)))) ha)
  let : (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left.Over (Spec (.of R)) := ⟨gK ≫ (X ↘ Spec (.of R))⟩
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
  have : SmoothOfRelativeDimension d ((TauCeti.genericFiber R K (X ↘ Spec (.of R))).left ↘ Spec (.of R)) := by change SmoothOfRelativeDimension d (gK ≫ (X ↘ Spec (.of R))); rw [TauCeti.genericFiberι_toBase]; exact inferInstanceAs (SmoothOfRelativeDimension (d + 0) _)
  have : Smooth ((TauCeti.genericFiber R K (X ↘ Spec (.of R))).left ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d _; have : gK.IsOver (Spec (.of R)) := ⟨rfl⟩; have : IsOpenImmersion gK := TauCeti.isOpenImmersion_genericFiberι R K _
  have hz_mem : z ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left d := by rw [TauCeti.AlgebraicGeometry.smoothLocusOfDim_eq_top]; trivial
  rw [← TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_eq R X gK d] at hz_mem; rwa [← hz]

private lemma not_mem_smoothLocus_of_neronDefect_pos {X : Scheme.{u}} [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
    (d : ℕ) [SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom] (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) (hpos : 0 < neronDefect R X d a) :
    a (closedPoint R) ∉ (X ↘ Spec (.of R)).smoothLocus := by
  intro hsm; rw [← TauCeti.AlgebraicGeometry.iSup_smoothLocusOfDim_eq_smoothLocus R X] at hsm; obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.mp hsm
  have hgen_d := mem_smoothLocusOfDim_genericPoint_of_section (K := K) d a ha; have hgen_n := ((IsLocalRing.specializes_closedPoint (genericPoint (Spec (.of R)))).map a.continuous).mem_open (TauCeti.AlgebraicGeometry.smoothLocusOfDim R X n).isOpen hn
  have hdn : d = n := by_contra fun hne ↦ (TauCeti.AlgebraicGeometry.disjoint_smoothLocusOfDim R X hne).le_bot ⟨hgen_d, hgen_n⟩
  exact hpos.ne' ((neronDefect_eq_zero_iff_mem_smoothLocusOfDim d a ha hgen_d).mpr (hdn ▸ hn))

private lemma exists_section_lift_of_isIso_restrict {X₁ X : Scheme.{u}} [X₁.Over (Spec (.of R))] [X.Over (Spec (.of R))] [LocallyOfFinitePresentation (X₁ ↘ Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
    (b : X₁ ⟶ X) (hb : b ≫ (X ↘ Spec (.of R)) = (X₁ ↘ Spec (.of R))) (W : X.Opens) [IsIso (b ∣_ W)] (d : ℕ) (a : Spec (.of R) ⟶ X) (ha : a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R))) (haW : a (closedPoint R) ∈ W) :
    ∃ a₁ : Spec (.of R) ⟶ X₁, a₁ ≫ b = a ∧ a₁ ≫ (X₁ ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) ∧ b (a₁ (closedPoint R)) = a (closedPoint R) ∧ neronDefect R X₁ d a₁ = neronDefect R X d a := by
  have hrange : Set.range a ⊆ Set.range W.ι := by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact ((IsLocalRing.specializes_closedPoint z).map a.continuous).mem_open W.isOpen haW
  let aW := IsOpenImmersion.lift W.ι a hrange; have haW_fac : aW ≫ W.ι = a := IsOpenImmersion.lift_fac _ _ _; let a₁ : Spec (.of R) ⟶ X₁ := aW ≫ inv (b ∣_ W) ≫ (b ⁻¹ᵁ W).ι
  have ha₁b : a₁ ≫ b = a := by rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc (inv (b ∣_ W)), IsIso.inv_hom_id, Category.id_comp, haW_fac]
  have hb_pt : b (a₁ (closedPoint R)) = a (closedPoint R) := (Scheme.Hom.comp_apply a₁ b (closedPoint R)).symm.trans (congrArg (· (closedPoint R)) ha₁b); have : b.IsOver (Spec (.of R)) := ⟨hb⟩
  exact ⟨a₁, ha₁b, by rw [← hb, ← Category.assoc, ha₁b, ha], hb_pt, by have h := neronDefect_eq_of_isIso_morphismRestrict b W d a₁ (hb_pt.symm ▸ haW); rwa [ha₁b] at h⟩

end Helpers

section GoodOpenTransfer

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private def IsGoodOpen {X : Scheme.{u}} [X.Over (Spec (.of R))] (d : ℕ) (Y : Closeds X) (U : X.affineOpens)
    (E : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }) : Prop :=
  letI A := Γ(X, U); letI I := (Scheme.IdealSheafData.vanishingIdeal Y).ideal U
  haveI : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
  ∃ (_ : Algebra (ResidueField R) (A ⧸ I)) (_ : IsScalarTower R (ResidueField R) (A ⧸ I)),
    Algebra.Smooth (ResidueField R) (A ⧸ I) ∧ Module.Free (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) ∧ d < Module.finrank (A ⧸ I) ((A ⧸ I) ⊗[A] Ω[A⁄R]) ∧
    ∀ π : R, Irreducible π → ∀ f : A, (∀ a ∈ E, ∀ haU : a.val (closedPoint R) ∈ U.1, π ∣ (Scheme.ΓSpecIso (.of R)).hom
      (a.val.appLE U.1 ⊤ (fun z _ ↦ ((specializes_closedPoint z).map a.val.continuous).mem_open U.1.isOpen haU) f)) → f ∈ I

private def kaehlerSemilinearEquiv {A A₁ B₀ B₁ : Type u} [CommRing A] [CommRing A₁] [CommRing B₀] [CommRing B₁]
    [Algebra R A] [Algebra R A₁] [Algebra A B₀] [Algebra A₁ B₁] (eA : A ≃ₐ[R] A₁) (eB : B₀ ≃+* B₁)
    [RingHomInvPair eB.toRingHom eB.symm.toRingHom] [RingHomInvPair eB.symm.toRingHom eB.toRingHom]
    (heAB : ∀ a : A, eB (algebraMap A B₀ a) = algebraMap A₁ B₁ (eA a)) : (B₀ ⊗[A] Ω[A⁄R]) ≃ₛₗ[eB.toRingHom] (B₁ ⊗[A₁] Ω[A₁⁄R]) := by
  let : Algebra A A₁ := eA.toRingHom.toAlgebra; have : IsScalarTower R A A₁ := IsScalarTower.of_algebraMap_eq fun r ↦ (eA.commutes r).symm
  let : Algebra A B₁ := ((algebraMap A₁ B₁).comp eA.toRingHom).toAlgebra; have : IsScalarTower A A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FormallyEtale A A₁ := Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := eA.toRingEquiv) fun _ ↦ rfl)
  let eq1 := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B₁ B₁) (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A₁).symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A A₁ B₁ B₁ Ω[A⁄R])
  let eB_A : B₀ ≃ₗ[A] B₁ := { eB.toAddEquiv with map_smul' := fun a b₀ ↦ (by dsimp; rw [Algebra.smul_def, Algebra.smul_def, map_mul, heAB]; rfl) }
  let eq3₀ := TensorProduct.AlgebraTensorModule.congr eB_A (LinearEquiv.refl A Ω[A⁄R])
  let eq3 : (B₀ ⊗[A] Ω[A⁄R]) ≃ₛₗ[eB.toRingHom] (B₁ ⊗[A] Ω[A⁄R]) :=
    { eq3₀.toAddEquiv with
      map_smul' := fun b x ↦ by
        induction x with
        | tmul b' ω => change eq3₀ ((b * b') ⊗ₜ[A] ω) = eB b • (eB b' ⊗ₜ[A] ω); rw [TensorProduct.AlgebraTensorModule.congr_tmul]; change eB (b * b') ⊗ₜ[A] ω = (eB b * eB b') ⊗ₜ[A] ω; rw [map_mul]
        | add x y hx hy => change eq3₀ (b • (x + y)) = eB b • eq3₀ (x + y); rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hx hy }
  exact { eq3.toAddEquiv.trans eq1.symm.toAddEquiv with
    map_smul' := fun b x ↦ (by change eq1.symm (eq3 (b • x)) = eB b • eq1.symm (eq3 x); rw [eq3.map_smulₛₗ, eq1.symm.map_smul]; rfl) }

private lemma good_open_transfer {X₁ X : Scheme.{u}} [X₁.Over (Spec (.of R))] [X.Over (Spec (.of R))]
    (b₁ : X₁ ⟶ X) (hb₁ : b₁ ≫ (X ↘ Spec (.of R)) = (X₁ ↘ Spec (.of R))) (d : ℕ) (U : X.affineOpens) [IsIso (b₁ ∣_ U.1)]
    (Y₀ : Closeds X) (Y₁ : Closeds X₁) (hY_eq : ∀ x₁ ∈ b₁ ⁻¹ᵁ U.1, (x₁ ∈ (Y₁ : Set X₁) ↔ b₁ x₁ ∈ (Y₀ : Set X)))
    (E₀ : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }) (E₁ : Set { a : Spec (.of R) ⟶ X₁ // a ≫ (X₁ ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) })
    (hE_lift : ∀ a ∈ E₀, a.val (closedPoint R) ∈ U.1 → ∃ a₁ ∈ E₁, a₁.val ≫ b₁ = a.val) (hU_good : IsGoodOpen d Y₀ U E₀) :
    ∃ hU₁ : IsAffineOpen (b₁ ⁻¹ᵁ U.1), IsGoodOpen d Y₁ ⟨b₁ ⁻¹ᵁ U.1, hU₁⟩ E₁ := by
  let U₁_op : X₁.Opens := b₁ ⁻¹ᵁ U.1; have : IsAffine U.1.toScheme := U.property; have hU₁_aff : IsAffine U₁_op.toScheme := IsAffine.of_isIso (b₁ ∣_ U.1); let U₁ : X₁.affineOpens := ⟨U₁_op, hU₁_aff⟩; refine ⟨hU₁_aff, ?_⟩
  let A := Γ(X, U); let A₁ := Γ(X₁, U₁); let I₀ := (Scheme.IdealSheafData.vanishingIdeal Y₀).ideal U; let I₁ := (Scheme.IdealSheafData.vanishingIdeal Y₁).ideal U₁
  let : Algebra R A := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom.toAlgebra
  let : Algebra R A₁ := ((Scheme.ΓSpecIso (.of R)).inv ≫ (X₁ ↘ Spec (.of R)).appLE ⊤ U₁.1 le_top).hom.toAlgebra; let φ : Γ(X, U) ⟶ Γ(X₁, U₁) := b₁.appLE U.1 U₁.1 le_rfl
  have hφ_eq : φ ≫ U₁.1.topIso.inv = U.1.topIso.inv ≫ (b₁ ∣_ U.1).appTop := by
    have hL : U.1.ι.appLE U.1 ⊤ (by simp) = U.1.topIso.inv := by rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 2
    have hR : U₁.1.ι.appLE U₁.1 ⊤ (by simp) = U₁.1.topIso.inv := by rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; congr 2
    rw [← hL, ← hR, Scheme.Hom.appLE_comp_appLE U₁.1.ι b₁ U.1 U₁.1 ⊤ le_rfl (by simp), Scheme.Hom.appTop]
    have happ : ∀ {g : U₁.1.toScheme ⟶ X} (hg : g = (b₁ ∣_ U.1) ≫ U.1.ι) h1, g.appLE U.1 ⊤ h1 = U.1.ι.appLE U.1 ⊤ (by simp) ≫ (b₁ ∣_ U.1).app ⊤ := by rintro g rfl h1; rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE (b₁ ∣_ U.1) U.1.ι]; simp only [Scheme.Hom.appLE]; rfl
    exact happ (morphismRestrict_ι b₁ U.1).symm _
  have hφ_iso : IsIso φ := by have : IsIso ((b₁ ∣_ U.1).appTop) := inferInstanceAs (IsIso ((b₁ ∣_ U.1).app ⊤)); rw [show φ = U.1.topIso.inv ≫ (b₁ ∣_ U.1).appTop ≫ U₁.1.topIso.hom by rw [← Category.assoc, ← hφ_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]]; infer_instance
  let eA : A ≃ₐ[R] A₁ := { (asIso φ).commRingCatIsoToRingEquiv with commutes' := fun r ↦ (by
    change φ.hom (((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ U.1 le_top).hom r) = ((Scheme.ΓSpecIso (.of R)).inv ≫ (X₁ ↘ Spec (.of R)).appLE ⊤ U₁.1 le_top).hom r; rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Category.assoc]
    have happ : ∀ {g : X₁ ⟶ Spec (.of R)} (hg : g = X₁ ↘ Spec (.of R)) h1, g.appLE ⊤ U₁.1 h1 = (X₁ ↘ Spec (.of R)).appLE ⊤ U₁.1 le_top := by rintro g rfl h1; rfl
    dsimp only [φ]; erw [Scheme.Hom.appLE_comp_appLE, happ hb₁ _]) }
  have hspec_fac : Spec.map φ ≫ U.property.fromSpec = U₁.property.fromSpec ≫ b₁ := IsAffineOpen.SpecMap_appLE_fromSpec b₁ U.property U₁.property le_rfl
  have hI₁_eq : I₁ = I₀.map eA.toRingHom := by
    dsimp only [I₀, I₁]; rw [Scheme.IdealSheafData.vanishingIdeal_ideal, Scheme.IdealSheafData.vanishingIdeal_ideal]
    ext f₁; obtain ⟨f, rfl⟩ := eA.surjective f₁; rw [PrimeSpectrum.mem_vanishingIdeal, Ideal.mem_map_iff_of_surjective eA.toRingHom eA.surjective]
    refine ⟨fun hf ↦ ⟨f, (PrimeSpectrum.mem_vanishingIdeal _ _).mpr fun p hp ↦ ?_, rfl⟩, fun ⟨g, hg, hgf⟩ p hp ↦ ?_⟩
    · let q₀ : U.1.toScheme := ⟨U.property.fromSpec p, U.property.range_fromSpec.subset ⟨p, rfl⟩⟩; let q₁ : (b₁ ⁻¹ᵁ U.1).toScheme := inv (b₁ ∣_ U.1) q₀
      have hq₁_eq : b₁ (U₁.1.ι q₁) = U.property.fromSpec p := by have h := congrArg (· q₁) (morphismRestrict_ι b₁ U.1); rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h; change (b₁ ∣_ U.1 ≫ U.1.ι) q₁ = b₁ (U₁.1.ι q₁) at h; rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (inv (b₁ ∣_ U.1)) (b₁ ∣_ U.1), IsIso.inv_hom_id] at h; exact h.symm
      obtain ⟨p₁, hp₁⟩ : ∃ p₁ : PrimeSpectrum A₁, U₁.property.fromSpec p₁ = U₁.1.ι q₁ := Set.mem_range.mp (U₁.property.range_fromSpec.ge q₁.2)
      have hp_eq : p = PrimeSpectrum.comap eA.toRingHom p₁ := by have hU : IsAffineOpen U.1 := U.property; have h3 := congrArg (· p₁) hspec_fac; rw [Scheme.Hom.comp_apply (Spec.map φ) U.property.fromSpec p₁, Scheme.Hom.comp_apply U₁.property.fromSpec b₁ p₁] at h3; exact hU.fromSpec.isOpenEmbedding.injective (hq₁_eq.symm.trans (by rw [← hp₁]; exact h3.symm))
      rw [hp_eq]; exact hf p₁ ((hY_eq _ (hp₁ ▸ q₁.2)).mpr (by rw [hp₁, hq₁_eq]; exact hp))
    · rw [← eA.injective hgf]; have h1 := (Scheme.Hom.comp_apply (Spec.map φ) U.property.fromSpec p).symm.trans ((congrArg (· p) hspec_fac).trans (Scheme.Hom.comp_apply U₁.property.fromSpec b₁ p))
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hg _ (by change U.property.fromSpec (Spec.map φ p) ∈ (Y₀ : Set X); rw [h1]; exact (hY_eq _ (U₁.property.range_fromSpec.subset ⟨p, rfl⟩)).mp hp)
  obtain ⟨algkB₀, hstkB₀, hsm₀, hfree₀, hrank₀, hdense₀⟩ := hU_good; let : Algebra (ResidueField R) (A ⧸ I₀) := algkB₀; have : IsScalarTower R (ResidueField R) (A ⧸ I₀) := hstkB₀
  let eB : (A ⧸ I₀) ≃+* (A₁ ⧸ I₁) := Ideal.quotientEquiv I₀ I₁ eA.toRingEquiv hI₁_eq; let : Algebra (ResidueField R) (A₁ ⧸ I₁) := (eB.toRingHom.comp (algebraMap (ResidueField R) (A ⧸ I₀))).toAlgebra
  have hstkB₁ : IsScalarTower R (ResidueField R) (A₁ ⧸ I₁) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change Ideal.Quotient.mk I₁ (algebraMap R A₁ r) = eB (algebraMap (ResidueField R) (A ⧸ I₀) (algebraMap R (ResidueField R) r)); rw [← IsScalarTower.algebraMap_apply R (ResidueField R) (A ⧸ I₀)]; change Ideal.Quotient.mk I₁ (algebraMap R A₁ r) = Ideal.Quotient.mk I₁ (eA (algebraMap R A r)); rw [eA.commutes]
  have hsm₁ : Algebra.Smooth (ResidueField R) (A₁ ⧸ I₁) := Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := eB) fun _ ↦ rfl)
  let : RingHomInvPair eB.toRingHom eB.symm.toRingHom := ⟨RingHom.ext eB.symm_apply_apply, RingHom.ext eB.apply_symm_apply⟩; let : RingHomInvPair eB.symm.toRingHom eB.toRingHom := ⟨RingHom.ext eB.apply_symm_apply, RingHom.ext eB.symm_apply_apply⟩
  let eqK := kaehlerSemilinearEquiv eA eB fun _ ↦ rfl; let b₀ := Module.Free.chooseBasis (A ⧸ I₀) ((A ⧸ I₀) ⊗[A] Ω[A⁄R])
  let b₁b : Module.Basis (Module.Free.ChooseBasisIndex (A ⧸ I₀) ((A ⧸ I₀) ⊗[A] Ω[A⁄R])) (A₁ ⧸ I₁) ((A₁ ⧸ I₁) ⊗[A₁] Ω[A₁⁄R]) :=
    Module.Basis.mk (v := fun i ↦ eqK (b₀ i)) (linearIndependent_iff.mpr fun l hl ↦ Finsupp.ext fun i ↦ eB.apply_symm_apply (l i) ▸ by
        have h0 : eqK (Finsupp.linearCombination (A ⧸ I₀) b₀ (l.mapRange eB.symm (map_zero _))) = 0 := by rw [Finsupp.linearCombination_apply] at hl; rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun _ ↦ by simp), map_finsuppSum]; simpa only [eqK.map_smulₛₗ, show ∀ x, eB.toRingHom (eB.symm x) = x from eB.apply_symm_apply] using hl
        simpa [Finsupp.mapRange_apply] using congrFun (congrArg DFunLike.coe (linearIndependent_iff.mp b₀.linearIndependent _ (eqK.injective (h0.trans (map_zero eqK).symm)))) i)
      (fun y _ ↦ by rw [← eqK.apply_symm_apply y, ← b₀.linearCombination_repr (eqK.symm y), Finsupp.linearCombination_apply, map_finsuppSum]; exact Submodule.sum_mem _ fun i _ ↦ by dsimp only; rw [eqK.map_smulₛₗ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hfin : Module.finrank (A₁ ⧸ I₁) ((A₁ ⧸ I₁) ⊗[A₁] Ω[A₁⁄R]) = Module.finrank (A ⧸ I₀) ((A ⧸ I₀) ⊗[A] Ω[A⁄R]) := by
    by_cases hnontriv₀ : Nontrivial (A ⧸ I₀)
    · have : Nontrivial (A₁ ⧸ I₁) := @Equiv.nontrivial _ _ eB.symm.toEquiv hnontriv₀; simp only [Module.finrank, b₁b.mk_eq_rank''.symm.trans b₀.mk_eq_rank'']
    · have : Subsingleton (A ⧸ I₀) := not_nontrivial_iff_subsingleton.mp hnontriv₀; have : Subsingleton (A₁ ⧸ I₁) := @Equiv.subsingleton _ _ eB.symm.toEquiv this
      have : Subsingleton ((A ⧸ I₀) ⊗[A] Ω[A⁄R]) := Module.subsingleton (A ⧸ I₀) _; have : Subsingleton ((A₁ ⧸ I₁) ⊗[A₁] Ω[A₁⁄R]) := Module.subsingleton (A₁ ⧸ I₁) _; simp only [Module.finrank, rank_subsingleton]
  refine ⟨‹Algebra (ResidueField R) (A₁ ⧸ I₁)›, hstkB₁, hsm₁, Module.Free.of_basis b₁b, hfin ▸ hrank₀, fun π hπ f₁ hf₁ ↦ ?_⟩; obtain ⟨f, rfl⟩ := eA.surjective f₁
  have hf₀ : f ∈ I₀ := hdense₀ π hπ f fun a haE haU ↦ by
    obtain ⟨a₁, ha₁E, ha₁b⟩ := hE_lift a haE haU
    have ha₁U : a₁.val (closedPoint R) ∈ U₁.1 := by change b₁ (a₁.val (closedPoint R)) ∈ U.1; have h' : b₁ (a₁.val (closedPoint R)) = (a₁.val ≫ b₁) (closedPoint R) := (Scheme.Hom.comp_apply _ _ _).symm; rw [h', ha₁b]; exact haU
    have hmem₁ : (⊤ : (Spec (.of R)).Opens) ≤ a₁.val ⁻¹ᵁ U₁.1 := fun z _ ↦ ((specializes_closedPoint z).map a₁.val.continuous).mem_open U₁.1.isOpen ha₁U
    have hmem₀ : (⊤ : (Spec (.of R)).Opens) ≤ a.val ⁻¹ᵁ U.1 := fun z _ ↦ ((specializes_closedPoint z).map a.val.continuous).mem_open U.1.isOpen haU
    have happ_eq : ∀ {g : Spec (.of R) ⟶ X} (hg : g = a.val) h1, g.appLE U.1 ⊤ h1 = a.val.appLE U.1 ⊤ hmem₀ := by rintro g rfl h1; rfl
    have happ : a.val.appLE U.1 ⊤ hmem₀ f = a₁.val.appLE U₁.1 ⊤ hmem₁ (eA f) := by change a.val.appLE U.1 ⊤ hmem₀ f = a₁.val.appLE U₁.1 ⊤ hmem₁ (b₁.appLE U.1 U₁.1 le_rfl f); rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, happ_eq ha₁b _]
    rw [happ]; exact hf₁ a₁ ha₁E ha₁U
  change eA f ∈ I₁; rw [hI₁_eq]; exact Ideal.mem_map_of_mem _ hf₀

end GoodOpenTransfer

section MainTheorem

private lemma exists_smoothening_aux {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (d e : ℕ) :
    ∀ {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
      [SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom] (Y : Closeds X), (∀ x ∈ Y, (X ↘ Spec (.of R)) x = closedPoint R) →
      ∀ (E : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }),
      (∀ a ∈ E, neronDefect R X d a.val ≤ e) → (∀ a ∈ E, 0 < neronDefect R X d a.val → a.val (closedPoint R) ∈ Y) →
    ∃ (X' : Scheme.{u}) (_ : X'.Over (Spec (.of R))) (_ : Flat (X' ↘ Spec (.of R))) (_ : LocallyOfFiniteType (X' ↘ Spec (.of R))) (b : X' ⟶ X),
      b ≫ (X ↘ Spec (.of R)) = (X' ↘ Spec (.of R)) ∧ IsProper b ∧ IsIso (b ∣_ (Y.compl : X.Opens)) ∧
      ∀ a ∈ E, ∃ a' : Spec (.of R) ⟶ X', a' ≫ b = a.val ∧ a' ≫ (X' ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) ∧ neronDefect R X' d a' = 0 := by
  classical
  induction e using Nat.strong_induction_on with
  | ind e ih_e =>
    intro X instOverX instFlatX instLFTX instQCX instSmX Y hYs E hEle hEY
    rcases eq_or_ne e 0 with rfl | he_pos
    · exact ⟨X, instOverX, instFlatX, instLFTX, 𝟙 X, Category.id_comp _, inferInstance, inferInstance, fun a haE ↦ ⟨a.val, Category.comp_id _, a.property, by simpa using hEle a haE⟩⟩
    · have : IsNoetherian (Spec (.of R)) := inferInstance; have : IsNoetherian X := { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R)), toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R)) }; have : NoetherianSpace X := AlgebraicGeometry.IsNoetherian.noetherianSpace
      induction Y using WellFoundedLT.induction generalizing E hEle with
      | ind Y ih_Y =>
        let E_max : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) } := { a | a ∈ E ∧ neronDefect R X d a.val = (e : ℕ∞) }
        by_cases hE_max : E_max.Nonempty
        · let Y₀ : Closeds X := ⟨closure ((fun a : E_max ↦ a.val.val (closedPoint R)) '' Set.univ), isClosed_closure⟩
          have hY₀_le : Y₀ ≤ Y := Y.isClosed.closure_subset_iff.mpr <| by rintro _ ⟨a, -, rfl⟩; exact hEY a.val a.property.1 (a.property.2 ▸ Nat.cast_pos.mpr (Nat.pos_of_ne_zero he_pos))
          have hY₀s : ∀ x ∈ Y₀, (X ↘ Spec (.of R)) x = closedPoint R := fun x hx ↦ hYs x (hY₀_le hx); have hY₀ne : (Y₀ : Set X).Nonempty := ⟨hE_max.some.val (closedPoint R), subset_closure ⟨⟨_, hE_max.some_mem⟩, Set.mem_univ _, rfl⟩⟩
          obtain ⟨U, hUY₀, hU_good⟩ := exists_affine_smooth_and_free_kaehler_of_dense_sections d Y₀ hY₀ne hY₀s E_max rfl fun a ha ↦ ha.2 ▸ Nat.cast_pos.mpr (Nat.pos_of_ne_zero he_pos)
          let Y_comp : Closeds X := ⟨(Y : Set X) ∩ (U.1 : Set X)ᶜ, Y.isClosed.inter U.1.isOpen.isClosed_compl⟩
          have hY_comp_lt : Y_comp < Y := lt_of_le_of_ne Set.inter_subset_left fun heq ↦ by obtain ⟨_, hxU, hxY₀⟩ := hUY₀; exact (heq.symm.le (hY₀_le hxY₀)).2 hxU
          have hY_comps : ∀ x ∈ Y_comp, (X ↘ Spec (.of R)) x = closedPoint R := fun x hx ↦ hYs x hx.1
          obtain ⟨X₁, instOver₁, instFlat₁, instLFT₁, b₁, hb₁, hProp₁, hIso₁, hLift₁⟩ := ih_Y Y_comp hY_comp_lt hY_comps { a | a ∈ E ∧ a.val (closedPoint R) ∈ Y_comp } (fun a ha ↦ hEle a ha.1) (fun a ha _ ↦ ha.2)
          have hQC₁ : QuasiCompact (X₁ ↘ Spec (.of R)) := by rw [← hb₁]; exact inferInstance
          have hSm₁ : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X₁ ↘ Spec (.of R))).hom := smoothOfRelativeDimension_of_overIso (genericFiberIsoOfIsIsoRestrict b₁ hb₁ Y_comp.compl (range_genericFiberι_subset_compl (K := K) (X ↘ Spec (.of R)) Y_comp hY_comps)).1 d
          have hAll₁ : ∀ a ∈ E, ∃ a₁ : { a₁ : Spec (.of R) ⟶ X₁ // a₁ ≫ (X₁ ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }, a₁.val ≫ b₁ = a.val ∧ (a.val (closedPoint R) ∈ Y_comp → neronDefect R X₁ d a₁.val = 0) ∧ (a.val (closedPoint R) ∉ Y_comp → neronDefect R X₁ d a₁.val = neronDefect R X d a.val) := fun a haE ↦ by
            by_cases ha_out : a.val (closedPoint R) ∈ Y_comp
            · obtain ⟨a₁, ha₁b, ha₁_base, ha₁_def⟩ := hLift₁ a ⟨haE, ha_out⟩; exact ⟨⟨a₁, ha₁_base⟩, ha₁b, fun _ ↦ ha₁_def, fun h ↦ absurd ha_out h⟩
            · obtain ⟨a₁, ha₁b, ha₁_base, -, ha₁_def⟩ := exists_section_lift_of_isIso_restrict b₁ hb₁ Y_comp.compl d a.val a.property ha_out; exact ⟨⟨a₁, ha₁_base⟩, ha₁b, fun h ↦ absurd h ha_out, fun _ ↦ ha₁_def⟩
          choose lift₁ hlift₁_b hlift₁_in hlift₁_out using fun a : E ↦ hAll₁ a.val a.property
          let E₁_pos : Set { a₁ : Spec (.of R) ⟶ X₁ // a₁ ≫ (X₁ ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) } := { a₁ | a₁ ∈ Set.range lift₁ ∧ 0 < neronDefect R X₁ d a₁.val ∧ b₁ (a₁.val (closedPoint R)) ∈ Y₀ }
          let Y₁ : Closeds X₁ := ⟨closure ((fun a₁ : E₁_pos ↦ a₁.val.val (closedPoint R)) '' Set.univ), isClosed_closure⟩
          have hY₁s : ∀ x ∈ Y₁, (X₁ ↘ Spec (.of R)) x = closedPoint R := (isClosed_specialFiber_set (X₁ ↘ Spec (.of R))).closure_subset_iff.mpr <| by rintro _ ⟨a₁, -, rfl⟩; exact (Scheme.Hom.comp_apply a₁.val.val (X₁ ↘ Spec (.of R)) (closedPoint R)).symm.trans (congrArg (· (closedPoint R)) a₁.val.property)
          have : IsIso (b₁ ∣_ U.1) := isIso_morphismRestrict_of_le (W := Y_comp.compl) b₁ fun _ hxU (hxYc : _ ∈ Y_comp) ↦ hxYc.2 hxU
          have hY_eq : ∀ x₁ ∈ b₁ ⁻¹ᵁ U.1, (x₁ ∈ (Y₁ : Set X₁) ↔ b₁ x₁ ∈ (Y₀ : Set X)) := fun x₁ hx₁U ↦ by
            refine ⟨fun hx₁ ↦ (Y₀.isClosed.preimage b₁.continuous).closure_subset_iff.mpr (by rintro _ ⟨a₁, -, rfl⟩; exact a₁.property.2.2) hx₁, fun hx₀ ↦ ?_⟩
            change x₁ ∈ closure _; rw [mem_closure_iff]; intro O hO hx₁O
            let O₁ : X₁.Opens := ⟨O ∩ (b₁ ⁻¹ᵁ U.1 : Set X₁), hO.inter (b₁ ⁻¹ᵁ U.1).isOpen⟩; let V₀ : Set U.1.toScheme := inv (b₁ ∣_ U.1) ⁻¹' ((b₁ ⁻¹ᵁ U.1).ι ⁻¹' (O₁ : Set X₁)); let V : Set X := U.1.ι '' V₀
            have hV_open : IsOpen V := U.1.isOpen.isOpenMap_subtypeVal _ ((O₁.isOpen.preimage (b₁ ⁻¹ᵁ U.1).ι.continuous).preimage (inv (b₁ ∣_ U.1)).continuous)
            have hbx₁_mem : b₁ x₁ ∈ V := by
              let y₁ : (b₁ ⁻¹ᵁ U.1).toScheme := ⟨x₁, hx₁U⟩; let y₀ : U.1.toScheme := ⟨b₁ x₁, hx₁U⟩; refine ⟨y₀, ?_, rfl⟩
              have hpt : (b₁ ∣_ U.1) y₁ = y₀ := U.1.ι.isOpenEmbedding.isEmbedding.injective <| by rw [← Scheme.Hom.comp_apply (b₁ ∣_ U.1) U.1.ι y₁, morphismRestrict_ι, Scheme.Hom.comp_apply]; rfl
              change (b₁ ⁻¹ᵁ U.1).ι (inv (b₁ ∣_ U.1) y₀) ∈ O₁; rw [← hpt, ← Scheme.Hom.comp_apply (b₁ ∣_ U.1) (inv (b₁ ∣_ U.1)) y₁, IsIso.hom_inv_id]; exact ⟨hx₁O, hx₁U⟩
            obtain ⟨_, ⟨u₀, hu₀V₀, rfl⟩, ⟨a_sub, -, ha_pt⟩⟩ := mem_closure_iff.mp hx₀ V hV_open hbx₁_mem
            let a := a_sub.val; have haEmax := a_sub.property; have ha_pt' : a.val (closedPoint R) = U.1.ι u₀ := ha_pt; have haU : a.val (closedPoint R) ∈ U.1 := ha_pt' ▸ u₀.2; let a₁ := lift₁ ⟨a, haEmax.1⟩
            have ha₁b_pt : b₁ (a₁.val (closedPoint R)) = a.val (closedPoint R) := (Scheme.Hom.comp_apply a₁.val b₁ (closedPoint R)).symm.trans (congrArg (· (closedPoint R)) (hlift₁_b ⟨a, haEmax.1⟩))
            have ha₁_pos : a₁ ∈ E₁_pos := ⟨⟨⟨a, haEmax.1⟩, rfl⟩, by rw [hlift₁_out ⟨a, haEmax.1⟩ (fun hc ↦ hc.2 haU), haEmax.2]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero he_pos), ha₁b_pt.symm ▸ subset_closure ⟨⟨a, haEmax⟩, Set.mem_univ _, rfl⟩⟩
            let z₁ : (b₁ ⁻¹ᵁ U.1).toScheme := ⟨a₁.val (closedPoint R), show b₁ (a₁.val (closedPoint R)) ∈ U.1 from ha₁b_pt.symm ▸ haU⟩
            have hfz₁ : (b₁ ∣_ U.1) z₁ = u₀ := U.1.ι.isOpenEmbedding.isEmbedding.injective <| by rw [← Scheme.Hom.comp_apply (b₁ ∣_ U.1) U.1.ι z₁, morphismRestrict_ι, Scheme.Hom.comp_apply]; exact ha₁b_pt.trans ha_pt'
            have heq_pt : z₁ = inv (b₁ ∣_ U.1) u₀ := by rw [← hfz₁, ← Scheme.Hom.comp_apply (b₁ ∣_ U.1) (inv (b₁ ∣_ U.1)) z₁, IsIso.hom_inv_id]; rfl
            have hz₁_mem : (b₁ ⁻¹ᵁ U.1).ι z₁ ∈ (O₁ : Set X₁) := heq_pt ▸ hu₀V₀; exact ⟨a₁.val (closedPoint R), hz₁_mem.1, ⟨a₁, ha₁_pos⟩, Set.mem_univ _, rfl⟩
          have hE_lift : ∀ a ∈ E_max, a.val (closedPoint R) ∈ U.1 → ∃ a₁ ∈ E₁_pos, a₁.val ≫ b₁ = a.val := fun a haE haU ↦ by
            let a₁ := lift₁ ⟨a, haE.1⟩; have ha₁b_pt : b₁ (a₁.val (closedPoint R)) = a.val (closedPoint R) := (Scheme.Hom.comp_apply a₁.val b₁ (closedPoint R)).symm.trans (congrArg (· (closedPoint R)) (hlift₁_b ⟨a, haE.1⟩))
            exact ⟨a₁, ⟨⟨⟨a, haE.1⟩, rfl⟩, by rw [hlift₁_out ⟨a, haE.1⟩ (fun hc ↦ hc.2 haU), haE.2]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero he_pos), ha₁b_pt.symm ▸ subset_closure ⟨⟨a, haE⟩, Set.mem_univ _, rfl⟩⟩, hlift₁_b ⟨a, haE.1⟩⟩
          obtain ⟨hU₁, hU₁_good⟩ := good_open_transfer b₁ hb₁ d U Y₀ Y₁ hY_eq E_max E₁_pos hE_lift hU_good
          obtain ⟨X₂, instOver₂, instFlat₂, instLFT₂, b₂, hb₂, hProp₂, hIso₂, hLift₂⟩ := exists_flat_blowup_defect_lt (K := K) d Y₁ hY₁s ⟨b₁ ⁻¹ᵁ U.1, hU₁⟩ E₁_pos (fun _ hx ↦ subset_closure ⟨⟨_, hx⟩, Set.mem_univ _, rfl⟩) hU₁_good
          have hQC₂ : QuasiCompact (X₂ ↘ Spec (.of R)) := by rw [← hb₂]; exact inferInstance
          have hSm₂ : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X₂ ↘ Spec (.of R))).hom := smoothOfRelativeDimension_of_overIso (genericFiberIsoOfIsIsoRestrict b₂ hb₂ Y₁.compl (range_genericFiberι_subset_compl (K := K) (X₁ ↘ Spec (.of R)) Y₁ hY₁s)).1 d
          have hAll₂ : ∀ a : E, ∃ a₂ : { a₂ : Spec (.of R) ⟶ X₂ // a₂ ≫ (X₂ ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) },
              a₂.val ≫ b₂ ≫ b₁ = a.val.val ∧ neronDefect R X₂ d a₂.val ≤ ((e - 1 : ℕ) : ℕ∞) ∧ (0 < neronDefect R X₂ d a₂.val → (b₂ ≫ b₁) (a₂.val (closedPoint R)) ∈ Y) := fun a ↦ by
            let a₁ := lift₁ a
            have ha₁_le : neronDefect R X₁ d a₁.val ≤ (e : ℕ∞) :=
              if ha_out : a.val.val (closedPoint R) ∈ Y_comp then (hlift₁_in a ha_out) ▸ zero_le else (hlift₁_out a ha_out) ▸ hEle a.val a.property
            have ha₁b_pt : b₁ (a₁.val (closedPoint R)) = a.val.val (closedPoint R) := (Scheme.Hom.comp_apply a₁.val b₁ (closedPoint R)).symm.trans (congrArg (· (closedPoint R)) (hlift₁_b a))
            have to_pred : ∀ {x : ℕ∞}, x < (e : ℕ∞) → x ≤ ((e - 1 : ℕ) : ℕ∞) := fun hlt ↦ by obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top; rw [← hn] at hlt ⊢; exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.cast_lt.mp hlt))
            by_cases ha₁_pos : a₁ ∈ E₁_pos
            · have ha₁U₁ : a₁.val (closedPoint R) ∈ b₁ ⁻¹ᵁ U.1 := show b₁ (a₁.val (closedPoint R)) ∈ U.1 from ha₁b_pt.symm ▸ by by_contra hnu; exact ha₁_pos.2.1.ne' (hlift₁_in a ⟨hY₀_le (ha₁b_pt ▸ ha₁_pos.2.2), hnu⟩)
              obtain ⟨a₂, ha₂b, ha₂_base, ha₂_lt⟩ := hLift₂ a₁ ha₁_pos ha₁U₁ ha₁_pos.2.1 (ne_top_of_le_ne_top (WithTop.coe_ne_top) ha₁_le)
              refine ⟨⟨a₂, ha₂_base⟩, by rw [← Category.assoc, ha₂b, hlift₁_b a], to_pred (lt_of_lt_of_le ha₂_lt ha₁_le), fun _ ↦ ?_⟩
              rw [Scheme.Hom.comp_apply b₂ b₁, show b₂ (a₂ (closedPoint R)) = a₁.val (closedPoint R) from (Scheme.Hom.comp_apply a₂ b₂ (closedPoint R)).symm.trans (congrArg (· (closedPoint R)) ha₂b)]; exact hY₀_le ha₁_pos.2.2
            · have ha₁_compl : a₁.val (closedPoint R) ∈ Y₁.compl := fun ha₁Y₁ ↦ by
                by_cases hpos₁ : 0 < neronDefect R X₁ d a₁.val
                · exact ha₁_pos ⟨⟨a, rfl⟩, hpos₁, ((Y₀.isClosed.preimage b₁.continuous).closure_subset_iff.mpr (by rintro _ ⟨x, -, rfl⟩; exact x.property.2.2)) ha₁Y₁⟩
                · have hsm₁ : a₁.val (closedPoint R) ∈ (X₁ ↘ Spec (.of R)).smoothLocus := TauCeti.AlgebraicGeometry.smoothLocusOfDim_le_smoothLocus R X₁ d
                    ((neronDefect_eq_zero_iff_mem_smoothLocusOfDim d a₁.val a₁.property (mem_smoothLocusOfDim_genericPoint_of_section (K := K) d a₁.val a₁.property)).mp (le_antisymm (not_lt.mp hpos₁) zero_le))
                  exact ((X₁ ↘ Spec (.of R)).smoothLocus.isOpen.isClosed_compl.closure_subset_iff.mpr (by rintro _ ⟨x, -, rfl⟩; exact not_mem_smoothLocus_of_neronDefect_pos (K := K) d x.val.val x.val.property x.property.2.1)) ha₁Y₁ hsm₁
              obtain ⟨a₂, ha₂b, ha₂_base, ha₂_pt, ha₂_def⟩ := exists_section_lift_of_isIso_restrict b₂ hb₂ Y₁.compl d a₁.val a₁.property ha₁_compl
              refine ⟨⟨a₂, ha₂_base⟩, by rw [← Category.assoc, ha₂b, hlift₁_b a], ?_, fun hpos₂ ↦ ?_⟩
              · rw [ha₂_def]; by_cases hpos₁ : 0 < neronDefect R X₁ d a₁.val
                · have hnotY₀ : a.val.val (closedPoint R) ∉ Y₀ := fun h ↦ ha₁_pos ⟨⟨a, rfl⟩, hpos₁, ha₁b_pt.symm ▸ h⟩
                  rw [hlift₁_out a (fun hc ↦ hpos₁.ne' (hlift₁_in a hc))]; exact to_pred (lt_of_le_of_ne (hEle a.val a.property) fun heq ↦ hnotY₀ (subset_closure ⟨⟨a.val, a.property, heq⟩, Set.mem_univ _, rfl⟩))
                · rw [le_antisymm (not_lt.mp hpos₁) zero_le]; exact zero_le
              · have hpos₁ : 0 < neronDefect R X₁ d a₁.val := ha₂_def ▸ hpos₂; rw [Scheme.Hom.comp_apply b₂ b₁, ha₂_pt, ha₁b_pt]; exact hEY a.val a.property ((hlift₁_out a (fun hc ↦ hpos₁.ne' (hlift₁_in a hc))) ▸ hpos₁)
          choose lift₂ hlift₂_b hlift₂_le hlift₂_Y using hAll₂; let Y₂ : Closeds X₂ := ⟨(b₂ ≫ b₁) ⁻¹' (Y : Set X), Y.isClosed.preimage (b₂ ≫ b₁).continuous⟩
          have hY₂s : ∀ x ∈ Y₂, (X₂ ↘ Spec (.of R)) x = closedPoint R := fun x hx ↦ by have h1 : (X₂ ↘ Spec (.of R)) x = (X ↘ Spec (.of R)) ((b₂ ≫ b₁) x) := (by rw [← hb₂, ← hb₁, ← Category.assoc]; rfl); rw [h1]; exact hYs _ hx
          obtain ⟨X₃, instOver₃, instFlat₃, instLFT₃, b₃, hb₃, hProp₃, hIso₃, hLift₃⟩ := ih_e (e - 1) (Nat.sub_lt (Nat.pos_of_ne_zero he_pos) Nat.one_pos) Y₂ hY₂s (Set.range lift₂) (by rintro _ ⟨a, rfl⟩; exact hlift₂_le a) (by rintro _ ⟨a, rfl⟩ hpos₂; exact hlift₂_Y a hpos₂)
          have hY₁_sub : (Y₁ : Set X₁) ⊆ b₁ ⁻¹' (Y : Set X) := (Y.isClosed.preimage b₁.continuous).closure_subset_iff.mpr <| by rintro _ ⟨x, -, rfl⟩; exact hY₀_le x.property.2.2
          have : IsIso (b₁ ∣_ Y.compl) := isIso_morphismRestrict_of_le (W := Y_comp.compl) b₁ fun x hx (hYc : x ∈ Y_comp) ↦ hx hYc.1
          have : IsIso (b₂ ∣_ (b₁ ⁻¹ᵁ Y.compl)) := isIso_morphismRestrict_of_le (W := Y₁.compl) b₂ fun x hx (hY₁ : x ∈ Y₁) ↦ hx (hY₁_sub hY₁)
          have : IsIso ((b₂ ≫ b₁) ∣_ Y.compl) := isIso_morphismRestrict_comp b₂ b₁ Y.compl; have : IsIso (b₃ ∣_ ((b₂ ≫ b₁) ⁻¹ᵁ Y.compl)) := hIso₃
          refine ⟨X₃, instOver₃, instFlat₃, instLFT₃, b₃ ≫ b₂ ≫ b₁, by rw [Category.assoc b₃, Category.assoc b₂, hb₁, hb₂, hb₃], inferInstance, isIso_morphismRestrict_comp b₃ (b₂ ≫ b₁) Y.compl, fun a haE ↦ ?_⟩
          obtain ⟨a₃, ha₃b, ha₃_base, ha₃_def⟩ := hLift₃ (lift₂ ⟨a, haE⟩) ⟨⟨a, haE⟩, rfl⟩; exact ⟨a₃, by rw [← Category.assoc, ha₃b, hlift₂_b ⟨a, haE⟩], ha₃_base, ha₃_def⟩
        · have hEle' : ∀ a ∈ E, neronDefect R X d a.val ≤ ((e - 1 : ℕ) : ℕ∞) := fun a haE ↦ by
            have hlt : neronDefect R X d a.val < (e : ℕ∞) := lt_of_le_of_ne (hEle a haE) fun heq ↦ hE_max ⟨a, haE, heq⟩; obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top; rw [← hn] at hlt ⊢; exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.cast_lt.mp hlt))
          exact ih_e (e - 1) (Nat.sub_lt (Nat.pos_of_ne_zero he_pos) Nat.one_pos) Y hYs E hEle' hEY

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Global Smoothening Theorem (BLR §3.4, Theorem 2):** Given a flat, locally of finite type,
quasi-compact `R`-scheme `X` over a discrete valuation ring `R` whose generic fibre is smooth of
relative dimension `d`, and any set `E` of `R`-sections of `X`, there exists a proper modification
`b : X' ⟶ X` (with `X'` flat, locally of finite type, and quasi-compact over `R`) that is an
isomorphism over `(X ↘ Spec R).smoothLocus` and on generic fibres, such that every `a ∈ E` lifts
to an `R`-section `a' : Spec R ⟶ X'` landing in `smoothLocusOfDim R X' d`. -/
theorem exists_smoothening
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
    (d : ℕ) [SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom] (E : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }) :
    ∃ (X' : Scheme.{u}) (_ : X'.Over (Spec (.of R))) (_ : Flat (X' ↘ Spec (.of R))) (_ : LocallyOfFiniteType (X' ↘ Spec (.of R))) (_ : QuasiCompact (X' ↘ Spec (.of R))) (b : X' ⟶ X),
      b ≫ (X ↘ Spec (.of R)) = (X' ↘ Spec (.of R)) ∧ IsProper b ∧ IsIso (b ∣_ (X ↘ Spec (.of R)).smoothLocus) ∧
      (∃ b_K : TauCeti.genericFiber R K (X' ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (X ↘ Spec (.of R)), b_K.hom.left ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) = TauCeti.genericFiberι R K (X' ↘ Spec (.of R)) ≫ b) ∧
      ∀ a ∈ E, ∃ a' : Spec (.of R) ⟶ X', a' ≫ b = a.val ∧ a' ≫ (X' ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) ∧ neronDefect R X' d a' = 0 ∧ Set.range a' ⊆ (TauCeti.AlgebraicGeometry.smoothLocusOfDim R X' d : Set X') := by
  obtain ⟨c, hc⟩ := exists_forall_neronDefect_le (R := R) (K := K) (X := X) d
  let Y : Closeds X := ⟨((X ↘ Spec (.of R)).smoothLocus : Set X)ᶜ ∩ { x : X | (X ↘ Spec (.of R)) x = closedPoint R }, (X ↘ Spec (.of R)).smoothLocus.isOpen.isClosed_compl.inter (isClosed_specialFiber_set _)⟩
  have hYs : ∀ x ∈ Y, (X ↘ Spec (.of R)) x = closedPoint R := fun _ hx ↦ hx.2
  have hEY : ∀ a ∈ E, 0 < neronDefect R X d a.val → a.val (closedPoint R) ∈ Y := fun a _ hpos ↦ ⟨not_mem_smoothLocus_of_neronDefect_pos (K := K) d a.val a.property hpos, (Scheme.Hom.comp_apply a.val (X ↘ Spec (.of R)) (closedPoint R)).symm.trans (congrArg (· (closedPoint R)) a.property)⟩
  obtain ⟨X', instOver', instFlat', instLFT', b, hb, hProp, hIso, hLift⟩ := exists_smoothening_aux (R := R) (K := K) d c Y hYs E (fun a _ ↦ hc a.val a.property) hEY
  have hQC' : QuasiCompact (X' ↘ Spec (.of R)) := by rw [← hb]; exact inferInstance
  have hIso_sm : IsIso (b ∣_ (X ↘ Spec (.of R)).smoothLocus) := isIso_morphismRestrict_of_le (W := Y.compl) b fun _ hx ⟨hnsm, _⟩ ↦ hnsm hx
  let bK := genericFiberIsoOfIsIsoRestrict (K := K) b hb Y.compl (range_genericFiberι_subset_compl _ Y hYs); have hSm' : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).hom := smoothOfRelativeDimension_of_overIso bK.1 d
  refine ⟨X', instOver', instFlat', instLFT', hQC', b, hb, hProp, hIso_sm, ⟨bK.1, bK.2⟩, fun a haE ↦ ?_⟩; obtain ⟨a', ha'b, ha'_base, ha'_def⟩ := hLift a haE
  have hs_mem := (neronDefect_eq_zero_iff_mem_smoothLocusOfDim d a' ha'_base (mem_smoothLocusOfDim_genericPoint_of_section (K := K) d a' ha'_base)).mp ha'_def
  refine ⟨a', ha'b, ha'_base, ha'_def, ?_⟩; rintro _ ⟨z, rfl⟩; exact ((IsLocalRing.specializes_closedPoint z).map a'.continuous).mem_open (TauCeti.AlgebraicGeometry.smoothLocusOfDim R X' d).isOpen hs_mem

/-- **Smooth-model form of BLR §3.4 Theorem 2:** extracts the smooth `d`-dimensional open
`W = smoothLocusOfDim R X' d` of `X'`, giving a smooth `R`-scheme `W` of relative dimension `d`
with `g : W ⟶ X` an isomorphism on generic fibres to which every `a ∈ E` lifts. -/
theorem exists_smoothening_smooth_model
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [Flat (X ↘ Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))]
    (d : ℕ) [SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom] (E : Set { a : Spec (.of R) ⟶ X // a ≫ (X ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) }) :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of R))) (_ : SmoothOfRelativeDimension d (W ↘ Spec (.of R))) (_ : QuasiCompact (W ↘ Spec (.of R))) (g : W ⟶ X),
      g ≫ (X ↘ Spec (.of R)) = (W ↘ Spec (.of R)) ∧
      (∃ g_K : TauCeti.genericFiber R K (W ↘ Spec (.of R)) ≅ TauCeti.genericFiber R K (X ↘ Spec (.of R)), g_K.hom.left ≫ TauCeti.genericFiberι R K (X ↘ Spec (.of R)) = TauCeti.genericFiberι R K (W ↘ Spec (.of R)) ≫ g) ∧
      ∀ a ∈ E, ∃ aW : Spec (.of R) ⟶ W, aW ≫ g = a.val ∧ aW ≫ (W ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) := by
  obtain ⟨X', instOver', instFlat', instLFT', hQC', b, hb, -, -, ⟨bK, hbK⟩, hLift⟩ := exists_smoothening (R := R) (K := K) d E
  have hSm' : SmoothOfRelativeDimension d (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).hom := smoothOfRelativeDimension_of_overIso bK d; let W_op := TauCeti.AlgebraicGeometry.smoothLocusOfDim R X' d
  have hKW : Set.range (TauCeti.genericFiberι R K (X' ↘ Spec (.of R))) ⊆ (W_op : Set X') := by
    rintro _ ⟨z, rfl⟩; let gK' := TauCeti.genericFiberι R K (X' ↘ Spec (.of R)); let : (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left.Over (Spec (.of R)) := ⟨gK' ≫ (X' ↘ Spec (.of R))⟩
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R K))) := TauCeti.isOpenImmersion_Spec_map_fractionRing R K
    have : SmoothOfRelativeDimension d ((TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left ↘ Spec (.of R)) := by change SmoothOfRelativeDimension d (gK' ≫ (X' ↘ Spec (.of R))); rw [TauCeti.genericFiberι_toBase]; exact inferInstanceAs (SmoothOfRelativeDimension (d + 0) _)
    have : Smooth ((TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d _; have : gK'.IsOver (Spec (.of R)) := ⟨rfl⟩; have : IsOpenImmersion gK' := TauCeti.isOpenImmersion_genericFiberι R K _
    have hz : z ∈ TauCeti.AlgebraicGeometry.smoothLocusOfDim R (TauCeti.genericFiber R K (X' ↘ Spec (.of R))).left d := by rw [TauCeti.AlgebraicGeometry.smoothLocusOfDim_eq_top]; trivial
    rwa [← TauCeti.AlgebraicGeometry.preimage_smoothLocusOfDim_eq R X' gK' d] at hz
  have : IsIso (W_op.ι ∣_ W_op) := by
    have : IsOpenImmersion (W_op.ι ∣_ W_op) := inferInstance
    have hrange : Set.range (𝟙 W_op.toScheme) ⊆ Set.range (W_op.ι ∣_ W_op) := by
      rintro _ ⟨y, rfl⟩; let y' : (W_op.ι ⁻¹ᵁ W_op).toScheme := ⟨y, by simp⟩; refine ⟨y', W_op.ι.isOpenEmbedding.isEmbedding.injective ?_⟩
      change W_op.ι ((W_op.ι ∣_ W_op) y') = W_op.ι y; rw [← Scheme.Hom.comp_apply (W_op.ι ∣_ W_op) W_op.ι y', morphismRestrict_ι, Scheme.Hom.comp_apply]; rfl
    let invW := IsOpenImmersion.lift (W_op.ι ∣_ W_op) (𝟙 W_op.toScheme) hrange; have hinvW : invW ≫ (W_op.ι ∣_ W_op) = 𝟙 W_op.toScheme := IsOpenImmersion.lift_fac _ _ _
    exact ⟨⟨invW, by rw [← cancel_mono (W_op.ι ∣_ W_op), Category.assoc, hinvW, Category.comp_id, Category.id_comp], hinvW⟩⟩
  let ιK := genericFiberIsoOfIsIsoRestrict (K := K) W_op.ι rfl W_op hKW; have : IsNoetherian (Spec (.of R)) := inferInstance
  have : IsNoetherian X' := { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (X' ↘ Spec (.of R)), toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (X' ↘ Spec (.of R)) }
  have : NoetherianSpace X' := AlgebraicGeometry.IsNoetherian.noetherianSpace; have : QuasiCompact (W_op.toScheme ↘ Spec (.of R)) := ⟨fun U _ _ ↦ W_op.ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩
  refine ⟨W_op.toScheme, inferInstance, inferInstance, inferInstance, W_op.ι ≫ b, by rw [Category.assoc, hb]; rfl, ⟨ιK.1 ≪≫ bK, ?_⟩, fun a haE ↦ ?_⟩
  · rw [Iso.trans_hom, Over.comp_left, Category.assoc, hbK, ← Category.assoc, ιK.2, Category.assoc]
  · obtain ⟨a', ha'b, ha'_base, -, ha'_sub⟩ := hLift a haE; let aW := IsOpenImmersion.lift W_op.ι a' (by rwa [Scheme.Opens.range_ι]); have haW : aW ≫ W_op.ι = a' := IsOpenImmersion.lift_fac _ _ _
    exact ⟨aW, by rw [← Category.assoc, haW, ha'b], by change aW ≫ W_op.ι ≫ (X' ↘ Spec (.of R)) = _; rw [← Category.assoc, haW, ha'_base]⟩

end MainTheorem
end Lib.AlgebraicGeometry.Neron.Existence
