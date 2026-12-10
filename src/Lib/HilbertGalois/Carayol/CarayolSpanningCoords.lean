module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolTorusModel
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.Shimura.ArcExtension
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Concrete `P5b-2`: Rigidity (`CarayolHasSpanningCoords`) Along a Valuative Arc

PEL-free Carayol analogue of `UniversalFamily.lean:249-595`:
* `carayol_mem_map_span_of_periodic`: any section of `[c]^* N` periodic along `z ↦ expMap (z / c)`
  comes from a `ℂ`-linear combination of coordinates of `N`,
* `carayol_span_coordSection_eq_top_of_isPullbackAlong`: Serre's theorem for `[c]^* N ≅ N^{c^2}` plus
  averaging over the `c`-torsion implies the coordinates of `N` span `H⁰` over any local base `B`,
* `carayol_arc_hasSpanningCoords`: establishes `CarayolHasSpanningCoords` at the closed point of a
  valuative arc modelled on a complex torus.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Helpers

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}

section Periodic
variable {O : Type} [CommRing O] [New.ValuativeArc O]
  {y : CarayolThetaObject X (Spec (CommRingCat.of O))} (a : CarayolTorusModel (X := X) y)

omit [NumberField.IsTotallyReal F] in
private lemma atGeneric_comp_nsmul {c : ℕ} (hc0 : c ≠ 0)
    (v : carayolTangentSpace F → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z)) (z : carayolTangentSpace F) :
    New.atGeneric v z ≫ (c • 𝟙 y.groupScheme).left = New.atGeneric a.uniformisation.expMap z := by
  have hv : c • v z = a.uniformisation.expMap z := by
    simp [hv_eq, ← Nat.cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
  simp [New.atGeneric, ← hv, ← Over.comp_left, New.comp_nsmul]

omit [NumberField.IsTotallyReal F] in
private lemma exists_mem_thetaSpace_of_periodic {c : ℕ} (hc0 : c ≠ 0)
    (v : carayolTangentSpace F → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (hper : ∀ l ∈ a.uniformisation.lattice, ∀ (z : carayolTangentSpace F) (i : H),
      ω.1 i (CommRingCat.of ℂ) (New.atGeneric v (z + l)) =
        ω.1 i (CommRingCat.of ℂ) (New.atGeneric v z)) :
    ∃ f ∈ a.B.thetaSpace (L := a.uniformisation.lattice) a.χ,
      ∀ (i : H) (z : carayolTangentSpace F), a.θ z i ≠ 0 →
        ω.val i (CommRingCat.of ℂ) (New.atGeneric v z) = f z / a.θ z i := by
  have hθv := a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun _ h ↦ h
  have hv_hol (z : carayolTangentSpace F) : New.HolomorphicAt (New.atGeneric v) z := by
    rw [funext hv_eq]; exact (a.uniformisation.holomorphicAt _).comp (by fun_prop)
  have hω_sec : ((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).mul
      (((y.lineBundle.pull (c • 𝟙 y.groupScheme).left).pow 0).inv)).IsSection
        fun q : H × (Fin 0 → H) ↦ ω.val q.fst := by
    simpa [New.LineBundle.IsSection, New.LineBundle.pow, inf_of_le_left] using ω.prop.left
  obtain ⟨f, hf, hωf⟩ := hθv.exists_theta_of_isSection (hθv.pow 0) hω_sec hv_hol
    fun l hl z q ↦ hper l hl z q.fst
  refine ⟨f, ⟨hf.1, fun l hl z ↦ by simpa using hf.2 l hl z⟩,
    fun i z hθ ↦ by simpa [Fin.prod_univ_zero] using hωf i Fin.elim0 z hθ one_ne_zero⟩

omit [NumberField.IsTotallyReal F] in
private lemma pullSections_eq_smul_of_theta {c : ℕ} (hc0 : c ≠ 0)
    (v : carayolTangentSpace F → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O) {f : carayolTangentSpace F → ℂ}
    (hωf : ∀ (i : H) (z : carayolTangentSpace F), a.θ z i ≠ 0 →
      ω.val i (CommRingCat.of ℂ) (New.atGeneric v z) = f z / a.θ z i)
    (w : y.lineBundle.H0 O) (β : O)
    (hw : ∀ (i : H) (z : carayolTangentSpace F), a.θ z i ≠ 0 →
      w.val i (CommRingCat.of ℂ) (New.atGeneric a.uniformisation.expMap z) =
        algebraMap O ℂ β * f z / a.θ z i) :
    (New.Variety.pullSections (f := (c • 𝟙 y.groupScheme).left) (RingHom.id O) (by simp) rfl) w =
      β • ω := by
  have hθv := a.hasThetaCoords.pull 1 (fun z ↦ (atGeneric_comp_nsmul a hc0 v hv_eq z).symm) fun _ h ↦ h
  have hv_surj : Function.Surjective v := by
    rw [funext hv_eq]; exact a.uniformisation.surjective.comp (MulAction.surjective₀ (by simpa using hc0))
  have h_dense := New.Variety.isSeparatingFamily_atGeneric_of_surjective hv_surj
  refine New.Variety.H0_ext fun {i} h_reg h_reg' ↦ h_dense.pointFn_ext h_reg h_reg' fun z hz_lands ↦ ?_
  have hθ_ne : a.θ z i ≠ 0 := ((hθv.hasFieldCoords z i).left.mp hz_lands).ne_zero
  calc (New.Variety.pullSections (f := (c • 𝟙 y.groupScheme).left) (RingHom.id O) (by simp) rfl w).val
          i (.of ℂ) (New.atGeneric v z)
      = w.val i (CommRingCat.of ℂ) (New.atGeneric a.uniformisation.expMap z) := by
        simp [atGeneric_comp_nsmul a hc0 v hv_eq]
    _ = algebraMap O ℂ β * (f z / a.θ z i) := by rw [hw i z hθ_ne, mul_div_assoc]
    _ = algebraMap O ℂ β * ω.val i (CommRingCat.of ℂ) (New.atGeneric v z) := by rw [hωf i z hθ_ne]
    _ = (β • ω).val i (CommRingCat.of ℂ) (New.atGeneric v z) := by
        simp [New.Variety.H0_smul, New.atGeneric, New.ValuativeArc.genericPt_eq]

end Periodic

end Helpers

/-- Any global section `ω` of `[c]^* N` on a `CarayolTorusModel` over `O` (`c ≠ 0`) whose values
along `z ↦ expMap (z / c)` are `L`-periodic lies in the image of `span O (range coordSection)` under
pullback along `c • 𝟙`. -/
theorem carayol_mem_map_span_of_periodic {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {O : Type} [CommRing O] [New.ValuativeArc O]
    {y : CarayolThetaObject X (Spec (CommRingCat.of O))}
    (a : CarayolTorusModel (X := X) y) {c : ℕ} (hc0 : c ≠ 0)
    (v : carayolTangentSpace F → (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme))
    (hv_eq : ∀ z, v z = a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
    (ω : (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O)
    (hper : ∀ l ∈ a.uniformisation.lattice, ∀ (z : carayolTangentSpace F) (i : H),
      ω.1 i (CommRingCat.of ℂ) (New.atGeneric v (z + l)) =
        ω.1 i (CommRingCat.of ℂ) (New.atGeneric v z)) :
    ω ∈ Submodule.map
      (New.Variety.pullSections (RingHom.id O) (by simp) (rfl : y.lineBundle.pull (c • 𝟙 y.groupScheme).left = _))
      (Submodule.span O (Set.range (New.Variety.coordSection (X.embeds.isLinearSystem.pull y.toFamily.left)))) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have := a.isPosRiemann
  let Λ : y.lineBundle.H0 O →ₗ[O] (y.lineBundle.pull (c • 𝟙 y.groupScheme).left).H0 O :=
    New.Variety.pullSections (RingHom.id O) (by simp) rfl
  by_contra hω
  obtain ⟨f, hf, hωf⟩ := exists_mem_thetaSpace_of_periodic a hc0 v hv_eq ω hper
  let S_sp : Submodule O (y.lineBundle.H0 O) :=
    Submodule.span O (Set.range (New.Variety.coordSection (L := y.lineBundle)
      (X.embeds.isLinearSystem.pull y.toFamily.left)))
  have h_nonunit (w : S_sp) (β : O) (h_eq : Λ w = β • ω) : ¬IsUnit β := fun hβ ↦
    hω ((Submodule.smul_mem_iff_of_isUnit _ hβ).mp ⟨w, w.prop, h_eq⟩)
  have hf0 : f ≠ 0 := fun hf_zero ↦ h_nonunit 0 1
    (pullSections_eq_smul_of_theta a hc0 v hv_eq ω hωf 0 1 (by simp [hf_zero])) isUnit_one
  obtain ⟨hn_unit, h_tors_lift⟩ := carayol_tors_lift a
  obtain ⟨γ, hγ, w, hw, h_orbit⟩ := New.Variety.exists_sections_of_translation_stable a.uniformisation
    a.hasThetaCoords (N := S_sp) hn_unit (fun b hb ↦ (h_tors_lift b hb).1)
    (fun b hb ↦ (h_tors_lift b hb).2) (fun j ↦ Submodule.subset_span ⟨j, rfl⟩)
    (f := fun _ : Unit ↦ f) (fun _ ↦ hf) () hf0
  obtain ⟨β, hβ⟩ | ⟨β, hβ⟩ : IsLocalization.IsInteger O γ ∨ IsLocalization.IsInteger O γ⁻¹ :=
    ValuationRing.isInteger_or_isInteger O γ
  · have hw_β (i : H) (z : carayolTangentSpace F) (hz : a.θ z i ≠ 0) :
        (w () : y.lineBundle.H0 O).val i (.of ℂ) (New.atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ β * f z / a.θ z i := by rw [hw () i z hz, hβ]
    have h_eq : Λ (w ()) = β • ω := pullSections_eq_smul_of_theta a hc0 v hv_eq ω hωf (w ()) β hw_β
    obtain ⟨b, -, _, i, h_ne⟩ := h_orbit _ (New.specMap (residue O) ≫ (a.uniformisation.expMap 0).left)
    refine h_ne ?_
    have hv (z : carayolTangentSpace F) : c • v z = a.uniformisation.expMap z := by
      simp [hv_eq, ← Nat.cast_smul_eq_nsmul ℂ, hc0, ← map_nsmul]
    have h_point : (New.specMap (residue O) ≫ (a.uniformisation.expMap 0).left) ≫
          (New.translation (a.uniformisation.expMap b)).left =
        (New.specMap (residue O) ≫ (v b).left) ≫ (c • 𝟙 y.groupScheme).left := by
      simp [hv, ← Over.comp_left, New.comp_add, New.comp_nsmul]
    have h_smul_zero : (β • ω).val i (CommRingCat.of (ResidueField O)) (New.specMap (residue O) ≫ (v b).left) = 0 := by
      simp [New.Variety.H0_smul, (residue_eq_zero_iff β).mpr (h_nonunit (w ()) β h_eq)]
    rw [h_point, ← h_smul_zero, ← h_eq]; simp [Λ]
  · have hw_one (i : H) (z : carayolTangentSpace F) (hz : a.θ z i ≠ 0) :
        (β • w () : y.lineBundle.H0 O).val i (.of ℂ) (New.atGeneric a.uniformisation.expMap z) =
          algebraMap O ℂ 1 * f z / a.θ z i :=
      calc _ = algebraMap O ℂ β * (γ * f z / a.θ z i) := by
            simp [← hw () i z hz, New.Variety.H0_smul, New.atGeneric, New.ValuativeArc.genericPt_eq]
        _ = algebraMap O ℂ 1 * f z / a.θ z i := by
            rw [hβ, map_one, one_mul, ← mul_div_assoc, inv_mul_cancel_left₀ hγ]
    exact h_nonunit (β • w ()) 1
      (pullSections_eq_smul_of_theta a hc0 v hv_eq ω hωf (β • w ()) 1 hw_one) isUnit_one

/-- On any local base change `x` of a `CarayolTorusModel` `y` with `HasConstFunctions`, if `c ≠ 0`
is a unit in `B` and the degree-`c^2` coordinates span, then the degree-1 coordinates span `H⁰` over `B`. -/
theorem carayol_span_coordSection_eq_top_of_isPullbackAlong {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {O : Type} [CommRing O] [New.ValuativeArc O]
    {y : CarayolThetaObject X (Spec (CommRingCat.of O))}
    (a : CarayolTorusModel (X := X) y)
    {B : Type} [CommRing B] [IsLocalRing B] {b : CommRingCat.of O ⟶ CommRingCat.of B}
    {x : CarayolThetaObject X (Spec (CommRingCat.of B))}
    (hxy : Spec.map b ≫ y = x)
    (h_cst : New.HasConstFunctions x.groupScheme.hom) {c : ℕ} (hc0 : c ≠ 0) (hc_unit : IsUnit (c : B))
    (h_span : Submodule.span B (Set.range (New.Variety.coordSection (X := x.groupScheme)
      (((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem).pull (y.pullbackMap hxy).left))) = ⊤) :
    Submodule.span B (Set.range (New.Variety.coordSection
      (X.embeds.isLinearSystem.pull x.toFamily.left))) = ⊤ := by
  have hx_bc := carayol_isGroupBaseChange_pullbackMap hxy
  have hx_lb : x.lineBundle = y.lineBundle.pull (y.pullbackMap hxy).left := carayol_lineBundle_eq_pull hxy
  let M {T : Scheme} (z : CarayolThetaObject X T) : New.LineBundle z.groupScheme.left H :=
    z.lineBundle.pull (c • 𝟙 z.groupScheme).left
  let Λ {R : Type} [CommRing R] (z : CarayolThetaObject X (Spec (CommRingCat.of R))) :
      z.lineBundle.H0 R →ₗ[R] (M z).H0 R := New.Variety.pullSections (.id R) (by simp) (refl (M z))
  let S_sp {R : Type} [CommRing R] (z : CarayolThetaObject X (Spec (CommRingCat.of R))) :
      Submodule R ((M z).H0 R) :=
    Submodule.map (Λ z) (Submodule.span R (Set.range (New.Variety.coordSection
      (X.embeds.isLinearSystem.pull z.toFamily.left : z.lineBundle.IsLinearSystem))))
  have hM_pull : M x = (M y).pull (y.pullbackMap hxy).left := by
    simp [M, hx_lb, ← New.LineBundle.pull_comp _, hx_bc.nsmul_id_comp, ← Over.comp_left]
  let Q : (M y).H0 O →ₛₗ[b.hom] (M x).H0 B :=
    New.Variety.pullSections _ (y.pullbackMap hxy).w hM_pull
  let Tors : Type := {z : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ y.groupScheme // c • z = 0}
  have h_card : Nat.card Tors = c ^ (Module.finrank ℂ (carayolTangentSpace F) * 2) :=
    a.uniformisation.card_torsion hc0
  have _ : Finite Tors := Nat.finite_of_card_ne_zero (h_card.trans_ne (pow_ne_zero _ hc0))
  let _ : Fintype Tors := Fintype.ofFinite Tors
  have h_card_fin : Fintype.card Tors = c ^ (Module.finrank ℂ (carayolTangentSpace F) * 2) :=
    Fintype.card_eq_nat_card.trans h_card
  let F_eq : Fin (Fintype.card Tors) ≃ Tors := (Fintype.equivFin Tors).symm
  have h_transl {R : Type} [CommRing R] {z : CarayolThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ z.groupScheme)) (i : Fin (Fintype.card Tors)) :
      M z = (M z).pull (New.translation (j (F_eq i).val)).left := by
    simp [M, ← New.LineBundle.pull_comp _, ← New.comp_nsmul _, (F_eq i).prop, ← Over.comp_left,
      New.comp_nsmul, ← map_nsmul]
  let trace {R : Type} [CommRing R] {z : CarayolThetaObject X (Spec (CommRingCat.of R))}
      (j : (𝟙_ _ ⟶ y.groupScheme) →+ (𝟙_ _ ⟶ z.groupScheme)) : (M z).H0 R →ₗ[R] (M z).H0 R :=
    ∑ i, New.Variety.pullSections (.id R) (by simp) (h_transl j i)
  have h_trace (s : (M y).H0 O) : trace (AddMonoidHom.id _) s ∈ S_sp y := by
    refine carayol_mem_map_span_of_periodic a hc0 (fun z ↦ a.uniformisation.expMap ((c : ℂ)⁻¹ • z))
      (fun _ ↦ rfl) _ fun l hl z i ↦ ?_
    have hl_tors : c • a.uniformisation.expMap ((c : ℂ)⁻¹ • l) = 0 := by
      simpa [← Nat.cast_smul_eq_nsmul ℂ, hc0, a.uniformisation.eq_zero_iff, ← map_nsmul] using hl
    let shift : Equiv.Perm Tors := (Equiv.addLeft (a.uniformisation.expMap ((c : ℂ)⁻¹ • l))).subtypeEquiv
      (by simp [smul_add, hl_tors])
    dsimp only [trace]
    simp only [LinearMap.coe_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
      New.Variety.pullSections_apply_coe]
    refine Fintype.sum_equiv (F_eq.symm.permCongr shift) _ _ fun j ↦ ?_
    have h_sh : (shift (F_eq j)).1 = a.uniformisation.expMap ((c : ℂ)⁻¹ • l) + (F_eq j).1 := rfl
    simp [New.atGeneric, h_sh, add_assoc, New.comp_add, ← Over.comp_left]
  have hQS : S_sp y ≤ Submodule.comap Q (S_sp x) := by
    refine (Submodule.map_span_le ..).mpr (Set.forall_mem_range.mpr fun j ↦
      ⟨New.Variety.coordSection (X.embeds.isLinearSystem.pull x.toFamily.left : x.lineBundle.IsLinearSystem) j,
        Submodule.subset_span ⟨j, rfl⟩, ?_⟩)
    ext; simp [Λ, Q, hx_bc.nsmul_id_comp, New.Variety.coordSection, hx_lb]
  have h_comm (s : (M y).H0 O) : trace hx_bc.pullSection (Q s) = Q (trace (AddMonoidHom.id _) s) := by
    ext; simp [Q, trace, hx_bc.translation_comp]
  have h_apply (s : (M x).H0 B) : trace hx_bc.pullSection s ∈ S_sp x := by
    have h_class : (M y).picClass = (y.lineBundle.pow (c ^ 2)).picClass.pull (Over.Hom.left (𝟙 y.groupScheme)) := by
      rw [Over.id_left, New.Pic.pull_id, New.LineBundle.picClass_pow,
        ← New.Variety.pull_nsmul_eq_sq_smul (carayol_hasClassLaws y).1 c, New.Pic.pull_picClass]
    obtain ⟨Φ, hΦ⟩ := New.Variety.exists_isSectionLift (𝟙 y.groupScheme) h_class
    have hQΦ : New.Variety.IsSectionLift (M x) (y.lineBundle.pow (c ^ 2))
        ((y.pullbackMap hxy).left ≫ Over.Hom.left (𝟙 y.groupScheme)) (Q ∘ Φ) :=
      (New.Variety.isSectionLift_pullSections _ (y.pullbackMap hxy).w hM_pull).comp hΦ
    have h_cls_x : ((y.lineBundle.pow (c ^ 2)).pull (y.pullbackMap hxy).left).picClass =
        (M x).picClass.pull (Over.Hom.left (𝟙 x.groupScheme)) := by
      rw [Over.id_left, New.Pic.pull_id, ← New.Pic.pull_picClass, hQΦ.picClass_eq,
        Over.id_left, Category.comp_id]
    obtain ⟨Θ, hΘ⟩ := New.Variety.exists_isSectionLift (𝟙 x.groupScheme)
      (N := (y.lineBundle.pow (c ^ 2)).pull (y.pullbackMap hxy).left) (L := M x) h_cls_x
    obtain ⟨u, hu⟩ := (New.Variety.isSectionLift_pullSections (L := y.lineBundle.pow (c ^ 2))
      (φ := b.hom) (y.pullbackMap hxy).w rfl).exists_eq_smul h_cst (hΘ.comp hQΦ)
    have h_coord_mem (j : Fin (c ^ 2) → H) :
        New.Variety.coordSection (X := x.groupScheme)
          ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull (y.pullbackMap hxy).left) j ∈
          Submodule.map Θ (Submodule.comap (trace hx_bc.pullSection) (S_sp x)) := by
      have h_cs : New.Variety.coordSection (X := x.groupScheme)
          ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull (y.pullbackMap hxy).left) j =
          u • Θ (Q (Φ (New.Variety.coordSection (a.hasThetaCoords.pow (c ^ 2)).isLinearSystem j))) := by
        rw [← New.Variety.pullSections_coordSection (φ := b.hom) (hf := (y.pullbackMap hxy).w) (e := rfl), hu]
        rfl
      rw [h_cs]
      exact Submodule.smul_mem _ _ ⟨Q (Φ (New.Variety.coordSection _ j)),
        by rw [SetLike.mem_coe, Submodule.mem_comap, h_comm]; exact hQS (h_trace _), rfl⟩
    obtain ⟨t, ht, h_eq⟩ : Θ s ∈ Submodule.map Θ (Submodule.comap (trace hx_bc.pullSection) (S_sp x)) :=
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr h_coord_mem)) (Submodule.eq_top_iff'.mp h_span (Θ s))
    rwa [← hΘ.injective h_eq]
  refine Submodule.eq_top_iff'.mpr fun σ ↦ ?_
  let σ' : x.lineBundle.H0 B := σ
  obtain ⟨w, hw, hws⟩ := h_apply (Λ x σ')
  have h_isog : New.IsIsogeny (c • 𝟙 x.groupScheme) :=
    mod_cast carayol_isIsogeny_smul_id x (a := (c : 𝓞 (cmCompositum F d))) (Nat.cast_ne_zero.mpr hc0)
  have hΛ_lift : New.Variety.IsSectionLift (M x) x.lineBundle (c • 𝟙 x.groupScheme).left (Λ x) :=
    New.Variety.isSectionLift_pullSections ..
  have hwσ : w = (c : B) ^ (Module.finrank ℂ (carayolTangentSpace F) * 2) • σ' := by
    refine hΛ_lift.injective (hws.trans ?_); ext
    simp [trace, Λ, ← New.comp_nsmul _, (F_eq _).prop, h_card_fin, ← Over.comp_left,
      New.comp_nsmul, ← map_nsmul, New.Variety.H0_smul]
  change σ' ∈ Submodule.span B (Set.range (New.Variety.coordSection
    (X.embeds.isLinearSystem.pull x.toFamily.left : x.lineBundle.IsLinearSystem)))
  rwa [hwσ, SetLike.mem_coe, Submodule.smul_mem_iff_of_isUnit _ (hc_unit.pow _)] at hw

/-- `CarayolHasSpanningCoords` at the closed point of a valuative arc modelled on a complex torus. -/
theorem carayol_arc_hasSpanningCoords {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} (hr3 : 3 ≤ r)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    {v : Valuation ℂ NNReal} {α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left}
    {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} (hα : New.specMap v.valuationSubring.subtype ≫ α = ηn)
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    {B : New.ThetaTori.LatticeForm L}
    {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d))
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) (eT : CarayolDualTorsion B ≃+ H)
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Lg.comap eT.toAddMonoidHom ↔
      ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Lg.comap eT.toAddMonoidHom → B.riemannPhase x y = 1)
    {θ₀ : carayolTangentSpace F → ℂ}
    (hθ₀ : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B (Lg.comap eT.toAddMonoidHom))
      (carayolRescaledAction hact hodd).multiplier ∧ θ₀ ≠ 0)
    (e_η : carayolTangentSpace F →+ (Over.mk ηn ⟶ X.total))
    (he_ker : ∀ u, e_η u = 0 ↔ u ∈ L)
    (he_fib : New.IsSeparatingFamily fun u : carayolTangentSpace F ↦ (lift (e_η u) (𝟙 (Over.mk ηn))).left)
    (he_coords : ∀ u, X.lineBundle.IsHomogeneousCoords (e_η u).left fun t : H ↦
      carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ (eT.symm t) u) :
    CarayolHasSpanningCoords (X := X) (New.specMap (residue v.valuationSubring) ≫ α) := by
  let _ := τ₀; let _ := hr3
  obtain ⟨m⟩ := exists_carayolTorusModel_of_isSeparatingFamily X hact hodd eT hΛ hθ₀ e_η he_ker he_fib he_coords
  have hα_gen : New.ValuativeArc.genericPt (O := v.valuationSubring) ≫ α = ηn := by
    rw [New.ValuativeArc.genericPt_eq]; exact hα
  obtain ⟨a⟩ := exists_carayolTorusModel_of_isPullbackAlong hα_gen m
  let y_arc : CarayolThetaObject X (Spec (CommRingCat.of v.valuationSubring)) := α
  let x₀ : CarayolThetaObject X (Spec (CommRingCat.of (ResidueField v.valuationSubring))) :=
    New.specMap (residue v.valuationSubring) ≫ y_arc
  intro B' _ _ _ φ
  let x : CarayolThetaObject X (Spec (CommRingCat.of B')) := New.specMap φ ≫ x₀
  have hx₀ : New.specMap φ ≫ x₀ = x := rfl
  let b : CommRingCat.of v.valuationSubring ⟶ CommRingCat.of B' :=
    CommRingCat.ofHom (φ.comp (residue v.valuationSubring))
  have hx : Spec.map b ≫ y_arc = x := by
    change Spec.map (CommRingCat.ofHom (residue v.valuationSubring) ≫ CommRingCat.ofHom φ) ≫ α = x
    rw [Spec.map_comp_assoc]
  have h_cst : New.HasConstFunctions x.groupScheme.hom :=
    New.Variety.hasConstFunctions_of_isPullback (Over.w (AddMonObj.zero (X := x₀.groupScheme)))
      (carayol_isGroupBaseChange_pullbackMap hx₀).isPullback
  obtain ⟨m_serre, h_serre⟩ := (New.Variety.eventually_span_coordSection x.groupScheme
    (X.embeds.of_isPullback x₀.isGroupBaseChange.isPullback)
    (carayol_isGroupBaseChange_pullbackMap hx₀).isPullback).exists_forall_of_atTop
  obtain ⟨c, hmc, hc⟩ : ∃ c > m_serre, (c : ResidueField v.valuationSubring) ≠ 0 := by
    by_cases h_succ : ((m_serre + 1 : ℕ) : ResidueField v.valuationSubring) = 0
    · refine ⟨(m_serre + 1).succ, Nat.lt_trans (Nat.lt_succ_self m_serre) (Nat.lt_succ_self _), ?_⟩
      rw [Nat.cast_succ, h_succ, zero_add]; exact one_ne_zero
    · exact ⟨m_serre + 1, Nat.lt_succ_self m_serre, h_succ⟩
  have h_pow_eq : (x₀.lineBundle.pull (x₀.pullbackMap hx₀).left).pow (c ^ 2) =
      (y_arc.lineBundle.pow (c ^ 2)).pull (y_arc.pullbackMap hx).left := by
    have h_eq : x₀.lineBundle.pull (x₀.pullbackMap hx₀).left =
        y_arc.lineBundle.pull (y_arc.pullbackMap hx).left :=
      (carayol_lineBundle_eq_pull hx₀).symm.trans (carayol_lineBundle_eq_pull hx)
    rw [h_eq]; simp only [New.LineBundle.pow, New.LineBundle.pull_pi]
  have h_span : ∀ h : ((y_arc.lineBundle.pow (c ^ 2)).pull (y_arc.pullbackMap hx).left).IsLinearSystem,
      Submodule.span B' (Set.range (New.Variety.coordSection (X := x.groupScheme) h)) = ⊤ := by
    rw [← h_pow_eq]; exact h_serre (c ^ 2) (by nlinarith)
  have hc_unit : IsUnit (c : B') := by simpa using hc.isUnit.map φ
  exact ⟨h_cst, carayol_span_coordSection_eq_top_of_isPullbackAlong a hx h_cst hmc.ne_zero hc_unit
    (h_span ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull (y_arc.pullbackMap hx).left))⟩

end Lib.HilbertGalois.Carayol
