module

public import Lib.General.Geometry.GaloisCovers
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.Henselian.Basic

/-!
# `G'(𝔸_f)`-indexed Kuga–Sato Hecke graph-closure covers & Galois covers

Constructs `CarayolSimilGraphClosure` (and CM-twisted `CarayolSimilCMGraphClosure`) inside
`∏ᶜ (kugaSato ν)` over `Spec R`:
* Properness, projectivity (`HasProjEmbedding`), dense complex points, and valuative arc existence.
* Deep-level quotient `Δ = K₀ ⧸ N` deck action and `IsGaloisCovering` via complex points.
* Degree-2 split-place Hecke cover `(W_v, π₁, uT, uS)` with `Δ`-invariance of `uT, uS`, directly
  feeding `carayol_kugaSato_eichler_shimura_away_and_at_ell`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section SimilGraphClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Reduced closure in `∏_{j : J} Y` over `Spec R` of right `G'(𝔸_f)`-translated complex
Kuga–Sato points `datumPt (a.act (γ j))`. -/
abbrev CarayolSimilGraphClosure {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {R : Type} [CommRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} {ν : ℕ}
    (datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y))
    {J : Type} [Finite J] (γ : J → carayolSimilAdelic D d) : Type 1 :=
  New.Variety.ReducedClosure (Z := fun _ : J ↦ Y)
    (fun (j : J) (a : CarayolSimilModuliPoint F D d ν) ↦ datumPt (a.act (γ j)))

/-- Reduced closure in `∏_{j : J} Y` over `Spec R` of `G'(𝔸_f)`-translated and `2 * α j`
CM-multiplied complex Kuga–Sato points `datumPt (a.actCM τ₀ (γ j) (α j))`. -/
abbrev CarayolSimilCMGraphClosure {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (τ₀ : InfinitePlace F) {R : Type} [CommRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} {ν : ℕ}
    (datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y))
    {J : Type} [Finite J] (γ : J → carayolSimilAdelic D d)
    (α : J → Fin ν → 𝓞 (cmCompositum F d)) : Type 1 :=
  New.Variety.ReducedClosure (Z := fun _ : J ↦ Y)
    (fun (j : J) (a : CarayolSimilModuliPoint F D d ν) ↦ datumPt (a.actCM τ₀ (γ j) (α j)))

/-- Any `ReducedClosure` inside a finite power of a projective proper `Spec R`-scheme `Y` is proper
and projective (`HasProjEmbedding`) over `Spec R`. -/
theorem carayolReducedClosure_isProper_and_projective {R : Type} [CommRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom]
    {J A : Type} [Finite J] {Fpt : J → A → (New.specOver R ℂ ⟶ Y)}
    (C : New.Variety.ReducedClosure (Z := fun _ : J ↦ Y) Fpt) :
    IsProper C.scheme.hom ∧ New.Variety.HasProjEmbedding C.scheme.hom := by
  obtain ⟨κ, N, _, hN⟩ := (New.Variety.hasProjEmbedding_iff Y.hom).1 ‹_›
  let := Fintype.ofFinite J
  have h_proper_prod : IsProper (∏ᶜ fun _ : J ↦ Y).hom := by
    let P : MorphismProperty Scheme := @IsProper
    have : (P.overObj (X := Spec (CommRingCat.of R))).IsClosedUnderBinaryProducts := by
      refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
      rintro _ ⟨F, hF⟩
      have : Limits.HasLimit (Limits.pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)) :=
        Limits.hasLimit_of_iso (Limits.diagramIsoPair F)
      refine (P.overObj (X := Spec (CommRingCat.of R))).prop_of_iso
        (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair F)).symm ?_
      have hc := Limits.limit.isLimit (Limits.pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩))
      have h_pb := Over.isPullback_of_binaryFan_isLimit _ hc
      have h_mem := P.comp_mem _ _ (P.of_isPullback h_pb (hF ⟨.left⟩)) (hF ⟨.right⟩)
      rwa [Over.w] at h_mem
    have : (P.overObj (X := Spec (CommRingCat.of R))).IsClosedUnderFiniteProducts :=
      ObjectProperty.IsClosedUnderFiniteProducts.mk'
    exact (P.overObj (X := Spec (CommRingCat.of R))).prop_product (fun _ : J ↦ ‹IsProper Y.hom›)
  have h_prod : (New.LineBundle.pi fun j : J ↦
      N.pull (Limits.Pi.π (fun _ : J ↦ Y) j).left).IsProjEmbedding (∏ᶜ fun _ : J ↦ Y).hom :=
    New.LineBundle.isProjEmbedding_pi (Limits.Pi.π _) (fun _ ↦ hN) (Limits.Pi.hom_ext _ _)
  have h_emb : New.Variety.HasProjEmbedding C.scheme.hom := by
    rw [← C.incl.w]; exact ⟨h_prod.comp C.incl.left⟩
  exact ⟨inferInstance, h_emb⟩

/-- Valuative arc existence on any `ReducedClosure` inside `∏ᶜ Y` over a Noetherian ring `R`. -/
theorem carayolReducedClosure_exists_arc {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom]
    {J A ι : Type} [Finite J] [Finite ι] {Fpt : J → A → (New.specOver R ℂ ⟶ Y)}
    (C : New.Variety.ReducedClosure (Z := fun _ : J ↦ Y) Fpt)
    (pts : ι → A) (hdense : New.IsDenseFamily fun i : ι ↦ (C.point (pts i)).left)
    (z : C.scheme.left) :
    ∃ (i : ι) (v : Valuation ℂ NNReal)
      (α : Spec (CommRingCat.of v.valuationSubring) ⟶ C.scheme.left),
      New.specMap v.valuationSubring.subtype ≫ α = (C.point (pts i)).left ∧
      α (closedPoint (CommRingCat.of v.valuationSubring)) = z := by
  have : IsProper C.scheme.hom := (carayolReducedClosure_isProper_and_projective C).1
  have : IsLocallyNoetherian C.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  exact New.exists_valuative_arc_of_isDenseFamily _ hdense z

end SimilGraphClosure

section GaloisCoverTower

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Deep-level tower family `(q, i) ↦ q.out.1 * γ₀ i` indexed by `(K₀ ⧸ N) × I₀`. -/
def carayolSimilTowerPairs {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K₀ : Subgroup (carayolSimilAdelic D d))
    (N : Subgroup K₀) {I₀ : Type} (γ₀ : I₀ → carayolSimilAdelic D d)
    (j : (K₀ ⧸ N) × I₀) : carayolSimilAdelic D d :=
  j.1.out.1 * γ₀ j.2

section DeepCover

variable {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
  {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E} [Algebra R ℂ]
  {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom]
  {ν : ℕ} {datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y)}
  {K₀ : Subgroup (carayolSimilAdelic D d)} {N : Subgroup K₀} [N.Normal] [Finite (K₀ ⧸ N)]
  {I₀ : Type} [Finite I₀] {γ₀ : I₀ → carayolSimilAdelic D d}

omit [NumberField E] [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom] [N.Normal] in
theorem carayolSimil_point_comp_proj_towerPairs
    (h_deep : ∀ (a : CarayolSimilModuliPoint F D d ν) (i : I₀) {n : K₀}, n ∈ N →
      datumPt (a.act (n.1 * γ₀ i)) = datumPt (a.act (γ₀ i)))
    (C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ N γ₀))
    (a : CarayolSimilModuliPoint F D d ν) (i : I₀) (κ : K₀) :
    C.point a ≫ C.proj ((κ : K₀ ⧸ N), i) = datumPt (a.act (κ.1 * γ₀ i)) := by
  have hn : κ⁻¹ * (κ : K₀ ⧸ N).out ∈ N :=
    QuotientGroup.eq.1 (κ : K₀ ⧸ N).out_eq.symm
  have hrep : (κ : K₀ ⧸ N).out.1 = κ.1 * (κ⁻¹ * (κ : K₀ ⧸ N).out).1 :=
    congrArg Subtype.val (mul_inv_cancel_left κ (κ : K₀ ⧸ N).out).symm
  rw [C.point_comp_proj, carayolSimilTowerPairs, hrep, mul_assoc,
    ← CarayolSimilModuliPoint.act_mul, h_deep _ i hn, CarayolSimilModuliPoint.act_mul]

omit [NumberField E] [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom] in
theorem carayolSimil_exists_deck_towerPairs
    (h_deep : ∀ (a : CarayolSimilModuliPoint F D d ν) (i : I₀) {n : K₀}, n ∈ N →
      datumPt (a.act (n.1 * γ₀ i)) = datumPt (a.act (γ₀ i)))
    (C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ N γ₀)) (κ : K₀) :
    ∃ p : C.scheme ⟶ C.scheme,
      (∀ j : (K₀ ⧸ N) × I₀, p ≫ C.proj j = C.proj (κ⁻¹ * j.1, j.2)) ∧
      ∀ a : CarayolSimilModuliPoint F D d ν, C.point a ≫ p = C.point (a.act κ⁻¹.1) :=
    C.exists_lift _ _ fun a ⟨q, i⟩ ↦ Quotient.inductionOn q fun κ₀ ↦ by
      have hL : C.point a ≫ C.proj ((κ⁻¹ * κ₀ : K₀), i) = datumPt (a.act ((κ⁻¹ * κ₀).1 * γ₀ i)) :=
        carayolSimil_point_comp_proj_towerPairs h_deep C a i (κ⁻¹ * κ₀)
      have hR : C.point (a.act κ⁻¹.1) ≫ C.proj ((κ₀ : K₀), i) =
          datumPt ((a.act κ⁻¹.1).act (κ₀.1 * γ₀ i)) :=
        carayolSimil_point_comp_proj_towerPairs h_deep C (a.act κ⁻¹.1) i κ₀
      change C.point a ≫ C.proj ((κ⁻¹ * κ₀ : K₀), i) =
        datumPt ((a.act κ⁻¹.1).act (carayolSimilTowerPairs K₀ N γ₀ ((κ₀ : K₀), i)))
      rw [hL, ← C.point_comp_proj (a.act κ⁻¹.1) ((κ₀ : K₀), i), hR,
        CarayolSimilModuliPoint.act_mul, Subgroup.coe_mul, mul_assoc]

/-- Deck group homomorphism `Δ →* End C.scheme` on a deep-level `CarayolSimilGraphClosure`. -/
def carayolSimilDeckHom
    (h_deep : ∀ (a : CarayolSimilModuliPoint F D d ν) (i : I₀) {n : K₀}, n ∈ N →
      datumPt (a.act (n.1 * γ₀ i)) = datumPt (a.act (γ₀ i)))
    (C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ N γ₀)) :
    (FiniteGrp.of (K₀ ⧸ N)).toGrp →* CategoryTheory.End C.scheme :=
  let _ : IsProper C.scheme.hom := (carayolReducedClosure_isProper_and_projective C).1
  let p (κ : K₀) := (carayolSimil_exists_deck_towerPairs h_deep C κ).choose
  let hp_proj (κ : K₀) := (carayolSimil_exists_deck_towerPairs h_deep C κ).choose_spec.1
  let hp_pt (κ : K₀) := (carayolSimil_exists_deck_towerPairs h_deep C κ).choose_spec.2
  QuotientGroup.lift N
    { toFun := fun κ ↦ CategoryTheory.End.of (p κ)
      map_one' := CategoryTheory.End.ext <| C.isSeparatingFamily.hom_ext fun a ↦ by
        change C.point a ≫ p 1 = C.point a ≫ 𝟙 _
        rw [Category.comp_id, hp_pt 1 a]; simp
      map_mul' := fun κ₁ κ₂ ↦ CategoryTheory.End.ext <| C.isSeparatingFamily.hom_ext fun a ↦ by
        change C.point a ≫ p (κ₁ * κ₂) = C.point a ≫ (p κ₂ ≫ p κ₁)
        rw [hp_pt (κ₁ * κ₂) a, ← Category.assoc, hp_pt κ₂ a, hp_pt κ₁ _,
          CarayolSimilModuliPoint.act_mul]
        simp [mul_inv_rev] }
    fun κ hκ ↦ CategoryTheory.End.ext <| C.hom_ext fun j ↦ by
      change p κ ≫ C.proj j = 𝟙 _ ≫ C.proj j
      rw [hp_proj κ j, Category.id_comp, (QuotientGroup.eq_one_iff κ⁻¹).2 (inv_mem hκ), one_mul]

omit [Algebra R ℂ] [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom] in
private lemma injective_subalg_charZero' {k : Type*} [Field k] [CharZero k] (f : R →+* k) :
    Function.Injective f := by
  let _ : Algebra R k := f.toAlgebra
  have hE : Algebra.IsAlgebraic ℤ E := Algebra.IsAlgebraic.trans ℤ (𝓞 E) E
  exact (hE.tower_bot_of_injective Subtype.val_injective).injective_tower_top R Int.cast_injective

/-- Galois covering criterion for `C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ N γ₀)`:
if `datumPt` is dense and `K₀`-invariant, `C.point` is surjective, and fibres over `datumPt`
are `K₀`-orbits free modulo `N`, then `π₁ := C.proj (⟦1⟧, i₀)` is a `Δ = K₀ ⧸ N` Galois cover. -/
theorem carayolSimilGraphClosure_isGaloisCovering
    (h_deep : ∀ (a : CarayolSimilModuliPoint F D d ν) (i : I₀) {n : K₀}, n ∈ N →
      datumPt (a.act (n.1 * γ₀ i)) = datumPt (a.act (γ₀ i)))
    (h_stab : ∀ (a : CarayolSimilModuliPoint F D d ν) {κ : K₀},
      datumPt (a.act κ.1) = datumPt a)
    (C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ N γ₀))
    (h_dense : New.IsDenseFamily fun a : CarayolSimilModuliPoint F D d ν ↦ (datumPt a).left)
    (h_surj : Function.Surjective C.point)
    (h_fibre : ∀ a b : CarayolSimilModuliPoint F D d ν,
      datumPt a = datumPt b → ∃ κ : K₀, C.point (a.act κ⁻¹.1) = C.point b)
    (h_free : ∀ (a : CarayolSimilModuliPoint F D d ν) (κ κ' : K₀),
      C.point (a.act κ⁻¹.1) = C.point (a.act κ'⁻¹.1) → (κ : K₀ ⧸ N) = κ')
    {i₀ : I₀} (hi₀ : γ₀ i₀ = 1) :
    New.Variety.IsGaloisCovering (Δ := FiniteGrp.of (K₀ ⧸ N))
      (C.proj (⟦1⟧, i₀)) (carayolSimilDeckHom h_deep C) := by
  have : IsProper C.scheme.hom := (carayolReducedClosure_isProper_and_projective C).1
  have : IsSeparated Y.hom := inferInstance
  have h_pt (a : CarayolSimilModuliPoint F D d ν) : C.point a ≫ C.proj (⟦1⟧, i₀) = datumPt a := by
    rw [carayolSimil_point_comp_proj_towerPairs h_deep, hi₀, Subgroup.coe_one, mul_one,
      CarayolSimilModuliPoint.act_one]
  have h_deck (κ : K₀) (a : CarayolSimilModuliPoint F D d ν) :
      C.point a ≫ (carayolSimilDeckHom h_deep C ⟦κ⟧).asHom = C.point (a.act κ⁻¹.1) :=
    (carayolSimil_exists_deck_towerPairs h_deep C κ).choose_spec.2 a
  refine New.Variety.isGaloisCovering_of_complex_points
    (R := CommRingCat.of R) (fun k _ _ f ↦ injective_subalg_charZero' (E := E) f) ?_ ?_ ?_
  · refine Quotient.ind fun κ ↦ C.isSeparatingFamily.hom_ext fun a ↦ ?_
    rw [← Category.assoc, h_deck κ a, h_pt, h_pt]
    exact h_stab a (κ := κ⁻¹)
  · exact h_dense.surjective _ _ fun a ↦ congrArg (·.left) (h_pt a)
  · refine h_surj.forall₂.2 fun x y h ↦ ?_
    rw [h_pt, h_pt] at h
    obtain ⟨κ, hκ⟩ := h_fibre x y h
    refine ⟨⟦κ⟧, (h_deck κ x).trans hκ, Quotient.ind fun κ' hκ' ↦ ?_⟩
    dsimp only at hκ'
    rw [h_deck κ' x] at hκ'
    exact h_free x κ' κ (hκ'.trans hκ.symm)

end DeepCover

end GaloisCoverTower

section Degree2HeckeCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- The split-place `S_v` element `carayolSimilS w hstar φ_v` is central in `carayolSimilAdelic D d`. -/
theorem carayolSimilS_comm {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (g : carayolSimilAdelic D d) :
    g * carayolSimilS w hstar φ_v = carayolSimilS w hstar φ_v * g := by
  let E := cmCompositum F d; let ϖ := New.uniformizer (w.below F)
  have hdiag (c : (New.LocField (w.below F))ˣ) :
      φ_v.symm (TauCeti.diagGL ![c, c]).val = algebraMap (New.LocField (w.below F)) _ c.1 := by
    have hm : (TauCeti.diagGL ![c, c]).val =
        algebraMap (New.LocField (w.below F)) (Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) c.1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
    rw [hm, φ_v.symm.commutes]
  have hsingle_ne {u₁ u₂ : New.FinPlace E} (h : u₁ ≠ u₂) (y : (carayolLocalAlg D E u₂)ˣ) :
      carayolEvalAtE D E u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
    QuaternionAlgebra.ext
      (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [New.singleAdele_of_ne h])
  have hsingle_self (u : New.FinPlace E) (y : (carayolLocalAlg D E u)ˣ) :
      carayolEvalAtE D E u (carayolSingleAtE D d u y).val = y.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u (y.val.re - 1)) u = y.val.re; simp)
      (by change (New.singleAdele u y.val.imI) u = y.val.imI; simp)
      (by change (New.singleAdele u y.val.imJ) u = y.val.imJ; simp)
      (by change (New.singleAdele u y.val.imK) u = y.val.imK; simp)
  have hcast_diag (u : New.FinPlace E) {u₁ : New.FinPlace F} (hu : u.below F = u₁)
      (y : (D.atFinPlace u₁)ˣ) (c : New.LocField u₁) (hy : y.val = algebraMap (New.LocField u₁) _ c) :
      carayolLocalQuatIncl D d u (hu.symm ▸ y).val =
        ⟨carayolLocFieldIncl d u (hu.symm ▸ c), 0, 0, 0⟩ := by
    subst hu; rw [hy]; exact QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
  have hcent_s (v' : New.FinPlace E) :
      ∃ c : New.LocField v', carayolEvalAtE D E v' (carayolSimilS w hstar φ_v).val.val = ⟨c, 0, 0, 0⟩ := by
    by_cases hv : v' = w
    · subst hv
      have hev : carayolEvalAtE D E v' (carayolSplitHeckeRaw v' φ_v ϖ ϖ).val =
          carayolLocalQuatIncl D d v' (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ, ϖ])).val := by
        rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, hsingle_self, hsingle_ne hstar.symm, mul_one]; rfl
      refine ⟨carayolLocFieldIncl d v' ϖ.1, ?_⟩
      change carayolEvalAtE D E v' (carayolSplitHeckeRaw v' φ_v ϖ ϖ).val = _
      rw [hev]; exact hcast_diag v' rfl _ ϖ.1 (hdiag ϖ)
    · by_cases hvs : v' = star w
      · subst hvs
        have hev : carayolEvalAtE D E (star w) (carayolSplitHeckeRaw w φ_v ϖ ϖ).val =
            carayolLocalQuatIncl D d (star w)
              ((star_place_below_eq w).symm ▸
                Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹])).val := by
          rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, hsingle_ne hstar, hsingle_self, one_mul]; rfl
        refine ⟨carayolLocFieldIncl d (star w) ((star_place_below_eq w).symm ▸ ϖ⁻¹.1), ?_⟩
        change carayolEvalAtE D E (star w) (carayolSplitHeckeRaw w φ_v ϖ ϖ).val = _
        rw [hev]; exact hcast_diag (star w) (star_place_below_eq w) _ ϖ⁻¹.1 (hdiag ϖ⁻¹)
      · refine ⟨1, ?_⟩
        change carayolEvalAtE D E v' (carayolSplitHeckeRaw w φ_v ϖ ϖ).val = 1
        rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, hsingle_ne hv, hsingle_ne hvs, mul_one]
  refine Subtype.ext (Units.ext (carayolAdelicAlg_ext fun v' ↦ ?_))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, map_mul, map_mul]
  obtain ⟨c, hc⟩ := hcent_s v'
  rw [hc, show (⟨c, 0, 0, 0⟩ : carayolLocalAlg D E v') = algebraMap (New.LocField v') _ c from
    QuaternionAlgebra.ext rfl rfl rfl rfl]
  exact (Algebra.commutes c _).symm

/-- **Concrete degree-2 split-place Hecke Galois cover `(W_v, π₁, uT, uS)`** on Kuga–Sato `Y`
with `Δ = K₀ ⧸ N`-invariance of `(uT, uS)`. -/
theorem carayolSimilHeckeCover_isGaloisCovering_and_invariant
    {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [Algebra R ℂ]
    {Y : Over (Spec (CommRingCat.of R))} [IsProper Y.hom] [New.Variety.HasProjEmbedding Y.hom]
    {ν : ℕ} (datumPt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ Y))
    (K₀ : Subgroup (carayolSimilAdelic D d)) (N : Subgroup K₀) [N.Normal] [Finite (K₀ ⧸ N)]
    (wE : New.FinPlace (cmCompositum F d)) (hstar : star wE ≠ wE)
    (φ_v : D.atFinPlace (wE.below F) ≃ₐ[New.LocField (wE.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (wE.below F)))
    [Fintype (CarayolDim1Subspace (wE.below F))]
    (h_dense : New.IsDenseFamily fun a : CarayolSimilModuliPoint F D d ν ↦ (datumPt a).left)
    (h_stab : ∀ (a : CarayolSimilModuliPoint F D d ν) {κ : K₀}, datumPt (a.act κ.1) = datumPt a)
    (h_deep : ∀ (a : CarayolSimilModuliPoint F D d ν)
      (i : CarayolLegIdx (CarayolDim1Subspace (wE.below F)) Unit) {n : K₀}, n ∈ N →
      datumPt (a.act (n.1 * carayolSimilLegToElem wE hstar φ_v i)) =
        datumPt (a.act (carayolSimilLegToElem wE hstar φ_v i)))
    (h_surj : ∀ C : CarayolSimilGraphClosure datumPt
      (carayolSimilTowerPairs K₀ N (carayolSimilLegToElem wE hstar φ_v)), Function.Surjective C.point)
    (h_fibre : ∀ C : CarayolSimilGraphClosure datumPt
      (carayolSimilTowerPairs K₀ N (carayolSimilLegToElem wE hstar φ_v)),
      ∀ a b : CarayolSimilModuliPoint F D d ν,
        datumPt a = datumPt b → ∃ κ : K₀, C.point (a.act κ⁻¹.1) = C.point b)
    (h_free : ∀ C : CarayolSimilGraphClosure datumPt
      (carayolSimilTowerPairs K₀ N (carayolSimilLegToElem wE hstar φ_v)),
      ∀ (a : CarayolSimilModuliPoint F D d ν) (κ κ' : K₀),
        C.point (a.act κ⁻¹.1) = C.point (a.act κ'⁻¹.1) → (κ : K₀ ⧸ N) = κ')
    (h_coset_perm : ∀ κ : K₀, ∃ σ : CarayolDim1Subspace (wE.below F) ≃ CarayolDim1Subspace (wE.below F),
      ∀ L, (carayolSimilCosetElem wE hstar φ_v (σ L))⁻¹ * κ⁻¹.1 * carayolSimilCosetElem wE hstar φ_v L ∈ K₀) :
    ∃ (W : Over (Spec (CommRingCat.of R))) (_ : IsProper W.hom)
      (_ : AlgebraicGeometry.IsReduced W.left) (_ : New.Variety.HasProjEmbedding W.hom)
      (pt : CarayolSimilModuliPoint F D d ν → (New.specOver R ℂ ⟶ W))
      (π₁ : W ⟶ Y) (uT : CarayolDim1Subspace (wE.below F) → (W ⟶ Y)) (uS : Unit → (W ⟶ Y))
      (deck : (FiniteGrp.of (K₀ ⧸ N)).toGrp →* CategoryTheory.End W),
      New.IsSeparatingFamily (fun a ↦ (pt a).left) ∧
      (∀ a, pt a ≫ π₁ = datumPt a) ∧
      (∀ a L, pt a ≫ uT L = datumPt (a.act (carayolSimilCosetElem wE hstar φ_v L))) ∧
      (∀ a, pt a ≫ uS () = datumPt (a.act (carayolSimilS wE hstar φ_v))) ∧
      New.Variety.IsGaloisCovering π₁ deck ∧
      (∀ g, ∃ σ : CarayolDim1Subspace (wE.below F) ≃ CarayolDim1Subspace (wE.below F),
        ∀ L, (deck g).asHom ≫ uT L = uT (σ L)) ∧
      (∀ g, ∃ σ : Unit ≃ Unit, ∀ u, (deck g).asHom ≫ uS u = uS (σ u)) := by
  let γ₀ := carayolSimilLegToElem wE hstar φ_v
  let C : CarayolSimilGraphClosure datumPt (carayolSimilTowerPairs K₀ N γ₀) := Nonempty.some inferInstance
  obtain ⟨h_prop, h_emb⟩ := carayolReducedClosure_isProper_and_projective C
  let π₁ := C.proj (⟦1⟧, .inl ())
  let uT : CarayolDim1Subspace (wE.below F) → (C.scheme ⟶ Y) := fun L ↦ C.proj (⟦1⟧, .inr (.inl L))
  let uS : Unit → (C.scheme ⟶ Y) := fun _ ↦ C.proj (⟦1⟧, .inr (.inr ()))
  let deck := carayolSimilDeckHom h_deep C
  have hG : New.Variety.IsGaloisCovering π₁ deck :=
    carayolSimilGraphClosure_isGaloisCovering h_deep h_stab C h_dense (h_surj C) (h_fibre C) (h_free C) rfl
  have hπ₁ (a) : C.point a ≫ π₁ = datumPt a := by
    rw [carayolSimil_point_comp_proj_towerPairs h_deep]; simp [carayolSimilLegToElem]
  have huT (a) (L) : C.point a ≫ uT L = datumPt (a.act (carayolSimilCosetElem wE hstar φ_v L)) := by
    rw [carayolSimil_point_comp_proj_towerPairs h_deep]; simp [carayolSimilLegToElem]
  have huS (a) : C.point a ≫ uS () = datumPt (a.act (carayolSimilS wE hstar φ_v)) := by
    rw [carayolSimil_point_comp_proj_towerPairs h_deep]; simp [carayolSimilLegToElem]
  have h_deck (κ : K₀) (a) : C.point a ≫ (deck ⟦κ⟧).asHom = C.point (a.act κ⁻¹.1) :=
    (carayolSimil_exists_deck_towerPairs h_deep C κ).choose_spec.2 a
  refine ⟨C.scheme, h_prop, inferInstance, h_emb, C.point, π₁, uT, uS, deck,
    C.isSeparatingFamily, hπ₁, huT, huS, hG, ?_, ?_⟩
  · refine Quotient.ind fun κ ↦ ?_
    obtain ⟨σ, hσ⟩ := h_coset_perm κ
    refine ⟨σ, fun L ↦ C.isSeparatingFamily.hom_ext fun a ↦ ?_⟩
    rw [← Category.assoc, h_deck κ a, huT, huT]
    let k' : K₀ := ⟨_, hσ L⟩
    have hmul : (a.act κ⁻¹.1).act (carayolSimilCosetElem wE hstar φ_v L) =
        (a.act (carayolSimilCosetElem wE hstar φ_v (σ L))).act k'.1 := by
      simp [k', CarayolSimilModuliPoint.act, mul_assoc]
    rw [hmul]
    exact h_stab _ (κ := k')
  · refine Quotient.ind fun κ ↦ ⟨Equiv.refl Unit, fun ⟨⟩ ↦ C.isSeparatingFamily.hom_ext fun a ↦ ?_⟩
    rw [← Category.assoc, h_deck κ a, huS, huS, CarayolSimilModuliPoint.act_mul,
      carayolSimilS_comm wE hstar φ_v κ⁻¹.1, ← CarayolSimilModuliPoint.act_mul]
    exact h_stab _ (κ := κ⁻¹)

end Degree2HeckeCover

end Lib.HilbertGalois.Carayol
