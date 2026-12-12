module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-! Helper lemmas for `CarayolFiniteDenseFamily` (part 1): `𝓞 E_d`-module on `carayolLevelQuot`,
holomorphy along `ℍ`, base reduced closure, and adelic dual-lattice equivalence. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule UpperHalfPlane
open scoped NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

theorem exists_carayolLevelQuot_module {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    (hα_herm : carayolStar α.val = α.val) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (N₁ r i : ℕ) :
    ∃ M : Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d α Q b N₁ r i),
      ∀ (c : 𝓞 (cmCompositum F d)) (y : carayolLevelLat 𝒪 d α Q b N₁ r i),
        M.smul c (QuotientAddGroup.mk y : carayolLevelQuot 𝒪 d α Q b N₁ r i) =
          (QuotientAddGroup.mk (⟨(c : cmCompositum F d) • y.1,
            (carayolLevelQuot_smul_mem 𝒪 d hα_herm hα_unit N₁ r i c).1 y.1 y.2⟩ :
            carayolLevelLat 𝒪 d α Q b N₁ r i) : carayolLevelQuot 𝒪 d α Q b N₁ r i) := by
  let E := cmCompositum F d; let L_lat := carayolLevelLat 𝒪 d α Q b N₁ r i
  let : SMul (𝓞 E) L_lat :=
    ⟨fun c y ↦ ⟨(c : E) • y.1, (carayolLevelQuot_smul_mem 𝒪 d hα_herm hα_unit N₁ r i c).1 y.1 y.2⟩⟩
  let M_lat : Module (𝓞 E) L_lat :=
    { one_smul := fun y ↦ Subtype.ext (by change (1 : E) • y.1 = y.1; simp)
      mul_smul := fun c₁ c₂ y ↦ Subtype.ext (by change ((c₁ * c₂ : 𝓞 E) : E) • y.1 = _; push_cast; rw [mul_smul]; rfl)
      smul_zero := fun c ↦ Subtype.ext (by change (c : E) • (0 : carayolAlg D E) = 0; simp)
      smul_add := fun c y₁ y₂ ↦ Subtype.ext (by change (c : E) • (y₁.1 + y₂.1) = _; rw [smul_add]; rfl)
      add_smul := fun c₁ c₂ y ↦ Subtype.ext (by change ((c₁ + c₂ : 𝓞 E) : E) • y.1 = _; push_cast; rw [add_smul]; rfl)
      zero_smul := fun y ↦ Subtype.ext (by change ((0 : 𝓞 E) : E) • y.1 = 0; simp) }
  let S_mod : Submodule (𝓞 E) L_lat :=
    { carrier := (carayolSelfDualFrameLat 𝒪 d α Q b 1).comap L_lat.subtype
      zero_mem' := Submodule.zero_mem _, add_mem' := @fun _ _ ha hb ↦ Submodule.add_mem _ ha hb
      smul_mem' := fun c y hy ↦ (carayolLevelQuot_smul_mem 𝒪 d hα_herm hα_unit N₁ r i c).2 y.1 hy }
  exact ⟨@Submodule.Quotient.module (𝓞 E) L_lat _ _ M_lat S_mod, fun _ _ ↦ rfl⟩


theorem holomorphicAt_carayol_base_uhp {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {C : CarayolComplexPointData F d R} {M : Over (Spec (CommRingCat.of R))}
    {P : C.I → New.LineBundle M.left C.J} (hP_emb : (New.LineBundle.pi P).IsProjEmbedding M.hom)
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_over : ∀ n, η n ≫ M.hom = Spec.map C.emb)
    (hcoords : ∀ n a, (P a).IsHomogeneousCoords (η n) (C.levelCoords n a))
    (γ : UpperHalfPlane → C.κ) (z₀ : UpperHalfPlane)
    (h_an : ∃ c : C.I → ℂ → ℂ, (∀ a : C.I, ∀ᶠ w : ℂ in nhds (z₀ : ℂ), IsUnit (c a w)) ∧
      ∀ (a : C.I) (t : C.J), AnalyticAt ℂ (fun w : ℂ ↦
        if hw : 0 < w.im then c a w * C.levelCoords (γ ⟨w, hw⟩) a t else 0) (z₀ : ℂ)) :
    New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then η (γ ⟨w, hw⟩) else η (γ z₀)) (z₀ : ℂ) := by
  obtain ⟨c, hc_unit, hc_an⟩ := h_an
  let φ : ℂ → (Spec (CommRingCat.of ℂ) ⟶ M.left) := fun w ↦ if hw : 0 < w.im then η (γ ⟨w, hw⟩) else η (γ z₀)
  let p : ℂ → (C.I → C.J) → ℂ := fun w k ↦ ∏ a : C.I, if hw : 0 < w.im then c a w * C.levelCoords (γ ⟨w, hw⟩) a (k a) else 0
  have hp_an (k : C.I → C.J) : AnalyticAt ℂ (fun w ↦ p w k) (z₀ : ℂ) :=
    (Finset.analyticAt_prod Finset.univ fun a _ ↦ hc_an a (k a)).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [p])
  have h_coords : ∀ᶠ w : ℂ in nhds (z₀ : ℂ), (New.LineBundle.pi P).IsHomogeneousCoords (φ w) (p w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z₀.im_pos,
      Filter.eventually_all.mpr hc_unit] with w hw hu
    simpa [φ, p, hw, Pi.smul_apply, smul_eq_mul] using
      New.LineBundle.IsHomogeneousCoords.pi fun a : C.I ↦ (hcoords (γ ⟨w, hw⟩) a).smul (hu a)
  exact New.HasGermAt.of_isHomogeneousCoords hP_emb hp_an h_coords fun w ↦ by
    change (if hw : 0 < w.im then η (γ ⟨w, hw⟩) else η (γ z₀)) ≫ M.hom = Spec.map C.emb
    split_ifs <;> exact hη_over _

lemma carayol_base_closure_with_piEmb {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R) :
    ∃ (M : Over (Spec (CommRingCat.of R))) (_ : IsProper M.hom) (_ : AlgebraicGeometry.IsReduced M.left)
      (_ : New.Variety.HasProjEmbedding M.hom) (η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left))
      (P : C.I → New.LineBundle M.left C.J),
      New.IsSeparatingFamily η ∧ (∀ n, η n ≫ M.hom = Spec.map C.emb) ∧
      (∀ a, (P a).IsLinearSystem) ∧ (New.LineBundle.pi P).IsProjEmbedding M.hom ∧
      (∀ n a, (P a).IsHomogeneousCoords (η n) (C.levelCoords n a)) := by
  let S : Scheme := Spec (CommRingCat.of R)
  let Z : C.I → Over S := fun _ ↦ Over.mk (Limits.prod.snd : New.ProjSpace C.J ⨯ S ⟶ S)
  choose p hp_over hp_coords using fun (n : C.κ) (a : C.I) ↦
    New.ProjSpace.exists_isHomogeneousCoords (Spec.map C.emb) (Function.ne_iff.1 (C.levelCoords_ne n a)).choose_spec.isUnit
  let pt (n : C.κ) : Over.mk (Spec.map C.emb) ⟶ Limits.piObj Z := Limits.Pi.lift fun a : C.I ↦ Over.homMk (p n a) (hp_over n a)
  obtain ⟨Y, i, η, hi, h_fac, h_sep⟩ := New.exists_reduced_closure fun n : C.κ ↦ (pt n).left
  let M : Over S := Over.mk (i ≫ (Limits.piObj Z).hom)
  have h_proper_prod : IsProper (Limits.piObj Z).hom := by
    let Pm : MorphismProperty Scheme := @IsProper
    have : (Pm.overObj (X := S)).IsClosedUnderBinaryProducts := by
      refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
      rintro _ ⟨F, hF⟩; have := Limits.hasLimit_of_iso (Limits.diagramIsoPair F)
      refine (Pm.overObj (X := S)).prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair F)).symm ?_
      have h_mem := Pm.comp_mem _ _ (Pm.of_isPullback (Over.isPullback_of_binaryFan_isLimit _
        (Limits.limit.isLimit (Limits.pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)))) (hF ⟨.left⟩)) (hF ⟨.right⟩)
      rwa [Over.w] at h_mem
    have : (Pm.overObj (X := S)).IsClosedUnderFiniteProducts := ObjectProperty.IsClosedUnderFiniteProducts.mk'
    exact (Pm.overObj (X := S)).prop_product fun _ ↦ New.isProjEmbedding_projSpace.isProper
  have hM_proper : IsProper M.hom := MorphismProperty.comp_mem @IsProper i (Limits.piObj Z).hom inferInstance h_proper_prod
  let π : ∀ a : C.I, M ⟶ Z a := fun a ↦ Over.homMk i rfl ≫ Limits.Pi.π Z a
  have h_proj : (New.LineBundle.pi fun a : C.I ↦ ((New.ProjSpace.hyperplaneBundle C.J).pull Limits.prod.fst).pull (π a).left).IsProjEmbedding M.hom :=
    New.LineBundle.isProjEmbedding_pi π (fun _ ↦ New.isProjEmbedding_projSpace) fun {T x y} hxy ↦
      Over.OverMorphism.ext ((cancel_mono i).1 (congrArg CommaMorphism.left
        (Limits.Pi.hom_ext (x ≫ Over.homMk (U := M) (V := Limits.piObj Z) i rfl)
          (y ≫ Over.homMk (U := M) (V := Limits.piObj Z) i rfl) fun a ↦ by simpa [π, Category.assoc] using hxy a)))
  refine ⟨M, hM_proper, h_sep.1, ⟨h_proj⟩, η, fun a ↦ ((New.ProjSpace.hyperplaneBundle C.J).pull Limits.prod.fst).pull (π a).left,
    h_sep, fun n ↦ ?_, fun _ ↦ (New.ProjSpace.isLinearSystem_hyperplaneBundle.pull _).pull _, h_proj, fun n a ↦ ?_⟩
  · simpa [M] using (show η n ≫ (i ≫ (Limits.piObj Z).hom) = (pt n).left ≫ (Limits.piObj Z).hom by rw [← Category.assoc, h_fac n]).trans (pt n).w
  · rw [New.LineBundle.IsHomogeneousCoords.pull_iff, show η n ≫ (π a).left = p n a by
      change (η n ≫ i) ≫ (Limits.Pi.π Z a).left = p n a; rw [h_fac n]
      exact congrArg CommaMorphism.left (Limits.Pi.lift_comp_π (fun b : C.I ↦ (Over.homMk (p n b) (hp_over n b) : Over.mk (Spec.map C.emb) ⟶ Z b)) a)]
    exact hp_coords n a

lemma continuous_ψf' {E : Type*} [Field E] [NumberField E] : Continuous (New.ψf E) :=
  continuous_iff_continuousAt.mpr fun x ↦ (continuousAt_const (y := New.ψf E x)).congr <|
    Filter.Eventually.mono ((New.isOpen_Ô.preimage (continuous_sub_right x)).mem_nhds
      (by change x - x ∈ New.Ô E; rw [sub_self]; exact (New.Ô E).zero_mem)) fun y hy ↦ by
        change New.ψf E x = New.ψf E y
        rw [← sub_add_cancel y x, AddChar.map_add_eq_mul, New.ψf_eq_one_of_mem hy, one_mul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma continuous_carayolAdelicAlg_mul_right' {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (c : carayolAdelicAlg D E) : Continuous (fun z : carayolAdelicAlg D E ↦ z * c) := by
  have h : Continuous (QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b) : carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
  have h0 : Continuous fun p : carayolAdelicAlg D E ↦ p.re := (continuous_apply 0).comp h
  have h1 : Continuous fun p : carayolAdelicAlg D E ↦ p.imI := (continuous_apply 1).comp h
  have h2 : Continuous fun p : carayolAdelicAlg D E ↦ p.imJ := (continuous_apply 2).comp h
  have h3 : Continuous fun p : carayolAdelicAlg D E ↦ p.imK := (continuous_apply 3).comp h
  refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp [Function.comp_def, QuaternionAlgebra.equivTuple]
  · exact ((((h0.mul continuous_const).add ((continuous_const.mul h1).mul continuous_const)).add
      ((continuous_const.mul h2).mul continuous_const)).add
      (((continuous_const.mul continuous_const).mul h2).mul continuous_const)).sub
      (((continuous_const.mul continuous_const).mul h3).mul continuous_const)
  · exact ((((h0.mul continuous_const).add (h1.mul continuous_const)).add
      ((continuous_const.mul h1).mul continuous_const)).sub
      ((continuous_const.mul h2).mul continuous_const)).add ((continuous_const.mul h3).mul continuous_const)
  · exact ((((h0.mul continuous_const).add ((continuous_const.mul h1).mul continuous_const)).add
      (h2.mul continuous_const)).add ((continuous_const.mul h2).mul continuous_const)).sub
      ((continuous_const.mul h3).mul continuous_const)
  · exact ((((h0.mul continuous_const).add (h1.mul continuous_const)).add
      ((continuous_const.mul h1).mul continuous_const)).sub (h2.mul continuous_const)).add (h3.mul continuous_const)

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma denseRange_carayolDiagEmbE_mul' {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] (x : carayolAdelicUnits D E) :
    DenseRange (fun y : carayolAlg D E ↦ carayolDiagEmbE D E y * x.val) := by
  let _ := ‹NumberField F›
  let qSymm : (Fin 4 → New.𝔸f E) → carayolAdelicAlg D E := fun v ↦ ⟨v 0, v 1, v 2, v 3⟩
  have hq_cont : Continuous qSymm := continuous_induced_rng.mpr (continuous_pi fun i ↦ by
    fin_cases i <;> [simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (0 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (1 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (2 : Fin 4);
      simpa [Function.comp_def, QuaternionAlgebra.equivTuple, qSymm] using continuous_apply (3 : Fin 4)])
  have hq_surj : Function.Surjective qSymm := fun z ↦
    ⟨fun i ↦ match i with | 0 => z.re | 1 => z.imI | 2 => z.imJ | 3 => z.imK, by rcases z with ⟨_, _, _, _⟩; rfl⟩
  have h0 : DenseRange (carayolDiagEmbE D E) := by
    have h_eq : Set.range (carayolDiagEmbE D E) = Set.range (qSymm ∘ Pi.map fun _ : Fin 4 ↦ (algebraMap E (New.𝔸f E) : E → New.𝔸f E)) := by
      ext z; refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨⟨v 0, v 1, v 2, v 3⟩, hv ▸ by ext <;> rfl⟩⟩
      rintro ⟨y, rfl⟩; exact ⟨fun i ↦ match i with | 0 => y.re | 1 => y.imI | 2 => y.imJ | 3 => y.imK, by ext <;> rfl⟩
    change Dense (Set.range (carayolDiagEmbE D E)); rw [h_eq]
    exact hq_surj.denseRange.comp (DenseRange.piMap fun _ : Fin 4 ↦ New.denseRange_algebraMap_finAdele) hq_cont
  exact (Function.Surjective.denseRange fun z ↦ ⟨z * (x⁻¹ : _).val, by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩).comp
    h0 (continuous_carayolAdelicAlg_mul_right' x.val)

def carayolAdelicDualLat' {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m : ℕ) :
    AddSubgroup (carayolAdelicAlg D (cmCompositum F d)) where
  carrier := {w | ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, carayolAdelicPairing α u (N₁ • ((m : ℤ) • w)) = 1}
  zero_mem' u _ := by simp [carayolAdelicPairing_zero_right]
  add_mem' := @fun _ _ hw₁ hw₂ u hu ↦ by rw [smul_add, smul_add, carayolAdelicPairing_add_right, hw₁ u hu, hw₂ u hu, mul_one]
  neg_mem' := @fun _ hw u hu ↦ by rw [smul_neg, smul_neg, carayolAdelicPairing_neg_right, hw u hu, inv_one]

lemma carayolAdelicPairing_frame_iff' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    {β : (carayolAlg D (cmCompositum F d))ˣ} {x : carayolAdelicUnits D (cmCompositum F d)}
    (hframe : IsCarayolFrameFor β x) (N₀ : ℕ) (a y : carayolAlg D (cmCompositum F d)) :
    carayolAdelicPairing α (carayolDiagEmbE D (cmCompositum F d) a * x.val)
      (N₀ • (carayolDiagEmbE D (cmCompositum F d) y * x.val)) = 1 ↔
      ∃ m : ℤ, (N₀ : ℚ) * carayolBetaForm α β.val a y = m := by
  obtain ⟨_, ε, hframe_eq⟩ := hframe; let e_inv : New.𝔸f ℚ := ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ)
  have hxx : x.val * carayolStarAdelic x.val = carayolCMInclAdelic D _ (New.finAdeleIncl ℚ _ e_inv) * carayolDiagEmbE D _ β.val := by
    have hmul := congrArg (carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ _ e_inv) * ·) hframe_eq
    rw [← mul_assoc, ← map_mul, ← map_mul, show e_inv * (ε.val : New.𝔸f ℚ) = 1 from by
      change ((ε⁻¹ * ε : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1; simp, map_one, map_one, one_mul] at hmul; exact hmul.symm
  have h_inner : (carayolDiagEmbE D _ a * x.val) * carayolDiagEmbE D _ (carayolSkewElem F D d) *
      carayolStarAdelic (N₀ • (carayolDiagEmbE D _ y * x.val)) * carayolDiagEmbE D _ α.val =
      N₀ • (carayolCMInclAdelic D _ (New.finAdeleIncl ℚ _ e_inv) * carayolDiagEmbE D _ (a * carayolSkewElem F D d * β.val * carayolStar y * α.val)) := by
    have hskew (z : carayolAdelicAlg D (cmCompositum F d)) : z * carayolDiagEmbE D _ (carayolSkewElem F D d) = carayolDiagEmbE D _ (carayolSkewElem F D d) * z := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolDiagEmbE, quatMap, carayolSkewElem] <;> ring
    have hstar_ns : carayolStarAdelic (N₀ • (carayolDiagEmbE D _ y * x.val)) = N₀ • carayolStarAdelic (carayolDiagEmbE D _ y * x.val) := by
      rcases (carayolDiagEmbE D (cmCompositum F d) y * x.val) with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic, nsmul_eq_mul]
    have hcm_comm (e : New.𝔸f (cmCompositum F d)) (z : carayolAdelicAlg D (cmCompositum F d)) : z * carayolCMInclAdelic D _ e = carayolCMInclAdelic D _ e * z := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolCMInclAdelic] <;> ring
    rw [hstar_ns, carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), carayolStarAdelic_diagEmbE, mul_smul_comm, smul_mul_assoc]; congr 1
    rw [mul_assoc (carayolDiagEmbE D _ a) x.val, hskew x.val]; simp only [mul_assoc]
    rw [← mul_assoc x.val (carayolStarAdelic x.val), hxx]; simp only [← mul_assoc]
    rw [hcm_comm _ (carayolDiagEmbE D _ a * carayolDiagEmbE D _ (carayolSkewElem F D d))]; simp only [map_mul, mul_assoc]
  have hcm (e : New.𝔸f (cmCompositum F d)) (z : carayolAdelicAlg D (cmCompositum F d)) : quatTrd (carayolCMInclAdelic D _ e * z) = e * quatTrd z := by
    rcases z with ⟨_, _, _, _⟩; simp [quatTrd, carayolCMInclAdelic]; ring
  have hdiag (w : carayolAlg D (cmCompositum F d)) : quatTrd (carayolDiagEmbE D _ w) = algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (quatTrd w) := by
    rcases w with ⟨_, _, _, _⟩; simp [quatTrd, carayolDiagEmbE, quatMap, map_ofNat]
  have h_tr (u : New.𝔸f ℚ) (z : cmCompositum F d) : New.ψf (cmCompositum F d) (New.finAdeleIncl ℚ _ u * algebraMap _ (New.𝔸f _) z) =
      New.ψf ℚ (u * algebraMap ℚ (New.𝔸f ℚ) (Algebra.trace ℚ (cmCompositum F d) z)) :=
    New.denseRange_algebraMap_finAdele.eq (fun q : ℚ ↦ by
      dsimp only [Function.comp_def, Pi.mul_apply, id_eq]
      rw [New.adeleMap_algebraMap, ← map_mul, New.ψf_coe, ← map_mul, New.ψf_coe, Algebra.trace_self_apply, ← Algebra.smul_def, map_smul, smul_eq_mul])
      (continuous_ψf'.comp ((New.continuous_adeleMap _).mul continuous_const)) (continuous_ψf'.comp (continuous_id.mul continuous_const)) u
  change New.ψf (cmCompositum F d) _ = 1 ↔ _
  rw [h_inner, map_nsmul, hcm, hdiag, nsmul_eq_mul, mul_left_comm, ← map_natCast (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))),
    ← map_mul, h_tr, show (N₀ : cmCompositum F d) = (N₀ : ℚ) • (1 : cmCompositum F d) by simp, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  let r : ℚ := (N₀ : ℚ) * carayolBetaForm α β.val a y
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ New.ψf_eq_one_of_mem (mul_mem (ε⁻¹ : (New.Ô ℚ)ˣ).val.property (by
    change algebraMap ℚ (New.𝔸f ℚ) r ∈ _; dsimp only [r]; rw [hm, map_intCast]; exact intCast_mem (New.Ô ℚ) m))⟩
  let zA : New.𝔸f ℚ := e_inv * algebraMap ℚ (New.𝔸f ℚ) r; obtain ⟨q, hq⟩ := New.exists_sub_mem_Ô zA
  have hfq : Real.fourierChar (q : ℝ) = 1 := by
    rw [← Algebra.trace_self_apply q, ← New.ψf_coe]
    have hsub : New.ψf ℚ (zA - algebraMap ℚ (New.𝔸f ℚ) q) = 1 := New.ψf_eq_one_of_mem hq
    have hza : New.ψf ℚ zA = 1 := h
    rwa [AddChar.map_sub_eq_div, hza, one_div, inv_eq_one] at hsub
  obtain ⟨m, hm⟩ := Real.fourierChar_eq_one_iff.mp hfq
  have hz_mem : zA ∈ New.Ô ℚ := by
    have hq_mem : algebraMap ℚ (New.𝔸f ℚ) q ∈ New.Ô ℚ := by
      rw [show q = (m : ℚ) from by exact_mod_cast hm, map_intCast]; exact intCast_mem (New.Ô ℚ) m
    simpa only [sub_add_cancel] using add_mem hq hq_mem
  have heq : (ε.val : New.𝔸f ℚ) * zA = algebraMap ℚ (New.𝔸f ℚ) r := by
    simp only [zA, e_inv, ← mul_assoc]; rw [show (ε.val : New.𝔸f ℚ) * ((ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1 from by
      change ((ε * ε⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) = 1; simp, one_mul]
  obtain ⟨m', hm'⟩ := IsIntegrallyClosed.isIntegral_iff.mp (New.algebraMap_mem_Ô.mp (heq ▸ mul_mem ε.val.property hz_mem))
  exact ⟨m', hm'.symm⟩

lemma carayolFrameLevel_equiv_adelic {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ m : ℕ)
    (hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, carayolAdelicPairing α u (N₁ • v) = 1)
    (f : CarayolSignedFrame d e₀) (L_m : Submodule ℤ (carayolAlg D (cmCompositum F d)))
    (hL_m : ∀ y, y ∈ L_m ↔ (m : ℤ) • y ∈ carayolFrameDualLat 𝒪 d α Q b N₁ f) :
    let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
    let ℳ_m := carayolAdelicDualLat' 𝒪 d α Q b N₁ m
    ∃ (e : (L_m ⧸ (carayolSelfDualFrameLat 𝒪 d α Q b f.x).comap L_m.subtype) ≃+ (ℳ_m ⧸ ℳ.comap ℳ_m.subtype))
      (hmem : ∀ y : L_m, carayolDiagEmbE D (cmCompositum F d) y.1 * f.x.val ∈ ℳ_m),
      ∀ y : L_m, e (QuotientAddGroup.mk y) = QuotientAddGroup.mk ⟨carayolDiagEmbE D (cmCompositum F d) y.1 * f.x.val, hmem y⟩ := by
  intro ℳ ℳ_m
  have hdom : Continuous (QuaternionAlgebra.equivTuple
      (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d))) D.a) 0
      (((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp (algebraMap F (cmCompositum F d))) D.b) :
      carayolAdelicAlg D (cmCompositum F d) → Fin 4 → New.𝔸f (cmCompositum F d)) := continuous_induced_dom
  have hsub_c (w : carayolAdelicAlg D (cmCompositum F d)) : Continuous (fun z : carayolAdelicAlg D (cmCompositum F d) ↦ z - w) :=
    continuous_induced_rng.mpr (continuous_pi fun i ↦ by
      fin_cases i <;> [exact ((continuous_apply 0).comp hdom).sub continuous_const;
        exact ((continuous_apply 1).comp hdom).sub continuous_const;
        exact ((continuous_apply 2).comp hdom).sub continuous_const;
        exact ((continuous_apply 3).comp hdom).sub continuous_const])
  have hd0 := denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := cmCompositum F d) f.x
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b f.x).1
  have hmem (y : L_m) : carayolDiagEmbE D (cmCompositum F d) y.1 * f.x.val ∈ ℳ_m := by
    intro u hu; by_contra hne; let v := N₁ • ((m : ℤ) • (carayolDiagEmbE D (cmCompositum F d) y.1 * f.x.val))
    let c := carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * carayolStarAdelic v * carayolDiagEmbE D (cmCompositum F d) α.val
    have heq : (fun u' ↦ quatTrd (u' * carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d) * carayolStarAdelic v * carayolDiagEmbE D (cmCompositum F d) α.val)) =
        fun u' ↦ 2 * (u' * c).re := by funext u'; simp [quatTrd, c, mul_assoc]
    have hpc : Continuous (fun u' ↦ carayolAdelicPairing α u' v) := continuous_ψf'.comp (by
      rw [heq]; exact continuous_const.mul (((continuous_apply 0).comp hdom).comp (continuous_carayolAdelicAlg_mul_right' c)))
    obtain ⟨a, haM, hane⟩ := hd0.exists_mem_open (hℳ_open.inter (isClosed_singleton.isOpen_compl.preimage hpc)) ⟨u, hu, hne⟩
    exact hane <| by
      have h := (carayolAdelicPairing_frame_iff' α f.isFrame N₁ a ((m : ℤ) • y.1)).mpr (((hL_m y.1).mp y.2) a haM)
      rwa [map_zsmul, smul_mul_assoc] at h
  let φ : L_m →+ ℳ_m ⧸ ℳ.comap ℳ_m.subtype :=
    { toFun y := QuotientAddGroup.mk ⟨carayolDiagEmbE D (cmCompositum F d) y.1 * f.x.val, hmem y⟩
      map_zero' := by change QuotientAddGroup.mk _ = (0 : ℳ_m ⧸ ℳ.comap ℳ_m.subtype); rw [QuotientAddGroup.eq_zero_iff]; change _ ∈ ℳ; simp [ℳ.zero_mem]
      map_add' y₁ y₂ := QuotientAddGroup.eq.mpr (by
        change -(carayolDiagEmbE D (cmCompositum F d) (y₁ + y₂).1 * f.x.val) + (carayolDiagEmbE D (cmCompositum F d) y₁.1 * f.x.val + carayolDiagEmbE D (cmCompositum F d) y₂.1 * f.x.val) ∈ ℳ
        rw [Submodule.coe_add, map_add, add_mul, neg_add_cancel]; exact ℳ.zero_mem) }
  have hsurj : Function.Surjective φ := fun q ↦ QuotientAddGroup.induction_on q fun w ↦ by
    obtain ⟨y, hyM⟩ := hd0.exists_mem_open (hℳ_open.preimage (hsub_c w.1)) ⟨w.1, by change w.1 - w.1 ∈ ℳ; rw [sub_self]; exact ℳ.zero_mem⟩
    have hy_in : y ∈ L_m := (hL_m y).mpr fun a ha ↦ (carayolAdelicPairing_frame_iff' α f.isFrame N₁ a ((m : ℤ) • y)).mp <| by
      have hm_sub : (m : ℤ) • (carayolDiagEmbE D (cmCompositum F d) y * f.x.val) - (m : ℤ) • w.1 ∈ ℳ := by rw [← smul_sub]; exact ℳ.zsmul_mem hyM (m : ℤ)
      have hm_mem : (m : ℤ) • (carayolDiagEmbE D (cmCompositum F d) y * f.x.val) ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ 1 := by
        rw [← sub_add_cancel ((m : ℤ) • (carayolDiagEmbE D (cmCompositum F d) y * f.x.val)) ((m : ℤ) • w.1)]
        exact (carayolAdelicDualLat' 𝒪 d α Q b N₁ 1).add_mem
          (fun u hu ↦ by rw [Nat.cast_one, one_zsmul]; exact hN₁ u hu _ hm_sub)
          (fun u hu ↦ by rw [Nat.cast_one, one_zsmul]; exact w.2 u hu)
      have h := hm_mem (carayolDiagEmbE D (cmCompositum F d) a * f.x.val) ha
      rwa [Nat.cast_one, one_zsmul, ← smul_mul_assoc, ← map_zsmul] at h
    exact ⟨⟨y, hy_in⟩, QuotientAddGroup.eq.mpr (by
      have h : -(carayolDiagEmbE D (cmCompositum F d) y * f.x.val - w.1) ∈ ℳ := ℳ.neg_mem hyM
      rwa [neg_sub, ← neg_add_eq_sub] at h)⟩
  have hker : φ.ker = ((carayolSelfDualFrameLat 𝒪 d α Q b f.x).comap L_m.subtype).toAddSubgroup := by
    ext ⟨y, hy⟩; change (QuotientAddGroup.mk _ : ℳ_m ⧸ ℳ.comap ℳ_m.subtype) = 0 ↔ _; rw [QuotientAddGroup.eq_zero_iff]; rfl
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj),
    hmem, fun _ ↦ rfl⟩

/-- Strong approximation modulo `carayolSelfDualAdelicLat`: for every signed frame `f` and
adelic quaternion `a`, there is a global `y : carayolAlg D E_d` with `diag(y) * f.x - a ∈ ℳ`. -/
lemma exists_carayol_adelic_approx {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (f : CarayolSignedFrame d e₀) (a : carayolAdelicAlg D (cmCompositum F d)) :
    ∃ y : carayolAlg D (cmCompositum F d),
      carayolDiagEmbE D (cmCompositum F d) y * f.x.val - a ∈
        carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have hdom : Continuous (QuaternionAlgebra.equivTuple
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
      (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b) :
      carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
  have hsub_c : Continuous (fun z : carayolAdelicAlg D E ↦ z - a) :=
    continuous_induced_rng.mpr (continuous_pi fun i ↦ by
      fin_cases i <;> [exact ((continuous_apply 0).comp hdom).sub continuous_const;
        exact ((continuous_apply 1).comp hdom).sub continuous_const;
        exact ((continuous_apply 2).comp hdom).sub continuous_const;
        exact ((continuous_apply 3).comp hdom).sub continuous_const])
  have hd0 := denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := E) f.x
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b f.x).1
  exact hd0.exists_mem_open (hℳ_open.preimage hsub_c) ⟨a, by change a - a ∈ ℳ; rw [sub_self]; exact ℳ.zero_mem⟩

/-- Adelic compatibility data linking the base theta family to `CarayolSimilCurve`. -/
structure CarayolBaseAdelicCompat {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (N₁ r i_cut : ℕ) (fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀)
    {LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F)}
    (B : ∀ n, New.ThetaTori.LatticeForm (LOf n))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ carayolBaseDualQuot 𝒪 d α Q b N₁)
    (pt : (carayolSimilAdelic D d × UpperHalfPlane) →
      carayolLevelQuot 𝒪 d α Q b N₁ r i_cut → carayolTangentSpace F) where
  hN₁ : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d α Q b,
    carayolAdelicPairing α u (N₁ • v) = 1
  y_g : carayolSimilAdelic D d → carayolLevelQuot 𝒪 d α Q b N₁ r i_cut →
    carayolAlg D (cmCompositum F d)
  hpt_eq : ∀ n a, pt n a = carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a)
  hy_g_adelic : ∀ g a, carayolDiagEmbE D (cmCompositum F d) (y_g g a) * (fOf g).x.val -
    carayolDiagEmbE D (cmCompositum F d) a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d α Q b
  heT_lift : ∀ n (x : (B n).dualLattice), ∃ y : carayolAlg D (cmCompositum F d),
    carayolBetaPeriodMap (fOf n.1) n.2 y = x.1 ∧
    carayolDiagEmbE D (cmCompositum F d) y * (fOf n.1).x.val -
      carayolDiagEmbE D (cmCompositum F d) (eT n (QuotientAddGroup.mk x)).out.1 ∈
        carayolSelfDualAdelicLat 𝒪 d α Q b

end Lib.HilbertGalois.Carayol
