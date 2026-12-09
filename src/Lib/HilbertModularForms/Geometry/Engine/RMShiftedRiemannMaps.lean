module

public import Lib.HilbertModularForms.Geometry.Engine.RMEvenPadding
public import Lib.HilbertModularForms.Geometry.Engine.RMFamilyMaps
public import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionShift
import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
import Lib.HilbertModularForms.Geometry.Engine.RMShiftedRiemann
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.MorphismProperty

/-! Shifted-theta Riemann maps, addition, `𝓞_F`-action, and parallelogram law. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
  New.LineBundle New.PointFn New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
  {n r : ℕ} (hn : Odd n) (hr : Odd r) [Fintype (RMLevelIndex P e (r * r * n))]

include p0 he hn hr

private theorem isLocalCombination_rmShiftedRiemann
    {S : Scheme.{0}} {L K κ : Type} [Fintype K] {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F} {δ : κ → RMTwoTorsionIndex P}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmShiftedThetaCoord P e n r (τ i) (δ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {A : Over S} {eA : ∀ i : κ, RMComplexSpace F → (Over.mk (η i) ⟶ A)}
    {p q : Bool ⊕ K → 𝓞 F × 𝓞 F} (hp : IsRMRiemannTuple r p) (hq : IsRMRiemannTuple r q)
    (heven : ∃ u : 𝓞 F, ∑ l, (p l).1 - ∑ l, (q l).1 = (2 : 𝓞 F) * u)
    (hq_inl : ∀ b : Bool, q (.inl b) = (1, 0)) :
    IsLocalCombination (RMLevelIndex P e (r * r * n))
      (fun s : (κ × RMComplexSpace F) × RMComplexSpace F ↦
        (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left)
      (fun s μ ↦ rmShiftedThetaProduct P e n r (τ s.1.1) (δ s.1.1) (rmDoubledCoeffs p q) μ s.1.2 s.2)
      (fun s μ ↦ rmShiftedThetaProduct P e n r (τ s.1.1) (δ s.1.1) (rmDoubledCoeffs q p) μ s.1.2 s.2) := by
  intro μ t
  let T := RMLevelIndex P e (r * r * n)
  let k : T := ∑ l : Bool ⊕ K, rmLevelIndexSmul P e (r * r * n) (p l).1 (μ (.inr l)) -
    ∑ l : K, rmLevelIndexSmul P e (r * r * n) (q (.inr l)).1 (μ (.inl (.inr l)))
  obtain ⟨o, ho, -, ho_sub⟩ := h_index ((A ⊗ A).hom t) k
  let ν : Bool ⊕ K → T := Sum.elim (fun b ↦ cond b (k - o) o) (μ ∘ .inl ∘ .inr)
  let μ' (s : T) := Sum.elim (fun l ↦ μ (.inr l) - rmLevelIndexSmul P e (r * r * n) (p l).1 s)
    (fun l ↦ ν l + rmLevelIndexSmul P e (r * r * n) (q l).1 s)
  let coeffN : ℕ := (r * n) ^ Module.finrank ℚ F * polDegree P e
  have hT_card : IsUnit (Fintype.card T : R) := by rwa [← Nat.card_eq_fintype_card]
  let τs : Γ(S, ⊤) :=
    (coeffN : Γ(S, ⊤)) * ↑(hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).unit⁻¹
  let U : S.Opens := (c (ι 0)).opens o ⊓ (c (ι 0)).opens (k - o)
  let rfn : PointFn S := ofSection τs * (c (ι 0)).transition o (μ (.inl (.inl true))) *
    (c (ι 0)).transition (k - o) (μ (.inl (.inl false)))
  have hrfn : IsRegularOn rfn U :=
    (((isRegularOn_ofSection τs).mul ((hc (ι 0)).isRegularOn_transition o _)).mul
      ((hc (ι 0)).isRegularOn_transition (k - o) _)).mono
      (le_inf (le_inf le_top inf_le_left) inf_le_right)
  refine ⟨(A ⊗ A).hom ⁻¹ᵁ U, ⟨ho 0 o (zero_add o), ho_sub 0 (k - o) (zero_add _)⟩,
    μ', rfn.pull (A ⊗ A).hom, hrfn.pull (A ⊗ A).hom, fun s hs ↦ ?_⟩
  have h_base : (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left ≫ (A ⊗ A).hom = η s.1.1 := Over.w _
  rw [landsIn_preimage, h_base] at hs
  obtain ⟨hi1, hi2⟩ := landsIn_inf.1 hs
  let i := s.1.1; let y := s.1.2; let z := s.2
  let θ := rmShiftedThetaCoord P e n r (τ i) (δ i)
  have ho_u : IsUnit (θ o 0) := ((hx0 i).landsIn_iff_isUnit o).1 hi1
  have hsub_u : IsUnit (θ (k - o) 0) := ((hx0 i).landsIn_iff_isUnit (k - o)).1 hi2
  have hT_u : IsUnit (Fintype.card T : ℂ) := by
    simpa only [map_natCast] using (hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).map
      (evalSection (η i) landsIn_top).hom
  have h_tau : (Fintype.card T : ℂ) * ofSection τs (.of ℂ) (η i) = (coeffN : ℂ) := by
    rw [ofSection_eq landsIn_top, map_mul, map_natCast, mul_left_comm]
    have hinv : (Fintype.card T : ℂ) * (evalSection (η i) landsIn_top)
        ↑(hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).unit⁻¹ = 1 := by
      rw [← map_natCast (evalSection (η i) landsIn_top).hom,
        ← map_natCast ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom, ← map_mul,
        (hT_card.map ((Scheme.ΓSpecIso R).inv ≫ π.appTop).hom).mul_val_inv, map_one]
    rw [hinv, mul_one]
  have h1 := (hx0 i).transition_mul_eq ho_u (μ (.inl (.inl true)))
  have h2 := (hx0 i).transition_mul_eq hsub_u (μ (.inl (.inl false)))
  have hsum : ∑ l : Bool ⊕ K, rmLevelIndexSmul P e (r * r * n) (p l).1 (μ (.inr l)) =
      ∑ l : Bool ⊕ K, rmLevelIndexSmul P e (r * r * n) (q l).1 (ν l) := by
    simp [ν, hq_inl, rmLevelIndexSmul_one, k]
  have h_riemann := rmShiftedRiemann_evenPad P he hn hr (τ i) (δ i) hp.1 hp.2 hq.1 hq.2 heven hsum y z
  have hrm0 (u : RMComplexSpace F) : rmIntAction (0 : 𝓞 F) u = 0 := by ext w; simp [rmIntAction]
  have h_prod_pq : rmShiftedThetaProduct P e n r (τ i) (δ i) (rmDoubledCoeffs p q) μ y z *
        (θ o 0 * θ (k - o) 0) =
      (θ (μ (.inl (.inl true))) 0 * θ (μ (.inl (.inl false))) 0) *
        (rmShiftedThetaProduct P e n r (τ i) (δ i) q ν y 0 *
          rmShiftedThetaProduct P e n r (τ i) (δ i) p (μ ∘ .inr) y z) := by
    simp only [rmShiftedThetaProduct, rmDoubledCoeffs, Fintype.prod_sum_type, Fintype.prod_bool,
      Sum.elim_inl, Sum.elim_inr, ν, hq_inl, hrm0, map_zero, zero_add, Bool.cond_true,
      Bool.cond_false, Function.comp_apply, θ]; ring
  have h_prod_qp (s' : T) :
      rmShiftedThetaProduct P e n r (τ i) (δ i) (rmDoubledCoeffs q p) (μ' s') y z =
      rmShiftedThetaProduct P e n r (τ i) (δ i) p
          (fun l ↦ μ (.inr l) - rmLevelIndexSmul P e (r * r * n) (p l).1 s') y 0 *
        rmShiftedThetaProduct P e n r (τ i) (δ i) q
          (fun l ↦ ν l + rmLevelIndexSmul P e (r * r * n) (q l).1 s') y z := by
    simp only [rmShiftedThetaProduct, rmDoubledCoeffs, μ', Fintype.prod_sum_type,
      Sum.elim_inl, Sum.elim_inr, hrm0, map_zero, zero_add]
  have h_nz : (Fintype.card T : ℂ) * (θ o 0 * θ (k - o) 0) ≠ 0 :=
    mul_ne_zero hT_u.ne_zero (mul_ne_zero ho_u.ne_zero hsub_u.ne_zero)
  apply mul_left_cancel₀ h_nz
  simpa [↓Over.w] using show (Fintype.card T : ℂ) * (θ o 0 * θ (k - o) 0) *
      (rfn (.of ℂ) (η i) *
        ∑ s' : T, rmShiftedThetaProduct P e n r (τ i) (δ i) (rmDoubledCoeffs q p) (μ' s') y z) =
      (Fintype.card T : ℂ) * (θ o 0 * θ (k - o) 0) *
        rmShiftedThetaProduct P e n r (τ i) (δ i) (rmDoubledCoeffs p q) μ y z from by
    have h_lhs :
        (Fintype.card T : ℂ) * (θ o 0 * θ (k - o) 0) *
          (rfn (.of ℂ) (η i) *
            ∑ s' : T, rmShiftedThetaProduct P e n r (τ i) (δ i) (rmDoubledCoeffs q p) (μ' s') y z) =
        (θ (μ (.inl (.inl true))) 0 * θ (μ (.inl (.inl false))) 0) *
          ((Fintype.card T : ℂ) * rmShiftedThetaProduct P e n r (τ i) (δ i) q ν y 0 *
            rmShiftedThetaProduct P e n r (τ i) (δ i) p (μ ∘ .inr) y z) := by
      calc _ = ((Fintype.card T : ℂ) * ofSection τs (.of ℂ) (η i)) *
            ((c (ι 0)).transition o (μ (.inl (.inl true))) (.of ℂ) (η i) * θ o 0 *
              ((c (ι 0)).transition (k - o) (μ (.inl (.inl false))) (.of ℂ) (η i) * θ (k - o) 0)) *
            ∑ s' : T, rmShiftedThetaProduct P e n r (τ i) (δ i) (rmDoubledCoeffs q p) (μ' s') y z := by
            dsimp only [rfn, Pi.mul_apply]; ring
        _ = (θ (μ (.inl (.inl true))) 0 * θ (μ (.inl (.inl false))) 0) * ((coeffN : ℂ) *
            ∑ s' : T, rmShiftedThetaProduct P e n r (τ i) (δ i) p
                (fun l ↦ μ (.inr l) - rmLevelIndexSmul P e (r * r * n) (p l).1 s') y 0 *
              rmShiftedThetaProduct P e n r (τ i) (δ i) q
                (fun l ↦ ν l + rmLevelIndexSmul P e (r * r * n) (q l).1 s') y z) := by
            rw [h_tau, h1, h2]; simp_rw [h_prod_qp]; ring
        _ = _ := by rw [← h_riemann]; rfl
    rw [h_lhs]; linear_combination -((Fintype.card T : ℂ) * h_prod_pq)

theorem exists_maps_and_picClass_of_rmShiftedRiemann
    {S : Scheme.{0}} {L K κ : Type} [Fintype K] {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F} {δ : κ → RMTwoTorsionIndex P}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmShiftedThetaCoord P e n r (τ i) (δ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {p q : Bool ⊕ K → 𝓞 F × 𝓞 F} (hp : IsRMRiemannTuple r p) (hq : IsRMRiemannTuple r q)
    (heven : ∃ u : 𝓞 F, ∑ l, (p l).1 - ∑ l, (q l).1 = (2 : 𝓞 F) * u)
    (hp_inl : ∀ b : Bool, p (.inl b) = (1, 0)) (hq_inl : ∀ b : Bool, q (.inl b) = (1, 0))
    {A : Over S} {N : LineBundle A.left (RMLevelIndex P e (r * r * n))}
    (hN : N.IsProjEmbedding A.hom)
    {eA : ∀ i : κ, RMComplexSpace F → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA i z).left (fun s ↦ rmShiftedThetaCoord P e n r (τ i) (δ i) s z))
    (he_pairs : IsSeparatingFamily fun s : (κ × RMComplexSpace F) × RMComplexSpace F ↦
      (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left)
    (ψ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → (A ⊗ A ⟶ A))
    (hψ : ∀ (l : (Bool ⊕ K) ⊕ (Bool ⊕ K)) (i : κ) (y z : RMComplexSpace F),
      lift (eA i z) (eA i y) ≫ ψ l =
        eA i (rmIntAction (rmDoubledCoeffs q p l).1 z +
          rmIntAction (rmDoubledCoeffs q p l).2 y)) :
    ∃ G : (Bool ⊕ K) ⊕ (Bool ⊕ K) → (A ⊗ A ⟶ A),
      (∀ (l : (Bool ⊕ K) ⊕ (Bool ⊕ K)) (i : κ) (y z : RMComplexSpace F),
        lift (eA i z) (eA i y) ≫ G l =
          eA i (rmIntAction (rmDoubledCoeffs p q l).1 z +
            rmIntAction (rmDoubledCoeffs p q l).2 y)) ∧
      (LineBundle.pi fun l ↦ N.pull (G l).left).picClass =
        (LineBundle.pi fun l ↦ N.pull (ψ l).left).picClass := by
  classical
  have h_proper : IsProper A.hom := hN.isProper
  let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over S) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms :=
    inferInstanceAs <| (MProp.overObj (X := S)).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := S)).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := .mk' <| by
    rintro _ ⟨G, hG⟩
    have : HasLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)) :=
      Limits.hasLimit_of_iso (Limits.diagramIsoPair G)
    have h_pb := Over.isPullback_of_binaryFan_isLimit _
      (Limits.limit.isLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)))
    have h_mem := MorphismProperty.comp_mem @IsProper _ _
      (MorphismProperty.of_isPullback h_pb (hG ⟨.left⟩)) (hG ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair G)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  have _ : IsProper (∏ᶜ fun _ : (Bool ⊕ K) ⊕ (Bool ⊕ K) ↦ A).hom :=
    Q.prop_product fun _ ↦ h_proper
  let comb (a : 𝓞 F × 𝓞 F) (z y : RMComplexSpace F) : RMComplexSpace F :=
    rmIntAction a.1 z + rmIntAction a.2 y
  have hψ_coords (s : (κ × RMComplexSpace F) × RMComplexSpace F) (l : (Bool ⊕ K) ⊕ (Bool ⊕ K)) :
      (N.pull (ψ l).left).IsHomogeneousCoords (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left
        fun k : RMLevelIndex P e (r * r * n) ↦ rmShiftedThetaCoord P e n r (τ s.1.1) (δ s.1.1) k
          (comb (rmDoubledCoeffs q p l) s.2 s.1.2) := by
    rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, hψ]
    exact he_coords s.1.1 _
  have heven' : ∃ u : 𝓞 F, ∑ l, (q l).1 - ∑ l, (p l).1 = (2 : 𝓞 F) * u :=
    let ⟨u, hu⟩ := heven; ⟨-u, by linear_combination -hu⟩
  have h12 := isLocalCombination_rmShiftedRiemann P he hn hr π hT hc hx0 h_index
    (A := A) (eA := eA) hp hq heven hq_inl
  have h21 := isLocalCombination_rmShiftedRiemann P he hn hr π hT hc hx0 h_index
    (A := A) (eA := eA) hq hp heven' hp_inl
  obtain ⟨M, hM, hM_coords, hM_class⟩ :=
    exists_isLinearSystem he_pairs (.pi fun l ↦ hN.isLinearSystem.pull _)
      (fun s ↦ .pi (hψ_coords s)) h12 h21
  obtain ⟨G, hG, hG_pull⟩ := he_pairs.exists_map_of_coords
    (p := fun s ↦ Pi.lift fun l ↦
      eA s.1.1 (comb (rmDoubledCoeffs p q l) s.2 s.1.2))
    hM (isProjEmbedding_pi (Pi.π _) (fun _ ↦ hN) (Pi.hom_ext _ _)) hM_coords
    fun s ↦ by
      let z (l : (Bool ⊕ K) ⊕ (Bool ⊕ K)) := comb (rmDoubledCoeffs p q l) s.2 s.1.2
      refine IsHomogeneousCoords.pi (A := .of ℂ)
        (v := fun l k ↦ rmShiftedThetaCoord P e n r (τ s.1.1) (δ s.1.1) k (z l)) fun l ↦ ?_
      simpa [← Over.comp_left, IsHomogeneousCoords.pull_iff] using he_coords s.1.1 (z l)
  refine ⟨fun l ↦ G ≫ Pi.π _ l, fun l i y z ↦ ?_, ?_⟩
  · rw [← Category.assoc, hG ((i, y), z), Pi.lift_comp_π]
  · rw [← hM_class, ← hG_pull]
    simp [← pull_comp, pull_pi]

theorem exists_rmShifted_add_and_intAction
    (hr3 : 3 ≤ r) (hpad : RMHasEvenPadding F r 1)
    {S : Scheme.{0}} {L κ : Type} {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F} {δ : κ → RMTwoTorsionIndex P}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmShiftedThetaCoord P e n r (τ i) (δ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {A : Over S} {N : LineBundle A.left (RMLevelIndex P e (r * r * n))}
    (hN : N.IsProjEmbedding A.hom)
    {eA : ∀ i : κ, RMComplexSpace F → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA i z).left (fun s ↦ rmShiftedThetaCoord P e n r (τ i) (δ i) s z))
    (he_pairs : IsSeparatingFamily fun s : (κ × RMComplexSpace F) × RMComplexSpace F ↦
      (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left)
    {o : 𝟙_ (Over S) ⟶ A} (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = eA i 0) :
    (∃ add : A ⊗ A ⟶ A,
      ∀ (i : κ) (y z : RMComplexSpace F), eA i (y + z) = lift (eA i y) (eA i z) ≫ add) ∧
    ∀ d : 𝓞 F, ∃ f : A ⟶ A,
      ∀ (i : κ) (z : RMComplexSpace F), eA i z ≫ f = eA i (rmIntAction d z) := by
  classical
  have h0 (z : RMComplexSpace F) : rmIntAction (0 : 𝓞 F) z = 0 := by ext w; simp [rmIntAction]
  have h1 (z : RMComplexSpace F) : rmIntAction (1 : 𝓞 F) z = z := by ext w; simp [rmIntAction]
  have hneg1 (z : RMComplexSpace F) : rmIntAction (-1 : 𝓞 F) z = -z := by ext w; simp [rmIntAction]
  obtain ⟨a, ha_span, ha, heven_a⟩ := hpad
  have h_tuple : IsRMRiemannTuple r (rmPaddingTuple a (-1)) :=
    isRMRiemannTuple_rmPaddingTuple (by simpa using ha)
  let ψ (q : 𝓞 F × 𝓞 F) : A ⊗ A ⟶ A :=
    if q.1 = 1 then fst A A else if q.2 = 1 then snd A A else toUnit _ ≫ o
  let b := rmDoubledCoeffs (rmPaddingTuple (1 : Fin (r - 3) → 𝓞 F) 0) (rmPaddingTuple a (-1))
  have hψ : ∀ l i y z, lift (eA i z) (eA i y) ≫ ψ (b l) =
      eA i (rmIntAction (b l).1 z + rmIntAction (b l).2 y) := by
    intro l i y z
    rcases l with (_ | ⟨⟨⟩ | ⟨⟩⟩ | _) | (_ | ⟨⟨⟩ | ⟨⟩⟩ | _) <;>
      simp [b, rmDoubledCoeffs, rmPaddingTuple, ψ, h0, h1, ← Category.assoc,
        toUnit_unique (lift (eA i z) (eA i y) ≫ toUnit _) (toUnit _), ho]
  obtain ⟨G, hG, -⟩ := exists_maps_and_picClass_of_rmShiftedRiemann P he hn hr π hT hc hx0
    h_index h_tuple (isRMRiemannTuple_rmPaddingTuple_one_zero hr3)
    (rmPaddingTuple_sum_sub_even heven_a) (rmPaddingTuple_inl a _)
    (rmPaddingTuple_inl 1 0) hN he_coords he_pairs (fun l ↦ ψ (b l)) hψ
  refine ⟨⟨G (.inr (.inr (.inl true))), fun i y z ↦ ?_⟩, fun d ↦ ?_⟩
  · simp [hG, h1, rmDoubledCoeffs, rmPaddingTuple]
  · have h_sub (i : κ) (y z : RMComplexSpace F) :
        lift (eA i z) (eA i y) ≫ G (.inr (.inr (.inl false))) = eA i (y - z) := by
      simp [hG, h1, hneg1, sub_eq_neg_add, rmDoubledCoeffs, rmPaddingTuple]
    have h_act (l : Fin (r - 3)) (i : κ) (z : RMComplexSpace F) :
        eA i z ≫ lift (𝟙 A) (𝟙 A) ≫ G (.inr (.inr (.inr l))) = eA i (rmIntAction (a l) z) := by
      simp [hG, h0, ← Category.assoc, rmDoubledCoeffs, rmPaddingTuple]
    let Q : Set (𝓞 F) := {d | ∃ f : A ⟶ A, ∀ i z, eA i z ≫ f = eA i (rmIntAction d z)}
    have hQ_sub : ∀ d ∈ Q, ∀ d' ∈ Q, d + -d' ∈ Q := by
      rintro d ⟨f, hf⟩ d' ⟨f', hf'⟩
      refine ⟨lift f' f ≫ G (.inr (.inr (.inl false))), fun i z ↦ ?_⟩
      have hsub_act : rmIntAction d z - rmIntAction d' z = rmIntAction (d - d') z := by
        ext w; simp [rmIntAction, sub_smul]
      rw [← Category.assoc, comp_lift, hf', hf, h_sub, hsub_act, ← sub_eq_add_neg]
    let O : AddSubgroup (𝓞 F) := .ofSub Q ⟨1, 𝟙 A, by simp [h1]⟩ hQ_sub
    have h_le : Submodule.span ℤ (Set.range a) ≤ O.toIntSubmodule :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun l ↦ ⟨_, h_act l⟩)
    exact ha_span.ge.trans h_le Submodule.mem_top

theorem rmShifted_parallelogramLaw_picClass
    (hr3 : 3 ≤ r) (hpad : RMHasEvenPadding F r 1)
    {S : Scheme.{0}} {L κ : Type} {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F} {δ : κ → RMTwoTorsionIndex P}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmShiftedThetaCoord P e n r (τ i) (δ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {A : Over S} [IsAbelianScheme A] [ModuleObj (𝓞 F) A]
    {N : LineBundle A.left (RMLevelIndex P e (r * r * n))} (hN : N.IsProjEmbedding A.hom)
    {eA : ∀ i : κ, RMComplexSpace F → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA i z).left (fun s ↦ rmShiftedThetaCoord P e n r (τ i) (δ i) s z))
    (he_add : ∀ (i : κ) (y z : RMComplexSpace F), eA i (y + z) = eA i y + eA i z)
    (he_smul : ∀ (i : κ) (d : 𝓞 F) (z : RMComplexSpace F), eA i (rmIntAction d z) = d • eA i z)
    (he_pairs : IsSeparatingFamily fun s : (κ × RMComplexSpace F) × RMComplexSpace F ↦
      (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left) :
    N.picClass.ParallelogramLaw := by
  have h_proper : IsProper A.hom := hN.isProper
  obtain ⟨a, -, ha, heven_a⟩ := hpad
  have h_riemann (d : 𝓞 F) (hd : d * d = 1)
      (hd_even : ∃ u : 𝓞 F, ∑ l, (rmPaddingTuple a d l).1 -
        ∑ l, (rmPaddingTuple (r := r) (1 : Fin (r - 3) → 𝓞 F) 0 l).1 = (2 : 𝓞 F) * u)
      (T : Over S) (y z : T ⟶ A) :
      N.picClass.atPoint (d • y + z) + N.picClass.atPoint (y - d • z) +
          ∑ l : Fin (r - 3), N.picClass.atPoint (a l • y) + N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint z + N.picClass.atPoint (-(d • z)) + N.picClass.atPoint y +
          (r - 3) • N.picClass.atPoint y := by
    let ψ (q : 𝓞 F × 𝓞 F) : A ⊗ A ⟶ A := q.1 • fst A A + q.2 • snd A A
    have hψ (q : 𝓞 F × 𝓞 F) (i : κ) (y' z' : RMComplexSpace F) :
        lift (eA i z') (eA i y') ≫ ψ q = eA i (rmIntAction q.1 z' + rmIntAction q.2 y') := by
      simp [ψ, he_add, he_smul, comp_add]
    obtain ⟨G, hG, hG_class⟩ := exists_maps_and_picClass_of_rmShiftedRiemann P he hn hr π hT hc hx0
      h_index (isRMRiemannTuple_rmPaddingTuple (by simpa [hd] using ha))
      (isRMRiemannTuple_rmPaddingTuple_one_zero hr3) hd_even (rmPaddingTuple_inl a d)
      (rmPaddingTuple_inl 1 0) hN he_coords he_pairs
      (fun l ↦ ψ (rmDoubledCoeffs (rmPaddingTuple 1 0) (rmPaddingTuple a d) l)) fun l ↦ hψ _
    have hGψ (l) : G l = ψ (rmDoubledCoeffs (rmPaddingTuple a d) (rmPaddingTuple 1 0) l) :=
      he_pairs.hom_ext (by simp [hG, hψ])
    have h_lift_ψ (q : 𝓞 F × 𝓞 F) : lift y z ≫ ψ q = q.1 • y + q.2 • z := by
      simp [ψ, comp_add]
    have h_pi {ι : Type} [Fintype ι] (g : ι → (A ⊗ A ⟶ A)) :
        Pic.pull (lift y z).left (LineBundle.pi fun l : ι ↦ N.pull (g l).left).picClass =
          ∑ l : ι, N.picClass.atPoint (lift y z ≫ g l) := by
      simp [-lift_left, ← pull_comp, Pic.atPoint]
    let f (q : 𝓞 F × 𝓞 F) : Pic T.left := N.picClass.atPoint (q.1 • y + q.2 • z)
    have h_sum := congrArg (Pic.pull (lift y z).left) hG_class
    rw [h_pi, h_pi] at h_sum
    simp_rw [hGψ, h_lift_ψ] at h_sum
    have h_cancel {G : Type 1} [AddCommGroup G] (g : 𝓞 F × 𝓞 F → G)
        (h : ∑ l, g (rmDoubledCoeffs (rmPaddingTuple a d) (rmPaddingTuple 1 0) l) =
             ∑ l, g (rmDoubledCoeffs (rmPaddingTuple 1 0) (rmPaddingTuple a d) l)) :
        g (d, 1) + g (1, -d) + ∑ l : Fin (r - 3), g (a l, 0) + g (0, 0) =
          g (0, 1) + g (0, -d) + g (1, 0) + (r - 3) • g (1, 0) := by
      simp [rmDoubledCoeffs, rmPaddingTuple] at h
      linear_combination (norm := abel) h
    simpa only [f, one_smul, zero_smul, add_zero, zero_add, neg_smul, ← sub_eq_add_neg,
      zero_sub] using h_cancel f h_sum
  have heven_one : ∃ u : 𝓞 F, ∑ l, (rmPaddingTuple a (1 : 𝓞 F) l).1 -
      ∑ l, (rmPaddingTuple (r := r) (1 : Fin (r - 3) → 𝓞 F) 0 l).1 = (2 : 𝓞 F) * u := by
    obtain ⟨u, hu⟩ := heven_a
    refine ⟨u, ?_⟩
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, rmPaddingTuple, Sum.elim_inl, Sum.elim_inr,
      Bool.cond_true, Bool.cond_false, Pi.one_apply, Fin.sum_const, nsmul_eq_mul, mul_one]
    linear_combination hu
  intro T y z
  have h_at_zero : N.picClass.atPoint z + N.picClass.atPoint z +
        ∑ l : Fin (r - 3), N.picClass.atPoint (a l • z) + N.picClass.atPoint (0 : T ⟶ A) =
      N.picClass.atPoint (0 : T ⟶ A) + N.picClass.atPoint (0 : T ⟶ A) + N.picClass.atPoint z +
        (r - 3) • N.picClass.atPoint z := by
    simpa only [one_smul, add_zero, smul_zero, sub_zero, neg_zero] using
      h_riemann 1 (mul_one 1) heven_one T z 0
  have h_neg := h_riemann (-1) (by simp) (rmPaddingTuple_sum_sub_even heven_a) T z y
  simp only [neg_smul, one_smul, neg_neg] at h_neg
  have h_par : N.picClass.atPoint (y - z) + N.picClass.atPoint (y + z) +
        2 • N.picClass.atPoint (0 : T ⟶ A) =
      N.picClass.atPoint z + N.picClass.atPoint z + N.picClass.atPoint y + N.picClass.atPoint y := by
    have h_diff : N.picClass.atPoint (-z + y) +
          N.picClass.atPoint (z + y) + 2 • N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint z + N.picClass.atPoint z + N.picClass.atPoint y +
          N.picClass.atPoint y := by
      linear_combination (norm := abel_nf) h_neg - h_at_zero
    simpa [neg_add_eq_sub, add_comm z y] using h_diff
  linear_combination (norm := abel) h_par

end Lib.HilbertModularForms.Geometry.Engine
