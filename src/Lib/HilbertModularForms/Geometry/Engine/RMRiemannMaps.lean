module

public import Lib.HilbertModularForms.Geometry.Engine.RMFamilyMaps
public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannLocalComb

/-!
# Extension of Addition, `𝓞_F`-Action, and the Parallelogram Law on RM Theta Families

CM-free counterpart of `New.Variety.exists_maps_of_riemann_relation`, `exists_add_and_intAction`,
and the parallelogram law of `hasClassLaws_picClass`:
1. `exists_maps_and_picClass_of_rmRiemann`: extends maps `(z, y) ↦ a z + b y` along doubled RM
   Riemann tuples while preserving the Segre Picard class.
2. `exists_rm_add_and_intAction`: using `RMHasPadding F r 1`, extends addition `A ⊗ A ⟶ A` and the
   full `𝓞_F`-action `d ↦ f d : A ⟶ A` from the complex RM tori to `A`.
3. `rm_parallelogramLaw_picClass`: deduces `N.picClass.ParallelogramLaw` on `A` from `d = ±1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.PointFn New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_maps_and_picClass_of_rmRiemann (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    [Fintype (RMLevelIndex P e (r * r * n))]
    {S : Scheme.{0}} {L K κ : Type} [Fintype K] {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmLevelThetaCoord P e n r (τ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {p q : Bool ⊕ K → 𝓞 F × 𝓞 F} (hp : IsRMRiemannTuple r p) (hq : IsRMRiemannTuple r q)
    (hp_inl : ∀ b : Bool, p (.inl b) = (1, 0)) (hq_inl : ∀ b : Bool, q (.inl b) = (1, 0))
    {A : Over S} {N : LineBundle A.left (RMLevelIndex P e (r * r * n))}
    (hN : N.IsProjEmbedding A.hom)
    {eA : ∀ i : κ, RMComplexSpace F → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA i z).left (fun s ↦ rmLevelThetaCoord P e n r (τ i) s z))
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
  have h_bin {X Y : Over S} (hX : IsProper X.hom) (hY : IsProper Y.hom) :
      IsProper (X ⊗ Y).hom :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom Y.hom).flip hY) hX
  have h_iso {X Y : Over S} (eXY : X ≅ Y) (hY : IsProper Y.hom) : IsProper X.hom := by
    have : IsIso eXY.hom.left := ((Over.forget S).mapIso eXY).isIso_hom
    rw [← eXY.hom.w]
    exact MorphismProperty.comp_mem _ eXY.hom.left Y.hom inferInstance hY
  have h_fin : ∀ m : ℕ, IsProper (∏ᶜ fun _ : Fin m ↦ A).hom := by
    intro m
    induction m with
    | zero =>
      let iso0 : (∏ᶜ fun _ : Fin 0 ↦ A) ≅ 𝟙_ (Over S) :=
        { hom := toUnit _
          inv := Pi.lift Fin.elim0
          hom_inv_id := Pi.hom_ext _ _ (fun i ↦ i.elim0)
          inv_hom_id := toUnit_unique _ _ }
      exact h_iso iso0 (TauCeti.AlgebraicGeometry.AbelianScheme.identity S).isProper
    | succ m ih =>
      let isoS : (∏ᶜ fun _ : Fin (m + 1) ↦ A) ≅ A ⊗ (∏ᶜ fun _ : Fin m ↦ A) :=
        { hom := lift (Pi.π _ 0) (Pi.lift fun i : Fin m ↦ Pi.π _ i.succ)
          inv := Pi.lift (Fin.cases (fst _ _) (fun i ↦ snd _ _ ≫ Pi.π _ i))
          hom_inv_id := Pi.hom_ext _ _ (Fin.cases (by simp) fun i ↦ by simp)
          inv_hom_id := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · apply Pi.hom_ext; intro i; simp }
      exact h_iso isoS (h_bin h_proper ih)
  have _ : IsProper (∏ᶜ fun _ : (Bool ⊕ K) ⊕ (Bool ⊕ K) ↦ A).hom := by
    let eqv := (Fintype.equivFin ((Bool ⊕ K) ⊕ (Bool ⊕ K))).symm
    let isoI : (∏ᶜ fun _ : (Bool ⊕ K) ⊕ (Bool ⊕ K) ↦ A) ≅
        (∏ᶜ fun _ : Fin (Fintype.card ((Bool ⊕ K) ⊕ (Bool ⊕ K))) ↦ A) :=
      { hom := Pi.lift fun j ↦ Pi.π _ (eqv j)
        inv := Pi.lift fun i ↦ Pi.π _ (eqv.symm i)
        hom_inv_id := Pi.hom_ext _ _ (fun i ↦ by simp)
        inv_hom_id := Pi.hom_ext _ _ (fun j ↦ by simp) }
    exact h_iso isoI (h_fin _)
  let comb (i : κ) (a : 𝓞 F × 𝓞 F) (z y : RMComplexSpace F) : RMComplexSpace F :=
    rmIntAction a.1 z + rmIntAction a.2 y
  have hψ_coords (s : (κ × RMComplexSpace F) × RMComplexSpace F) (l : (Bool ⊕ K) ⊕ (Bool ⊕ K)) :
      (N.pull (ψ l).left).IsHomogeneousCoords (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left
        fun k : RMLevelIndex P e (r * r * n) ↦ rmLevelThetaCoord P e n r (τ s.1.1) k
          (comb s.1.1 (rmDoubledCoeffs q p l) s.2 s.1.2) := by
    rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, hψ]
    exact he_coords s.1.1 _
  let w (a b : Bool ⊕ K → 𝓞 F × 𝓞 F) (s : (κ × RMComplexSpace F) × RMComplexSpace F)
      (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → RMLevelIndex P e (r * r * n)) : ℂ :=
    rmLevelThetaProduct P e n r (τ s.1.1) (rmDoubledCoeffs a b) μ s.1.2 s.2
  have h12 := isLocalCombination_rmRiemann P he hn hr π hT hc hx0 h_index (A := A) (eA := eA)
    hp hq hq_inl
  have h21 := isLocalCombination_rmRiemann P he hn hr π hT hc hx0 h_index (A := A) (eA := eA)
    hq hp hp_inl
  obtain ⟨M, hM, hM_coords, hM_class⟩ :=
    exists_isLinearSystem he_pairs (.pi fun l ↦ hN.isLinearSystem.pull _)
      (fun s ↦ .pi (hψ_coords s)) h12 h21
  obtain ⟨G, hG, hG_pull⟩ := he_pairs.exists_map_of_coords
    (p := fun s ↦ Pi.lift fun l ↦
      eA s.1.1 (comb s.1.1 (rmDoubledCoeffs p q l) s.2 s.1.2))
    hM (isProjEmbedding_pi (Pi.π _) (fun _ ↦ hN) (Pi.hom_ext _ _)) hM_coords
    fun s ↦ by
      let z (l : (Bool ⊕ K) ⊕ (Bool ⊕ K)) := comb s.1.1 (rmDoubledCoeffs p q l) s.2 s.1.2
      refine IsHomogeneousCoords.pi (A := .of ℂ)
        (v := fun l k ↦ rmLevelThetaCoord P e n r (τ s.1.1) k (z l)) fun l ↦ ?_
      simpa [← Over.comp_left, IsHomogeneousCoords.pull_iff] using he_coords s.1.1 (z l)
  refine ⟨fun l ↦ G ≫ Pi.π _ l, fun l i y z ↦ ?_, ?_⟩
  · rw [← Category.assoc, hG ((i, y), z), Pi.lift_comp_π]
  · rw [← hM_class, ← hG_pull]
    simp [← pull_comp, pull_pi]

theorem exists_rm_add_and_intAction (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) [Fintype (RMLevelIndex P e (r * r * n))]
    {S : Scheme.{0}} {L κ : Type} {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmLevelThetaCoord P e n r (τ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {A : Over S} {N : LineBundle A.left (RMLevelIndex P e (r * r * n))}
    (hN : N.IsProjEmbedding A.hom)
    {eA : ∀ i : κ, RMComplexSpace F → (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA i z).left (fun s ↦ rmLevelThetaCoord P e n r (τ i) s z))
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
  obtain ⟨a, ha_span, ha⟩ := hpad
  have h_tuple : IsRMRiemannTuple r (rmPaddingTuple a (-1)) :=
    isRMRiemannTuple_rmPaddingTuple (by simpa using ha)
  let ψ (q : 𝓞 F × 𝓞 F) : A ⊗ A ⟶ A :=
    if q.1 = 1 then fst A A else if q.2 = 1 then snd A A else toUnit _ ≫ o
  let b := rmDoubledCoeffs (rmPaddingTuple (1 : Fin (r - 3) → 𝓞 F) 0) (rmPaddingTuple a (-1))
  have hψ : ∀ l i y z, lift (eA i z) (eA i y) ≫ ψ (b l) =
      eA i (rmIntAction (b l).1 z + rmIntAction (b l).2 y) := by
    intro l i y z
    have h10 : lift (eA i z) (eA i y) ≫ ψ (1, 0) = eA i (rmIntAction 1 z + rmIntAction 0 y) := by
      simp [ψ, h0, h1]
    have h01 : lift (eA i z) (eA i y) ≫ ψ (0, 1) = eA i (rmIntAction 0 z + rmIntAction 1 y) := by
      simp [ψ, h0, h1]
    have h00 : lift (eA i z) (eA i y) ≫ ψ (0, 0) = eA i (rmIntAction 0 z + rmIntAction 0 y) := by
      simp [ψ, h0, ← Category.assoc,
        toUnit_unique (lift (eA i z) (eA i y) ≫ toUnit _) (toUnit _), ho]
    rcases l with (_ | ⟨⟨⟩ | ⟨⟩⟩ | _) | (_ | ⟨⟨⟩ | ⟨⟩⟩ | _)
    · exact h00
    · exact h01
    · simpa [b, rmDoubledCoeffs, rmPaddingTuple] using h01
    · exact h00
    · exact h10
    · exact h01
    · simpa [b, rmDoubledCoeffs, rmPaddingTuple] using h10
    · exact h10
  obtain ⟨G, hG, -⟩ := exists_maps_and_picClass_of_rmRiemann P he hn hr π hT hc hx0 h_index
    h_tuple (isRMRiemannTuple_rmPaddingTuple_one_zero hr3) (rmPaddingTuple_inl a _)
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

theorem rm_parallelogramLaw_picClass (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) [Fintype (RMLevelIndex P e (r * r * n))]
    {S : Scheme.{0}} {L κ : Type} {ι : RMLevelIndex P e (r * r * n) → L}
    {c : L → LineBundle S (RMLevelIndex P e (r * r * n))}
    {R : CommRingCat.{0}} (π : S ⟶ Spec R)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : R))
    (hc : ∀ ω : L, (c ω).IsLinearSystem)
    {η : κ → (Spec (.of ℂ) ⟶ S)} {τ : κ → HilbertHalfSpace F}
    (hx0 : ∀ i : κ, (c (ι 0)).IsHomogeneousCoords (η i)
      (fun s ↦ rmLevelThetaCoord P e n r (τ i) s 0))
    (h_index : ∀ (t : S) (s : RMLevelIndex P e (r * r * n)),
      ∃ o : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex ι c t o ∧ RMIsNonvanishingIndex ι c t (-o) ∧
          RMIsNonvanishingIndex ι c t (s - o))
    {A : Over S} [AddObj A] [ModuleObj (𝓞 F) A]
    {N : LineBundle A.left (RMLevelIndex P e (r * r * n))} (hN : N.IsProjEmbedding A.hom)
    {eA : ∀ i : κ, RMComplexSpace F →+ (Over.mk (η i) ⟶ A)}
    (he_coords : ∀ (i : κ) (z : RMComplexSpace F),
      N.IsHomogeneousCoords (eA i z).left (fun s ↦ rmLevelThetaCoord P e n r (τ i) s z))
    (he_pairs : IsSeparatingFamily fun s : (κ × RMComplexSpace F) × RMComplexSpace F ↦
      (lift (eA s.1.1 s.2) (eA s.1.1 s.1.2)).left)
    (he_smul : ∀ (d : 𝓞 F) (i : κ) (z : RMComplexSpace F),
      d • eA i z = eA i (rmIntAction d z)) :
    N.picClass.ParallelogramLaw := by
  have h_proper : IsProper A.hom := hN.isProper
  obtain ⟨a, -, ha⟩ := hpad
  have h_riemann (d : 𝓞 F) (hd : d * d = 1) (T : Over S) (y z : T ⟶ A) :
      N.picClass.atPoint (d • y + z) + N.picClass.atPoint (y - d • z) +
          ∑ l : Fin (r - 3), N.picClass.atPoint (a l • y) + N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint z + N.picClass.atPoint (-(d • z)) + N.picClass.atPoint y +
          (r - 3) • N.picClass.atPoint y := by
    let ψ (q : 𝓞 F × 𝓞 F) : A ⊗ A ⟶ A := q.1 • fst A A + q.2 • snd A A
    have hψ (q : 𝓞 F × 𝓞 F) (i : κ) (y' z' : RMComplexSpace F) :
        lift (eA i z') (eA i y') ≫ ψ q = eA i (rmIntAction q.1 z' + rmIntAction q.2 y') := by
      simp [ψ, he_smul, comp_add]
    obtain ⟨G, hG, hG_class⟩ := exists_maps_and_picClass_of_rmRiemann P he hn hr π hT hc hx0 h_index
      (isRMRiemannTuple_rmPaddingTuple (by simpa [hd] using ha))
      (isRMRiemannTuple_rmPaddingTuple_one_zero hr3) (rmPaddingTuple_inl a d)
      (rmPaddingTuple_inl 1 0) hN (eA := fun i z ↦ eA i z) he_coords he_pairs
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
  intro T y z
  have h_at_zero : N.picClass.atPoint z + N.picClass.atPoint z +
        ∑ l : Fin (r - 3), N.picClass.atPoint (a l • z) + N.picClass.atPoint (0 : T ⟶ A) =
      N.picClass.atPoint (0 : T ⟶ A) + N.picClass.atPoint (0 : T ⟶ A) + N.picClass.atPoint z +
        (r - 3) • N.picClass.atPoint z := by
    simpa only [one_smul, add_zero, smul_zero, sub_zero, neg_zero] using h_riemann 1 (mul_one 1) T z 0
  have h_neg := h_riemann (-1) (by simp) T z y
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
