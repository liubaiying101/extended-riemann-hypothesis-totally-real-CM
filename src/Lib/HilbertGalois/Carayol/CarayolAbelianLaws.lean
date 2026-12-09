module

public import Lib.HilbertGalois.Carayol.CarayolOpRiemannMaps
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily

/-! Group addition, `𝓞 E_d`-action, and `CarayolClassLaws` from Riemann relations. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule MonoidalCategory
  CartesianMonoidalCategory
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma carayol_exists_add_and_intAction {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {r : ℕ} (hr3 : 3 ≤ r)
    {R_sub : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R_sub)
    [AddCommGroup C.J] [Fintype C.J] (incl : C.J → C.I)
    {M : Scheme} (π : M ⟶ Spec (CommRingCat.of R_sub))
    (hT : IsUnit (Nat.card C.J : R_sub)) {emb : CommRingCat.of R_sub ⟶ CommRingCat.of ℂ}
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M)} (hη_over : ∀ n, η n ≫ π = Spec.map emb)
    {P : C.I → New.LineBundle M C.J} (hP : ∀ a, (P a).IsLinearSystem)
    (h_index : ∀ (s : M) (a : C.J), ∃ o : C.J,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    {A : Over M} {N : New.LineBundle A.left C.J} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ n : C.κ, carayolTangentSpace F → (Over.mk (η n) ⟶ A)}
    (he_coords : ∀ n u, N.IsHomogeneousCoords (e n u).left (C.fiberCoords n u))
    (he_pairs : New.IsSeparatingFamily fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    {L : C.κ → Submodule ℤ (carayolTangentSpace F)} [∀ n, New.IsFullRankLattice (L n)]
    {B : ∀ n, New.ThetaTori.LatticeForm (L n)}
    {Fcm : ∀ _n, 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (L n) (B n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ C.J)
    (heT_Fcm : ∀ c : 𝓞 (cmCompositum F d), ∃ φ_c : C.J →+ C.J,
      ∀ (n : C.κ) (x : (B n).dualLattice) (hx : Fcm n c x.1 ∈ (B n).dualLattice),
        eT n (QuotientAddGroup.mk ⟨Fcm n c x.1, hx⟩) = φ_c (eT n (QuotientAddGroup.mk x)))
    {Λ : ∀ n, AddSubgroup (CarayolDualTorsion (B n))}
    (hΛ : ∀ n (x : (B n).dualLattice), QuotientAddGroup.mk x ∈ Λ n ↔
      ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Λ n → (B n).riemannPhase x y = 1)
    (hL₀ : ∀ _n, carayolRTorsionLattice (L _n) r ≤ lagrangianLattice (B _n) (Λ _n))
    {θ₀ : C.κ → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B n).thetaSpace (L := lagrangianLattice (B n) (Λ n))
        (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    {pt0 : C.κ → carayolTangentSpace F} (hpt0 : ∀ n, pt0 n ∈ L n)
    (hcoords0 : ∀ n, (P (incl 0)).IsHomogeneousCoords (η n) (fun t ↦
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt0 n)))
    (hfib : ∀ n u (t : C.J), C.fiberCoords n u t =
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u)
    {o : 𝟙_ (Over M) ⟶ A} (ho : ∀ n, toUnit (Over.mk (η n)) ≫ o = e n 0)
    (h_pad_one : New.Variety.HasPadding (cmCompositum F d) r 1) :
    (∃ add : A ⊗ A ⟶ A, ∀ n y z, e n (y + z) = lift (e n y) (e n z) ≫ add) ∧
      ∀ c : 𝓞 (cmCompositum F d), ∃ f : A ⟶ A, ∀ n z, e n z ≫ f = e n (Fcm n c z) := by
  classical
  obtain ⟨a, ha_span, ha⟩ := h_pad_one
  have h_a_neg := carayolPaddingTuple_sum (a := a) (c := -1) (by simpa using ha)
  have h_one_zero := carayolPaddingTuple_one_zero (E := cmCompositum F d) hr3
  let ψ (q : 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)) : A ⊗ A ⟶ A :=
    if q.1 = 1 then fst A A else if q.2 = 1 then snd A A else toUnit _ ≫ o
  let b := New.ThetaTori.ThetaTorus.doubledCoeffs (carayolPaddingTuple r 1 0)
    (carayolPaddingTuple r a (-1))
  have hψ : ∀ l n y z, lift (e n z) (e n y) ≫ ψ (b l) = e n (Fcm n (b l).1 z + Fcm n (b l).2 y) := by
    simp [b, ψ, ho, New.ThetaTori.ThetaTorus.doubledCoeffs, carayolPaddingTuple]
  obtain ⟨G, hG, -⟩ := carayol_exists_maps_of_riemann (by omega) C incl π hT hη_over hP h_index hN
    he_coords he_pairs hact hodd eT heT_Fcm hΛ hL₀ hθ₀ hpt0 hcoords0 hfib h_a_neg.1 h_one_zero.1
    h_a_neg.2 h_one_zero.2 (fun l ↦ ψ (b l)) hψ
  refine ⟨⟨G (.inr (.inr (.inr (.inl ())))), by
    simp [hG, New.ThetaTori.ThetaTorus.doubledCoeffs, carayolPaddingTuple]⟩, fun c ↦ ?_⟩
  have h_sub (n : C.κ) (y z : carayolTangentSpace F) :
      lift (e n z) (e n y) ≫ G (.inr (.inr (.inl ()))) = e n (y - z) := by
    simp [hG, sub_eq_neg_add, New.ThetaTori.ThetaTorus.doubledCoeffs, carayolPaddingTuple]
  have h_act (l : Fin (r - 3)) (n : C.κ) (z : carayolTangentSpace F) :
      e n z ≫ lift (𝟙 A) (𝟙 A) ≫ G (.inr (.inr (.inr (.inr l)))) = e n (Fcm n (a l) z) := by
    simp [hG, ← Category.assoc, New.ThetaTori.ThetaTorus.doubledCoeffs, carayolPaddingTuple]
  let P_set : Set (𝓞 (cmCompositum F d)) := {d' | ∃ f : A ⟶ A, ∀ n z, e n z ≫ f = e n (Fcm n d' z)}
  have hP_sub : ∀ d' ∈ P_set, ∀ d'' ∈ P_set, d' + -d'' ∈ P_set := by
    rintro d' ⟨f, hf⟩ d'' ⟨f', hf'⟩
    refine ⟨lift f' f ≫ G (.inr (.inr (.inl ()))), fun n z ↦ ?_⟩
    rw [CartesianMonoidalCategory.comp_lift_assoc, hf, hf', h_sub, ← sub_eq_add_neg]
    congr 1; simp [map_sub]
  let O_sub : AddSubgroup (𝓞 (cmCompositum F d)) := .ofSub P_set ⟨1, 𝟙 A, by simp⟩ hP_sub
  have h_le : Submodule.span ℤ (Set.range a) ≤ O_sub.toIntSubmodule :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun l ↦ ⟨_, h_act l⟩)
  exact ha_span.ge.trans h_le Submodule.mem_top

lemma carayol_hasClassLaws_of_riemann {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {r : ℕ} (hr3 : 3 ≤ r)
    {R_sub : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R_sub)
    [AddCommGroup C.J] [Fintype C.J] (incl : C.J → C.I)
    {M : Scheme} (π : M ⟶ Spec (CommRingCat.of R_sub))
    (hT : IsUnit (Nat.card C.J : R_sub)) {emb : CommRingCat.of R_sub ⟶ CommRingCat.of ℂ}
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M)} (hη_over : ∀ n, η n ≫ π = Spec.map emb)
    {P : C.I → New.LineBundle M C.J} (hP : ∀ a, (P a).IsLinearSystem)
    (h_index : ∀ (s : M) (a : C.J), ∃ o : C.J,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    {A : Over M} [New.AddObj A] [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {N : New.LineBundle A.left C.J} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ n : C.κ, carayolTangentSpace F →+ (Over.mk (η n) ⟶ A)}
    (he_coords : ∀ n u, N.IsHomogeneousCoords (e n u).left (C.fiberCoords n u))
    (he_pairs : New.IsSeparatingFamily fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    {L : C.κ → Submodule ℤ (carayolTangentSpace F)} [∀ n, New.IsFullRankLattice (L n)]
    {B : ∀ n, New.ThetaTori.LatticeForm (L n)}
    {Fcm : ∀ _n, 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (L n) (B n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ C.J)
    (heT_Fcm : ∀ c : 𝓞 (cmCompositum F d), ∃ φ_c : C.J →+ C.J,
      ∀ (n : C.κ) (x : (B n).dualLattice) (hx : Fcm n c x.1 ∈ (B n).dualLattice),
        eT n (QuotientAddGroup.mk ⟨Fcm n c x.1, hx⟩) = φ_c (eT n (QuotientAddGroup.mk x)))
    {Λ : ∀ n, AddSubgroup (CarayolDualTorsion (B n))}
    (hΛ : ∀ n (x : (B n).dualLattice), QuotientAddGroup.mk x ∈ Λ n ↔
      ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Λ n → (B n).riemannPhase x y = 1)
    (hL₀ : ∀ _n, carayolRTorsionLattice (L _n) r ≤ lagrangianLattice (B _n) (Λ _n))
    {θ₀ : C.κ → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B n).thetaSpace (L := lagrangianLattice (B n) (Λ n))
        (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    {pt0 : C.κ → carayolTangentSpace F} (hpt0 : ∀ n, pt0 n ∈ L n)
    (hcoords0 : ∀ n, (P (incl 0)).IsHomogeneousCoords (η n) (fun t ↦
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt0 n)))
    (hfib : ∀ n u (t : C.J), C.fiberCoords n u t =
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u)
    (he_smul : ∀ (c : 𝓞 (cmCompositum F d)) n u, c • e n u = e n (Fcm n c u))
    (h_pad_one : New.Variety.HasPadding (cmCompositum F d) r 1)
    (h_pad_beta : New.Variety.HasPadding (cmCompositum F d) r (carayolHalfInt F d)) :
    CarayolClassLaws (F := F) (d := d) N.picClass := by
  have h_proper : IsProper A.hom := hN.isProper
  have h_rel : ∀ (a : Fin (r - 3) → 𝓞 (cmCompositum F d)) (c : 𝓞 (cmCompositum F d)),
      star c * c + 3 + ∑ l : Fin (r - 3), star (a l) * a l = (r : 𝓞 _) →
      ∀ (T : Over M) (y z : T ⟶ A),
        N.picClass.atPoint (c • y + z) + N.picClass.atPoint (y - star c • z) +
          ∑ l : Fin (r - 3), N.picClass.atPoint (a l • y) + N.picClass.atPoint (0 : T ⟶ A) =
          N.picClass.atPoint z + N.picClass.atPoint (-(star c • z)) + N.picClass.atPoint y +
            (r - 3) • N.picClass.atPoint y := by
    intro a c ha T y z
    let ψ (q : 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)) : A ⊗ A ⟶ A :=
      q.1 • fst A A + q.2 • snd A A
    have hψ (q : 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)) n y' z' :
        lift (e n z' : Over.mk (η n) ⟶ A) (e n y' : Over.mk (η n) ⟶ A) ≫ ψ q =
          e n (Fcm n q.1 z' + Fcm n q.2 y') := by
      simp [ψ, he_smul, New.comp_add]
    have ha_sum := carayolPaddingTuple_sum ha
    have h1_sum := carayolPaddingTuple_one_zero (E := cmCompositum F d) hr3
    obtain ⟨G, hG, hG_class⟩ := carayol_exists_maps_of_riemann (by omega) C incl π hT hη_over hP
      h_index hN (fun n u ↦ he_coords n u) he_pairs hact hodd eT heT_Fcm hΛ hL₀ hθ₀ hpt0 hcoords0
      hfib ha_sum.1 h1_sum.1 ha_sum.2 h1_sum.2
      (fun l ↦ ψ (New.ThetaTori.ThetaTorus.doubledCoeffs (carayolPaddingTuple r 1 0)
        (carayolPaddingTuple r a c) l))
      (fun l ↦ hψ _)
    have hGψ (l) : G l = ψ (New.ThetaTori.ThetaTorus.doubledCoeffs (carayolPaddingTuple r a c)
        (carayolPaddingTuple r 1 0) l) :=
      he_pairs.hom_ext (by simp [hG, hψ])
    have h_lift_ψ (q : 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)) :
        lift y z ≫ ψ q = q.1 • y + q.2 • z := by simp [ψ, New.comp_add]
    have h_pi {ι' : Type} [Fintype ι'] (g : ι' → (A ⊗ A ⟶ A)) :
        New.Pic.pull (lift y z).left (New.LineBundle.pi fun l : ι' ↦ N.pull (g l).left).picClass =
          ∑ l : ι', N.picClass.atPoint (lift y z ≫ g l) := by
      simp [← New.LineBundle.pull_comp, New.Pic.atPoint]
    let f (q : 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)) : New.Pic T.left :=
      N.picClass.atPoint (q.1 • y + q.2 • z)
    have h_sum := congrArg (New.Pic.pull (lift y z).left) hG_class
    rw [h_pi, h_pi] at h_sum
    simp_rw [hGψ, h_lift_ψ] at h_sum
    have h_cancel {G' : Type 1} [AddCommGroup G'] (g : 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d) → G')
        (h : ∑ l, g (New.ThetaTori.ThetaTorus.doubledCoeffs (carayolPaddingTuple r a c)
            (carayolPaddingTuple r 1 0) l) =
          ∑ l, g (New.ThetaTori.ThetaTorus.doubledCoeffs (carayolPaddingTuple r 1 0)
            (carayolPaddingTuple r a c) l)) :
        g (c, 1) + g (1, -star c) + ∑ l : Fin (r - 3), g (a l, 0) + g (0, 0) =
          g (0, 1) + g (0, -star c) + g (1, 0) + (r - 3) • g (1, 0) := by
      simp only [New.ThetaTori.ThetaTorus.doubledCoeffs, carayolPaddingTuple, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, star_zero, neg_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_unique, Fintype.card_bool, Pi.one_apply] at h ⊢
      simp only [one_nsmul, two_nsmul] at h ⊢
      linear_combination (norm := abel) h
    simpa only [f, one_smul, zero_smul, add_zero, zero_add, neg_smul, ← sub_eq_add_neg, zero_sub]
      using h_cancel f h_sum
  obtain ⟨a_one, -, ha_one⟩ := h_pad_one
  obtain ⟨a_beta, -, ha_beta⟩ := h_pad_beta
  have h_diff {a' : Fin (r - 3) → 𝓞 (cmCompositum F d)} {d' : 𝓞 (cmCompositum F d)}
      (ha' : star d' * d' + 3 + ∑ l : Fin (r - 3), star (a' l) * a' l = (r : 𝓞 _))
      (c : 𝓞 (cmCompositum F d)) (hc : star c * c = star d' * d')
      {T : Over M} (y z : T ⟶ A) :
      N.picClass.atPoint (c • y + z) + N.picClass.atPoint (y - star c • z) +
          2 • N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint (d' • y) + N.picClass.atPoint y + N.picClass.atPoint z +
          N.picClass.atPoint (-(star c • z)) := by
    have h_at_zero : N.picClass.atPoint (d' • y) + N.picClass.atPoint y +
          ∑ l : Fin (r - 3), N.picClass.atPoint (a' l • y) + N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint (0 : T ⟶ A) + N.picClass.atPoint (0 : T ⟶ A) + N.picClass.atPoint y +
          (r - 3) • N.picClass.atPoint y := by
      simpa only [add_zero, smul_zero, sub_zero, neg_zero] using h_rel a' d' ha' T y 0
    linear_combination (norm := abel) h_rel a' c (by rw [hc, ha']) T y z - h_at_zero
  refine ⟨fun T y z ↦ ?_, fun T y z ↦ ⟨?_, ?_⟩⟩
  · have h_par : N.picClass.atPoint (y - z) + N.picClass.atPoint (y + z) +
        2 • N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint z + N.picClass.atPoint z + N.picClass.atPoint y +
          N.picClass.atPoint y := by
      simpa [neg_add_eq_sub, add_comm z y] using h_diff ha_one (-1) (by simp) z y
    linear_combination (norm := abel) h_par
  · have h_β : N.picClass.atPoint (carayolHalfInt F d • y + z) +
        N.picClass.atPoint (y - (z - carayolHalfInt F d • z)) +
          2 • N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint (carayolHalfInt F d • y) + N.picClass.atPoint y + N.picClass.atPoint z +
          N.picClass.atPoint (-(z - carayolHalfInt F d • z)) := by
      simpa [carayolHalfInt_star, sub_smul] using h_diff ha_beta (carayolHalfInt F d) rfl y z
    have h_one : N.picClass.atPoint (y + (z - carayolHalfInt F d • z)) +
        N.picClass.atPoint (y - (z - carayolHalfInt F d • z)) +
          2 • N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint y + N.picClass.atPoint y +
          N.picClass.atPoint (z - carayolHalfInt F d • z) +
          N.picClass.atPoint (-(z - carayolHalfInt F d • z)) := by
      simpa using h_diff ha_one 1 rfl y (z - carayolHalfInt F d • z)
    simp only [New.Pic.pairing, sub_smul, one_smul]
    linear_combination (norm := abel) h_β - h_one
  · have h_ev : N.picClass.atPoint (carayolHalfInt F d • z) +
        N.picClass.atPoint (z + carayolHalfInt F d • z) + 2 • N.picClass.atPoint (0 : T ⟶ A) =
        N.picClass.atPoint (carayolHalfInt F d • z) + N.picClass.atPoint z +
          N.picClass.atPoint z + N.picClass.atPoint (carayolHalfInt F d • z) := by
      simpa [carayolHalfInt_star, sub_smul, add_comm z] using
        h_diff ha_beta (-star (carayolHalfInt F d)) (by simp [mul_comm]) z z
    rw [New.Pic.pairing, add_comm (carayolHalfInt F d • z) z]
    linear_combination (norm := abel) -h_ev


end Lib.HilbertGalois.Carayol
