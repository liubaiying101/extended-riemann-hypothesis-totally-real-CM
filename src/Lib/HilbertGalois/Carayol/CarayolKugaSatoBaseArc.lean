module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.Adelic.Adeles.StrongApproximation
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertGalois.Carayol.CarayolSpanningCoords
import Lib.Shimura.ArcExtension
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Valuation.Integral

/-!
# PEL Positivity, Spanning Coords & Roots-of-Unity Unit

Provides three ingredients for `G_Y.complexPts` / `datumPt` surjectivity:
1. `carayol_pel_alpha_posDef`: `(((-1) * I) • (sympJ0C * A₀)).PosDef` and `((-1) • A_τ).PosDef`
   for `pkg.P_pel.α` (matching `sgn = fun _ ↦ -1`).
2. `carayol_hasSpanningCoords_of_torusModel` & `carayol_hasSpanningCoords_of_complex_torusModel`:
   `CarayolHasSpanningCoords` at closed points of valuative arcs (or complex points) with tori.
3. `carayol_exists_unit_on_roots_of_unity`: `NumberField`-only roots-of-unity `Ô ℚ`-unit lemma.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PELPositivity

/-- For any `CarayolConcreteBasePkg`, the PEL element `pkg.P_pel.α` is positive-definite with
uniform sign `sgn = fun _ ↦ -1` at `τ₀` and every ramified `τ ≠ τ₀`. -/
theorem carayol_pel_alpha_posDef {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad) :
    let e₀ := Classical.choice hindef.1
    (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ pkg.P_pel.α.val)).PosDef ∧
      ∀ τ : InfinitePlace F, τ ≠ τ₀ →
        ((-1 : ℂ) • ramQuatToMat F d τ pkg.P_pel.α.val).PosDef := by
  intro e₀
  obtain ⟨sgn, hsgn, h0, hram⟩ := exists_carayol_posDef_signs hindef d e₀ pkg.P_pel
  have hsgn_neg (τ : InfinitePlace F) : sgn τ = -1 := by
    rcases hsgn τ with h1 | hneg
    · exfalso
      let z₀ : UpperHalfPlane := ⟨Complex.I, by simp⟩
      let X : carayolComplexMatrix F := fun τ' ↦ if τ' = τ then 1 else 0
      have hX_ne : X ≠ 0 := fun h ↦ by
        have := congrFun (congrFun (congrFun h τ) 0) 0; simp [X] at this
      have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z₀
      let u : carayolTangentSpace F := fun τ' i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) z₀ X τ' i j
      have hu_inv : carayolTangentInvMap τ₀ (fun _ ↦ -1) z₀ (fun τ' ↦ Matrix.of (u τ')) = X := htw.1 X
      have hmap0 : carayolTangentMap τ₀ (fun _ ↦ -1) z₀ 0 = 0 := by simpa using htw.2.2.2.1 0 0
      have hinv0 : carayolTangentInvMap τ₀ (fun _ ↦ -1) z₀ 0 = 0 := by
        conv_lhs => rw [← hmap0]
        exact htw.1 0
      have hu_ne : u ≠ 0 := fun h ↦ hX_ne <| by
        rw [← hu_inv, h]
        have h0' : (fun τ' ↦ Matrix.of ((0 : carayolTangentSpace F) τ')) = 0 := by ext; rfl
        rw [h0']; exact hinv0
      have hpos_B : 0 < (pkg.B_f (1, z₀) u u).re := (pkg.hact (1, z₀)).pos u hu_ne
      rw [pkg.hB (1, z₀)] at hpos_B
      have hre_pair : (carayolHermitianPair d e₀ pkg.P_pel.α.val (fun _ ↦ -1) (pkg.r ^ 2 * pkg.N₀) z₀ u u).re =
          Real.pi * ((pkg.r ^ 2 * pkg.N₀ : ℕ) : ℝ) *
            carayolArchRiemann d e₀ pkg.P_pel.α.val X (carayolJ τ₀ (fun _ ↦ -1) z₀ X) := by
        simp [carayolHermitianPair, hu_inv, sq]
      rw [hre_pair] at hpos_B
      have hN_pos : (0 : ℝ) < Real.pi * ((pkg.r ^ 2 * pkg.N₀ : ℕ) : ℝ) :=
        mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.mul_pos (pow_pos (by have := pkg.hr3; omega) 2) pkg.hN₀_pos))
      have hpos_R : 0 < carayolArchRiemann d e₀ pkg.P_pel.α.val X (carayolJ τ₀ (fun _ ↦ -1) z₀ X) :=
        pos_of_mul_pos_right hpos_B hN_pos.le
      have hJ_neg : carayolJ τ₀ (fun _ ↦ -1) z₀ X = -carayolJ τ₀ sgn z₀ X := by
        ext τ' i j
        rcases eq_or_ne τ' τ with rfl | hτ'
        · by_cases h0' : τ' = τ₀
          · subst h0'; simp [carayolJ, X, h1]
          · simp [carayolJ, X, h0', h1]
        · by_cases h0' : τ' = τ₀
          · subst h0'; simp [carayolJ, X, hτ']
          · simp [carayolJ, X, hτ', h0']
      have hneg_R : carayolArchRiemann d e₀ pkg.P_pel.α.val X (-carayolJ τ₀ sgn z₀ X) =
          -carayolArchRiemann d e₀ pkg.P_pel.α.val X (carayolJ τ₀ sgn z₀ X) := by
        simp only [carayolArchRiemann, Pi.neg_apply, conjTranspose_neg, mul_neg, neg_mul,
          Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]; ring
      have hpos_sgn := (carayolArchRiemann_pos_and_J_inv d e₀ pkg.P_pel.α.val sgn hsgn h0 hram z₀).2.2 X hX_ne
      rw [hJ_neg, hneg_R] at hpos_R
      linarith
    · exact hneg
  exact ⟨by simpa [hsgn_neg τ₀] using h0, fun τ hτ ↦ by simpa [hsgn_neg τ] using hram τ hτ⟩

end PELPositivity

section SpanningAndRoots

/-- `CarayolHasSpanningCoords` at the closed point of any `New.ValuativeArc O` carrying a
`CarayolTorusModel` on any `CarayolThetaFamily X`. -/
theorem carayol_hasSpanningCoords_of_torusModel {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {O : Type} [CommRing O] [New.ValuativeArc O]
    {y : CarayolThetaObject X (Spec (CommRingCat.of O))}
    (a : CarayolTorusModel (X := X) y) :
    CarayolHasSpanningCoords (X := X) (New.specMap (residue O) ≫ y) := by
  have _ : IsIntegrallyClosed O := (ValuationRing.integers O ℂ).isIntegrallyClosed
  have _ : IsAlgClosed (ResidueField O) :=
    ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn (B := O) ℂ).of_surjective
      residue_surjective).isAlgClosed
  let x₀ : CarayolThetaObject X (Spec (CommRingCat.of (ResidueField O))) :=
    New.specMap (residue O) ≫ y
  intro B' _ _ _ φ
  let x : CarayolThetaObject X (Spec (CommRingCat.of B')) := New.specMap φ ≫ x₀
  have hx₀ : New.specMap φ ≫ x₀ = x := rfl
  let b : CommRingCat.of O ⟶ CommRingCat.of B' := CommRingCat.ofHom (φ.comp (residue O))
  have hx : Spec.map b ≫ y = x := by
    change Spec.map (CommRingCat.ofHom (residue O) ≫ CommRingCat.ofHom φ) ≫ y = x
    rw [Spec.map_comp_assoc]
  have h_cst : New.HasConstFunctions x.groupScheme.hom :=
    New.Variety.hasConstFunctions_of_isPullback (Over.w (AddMonObj.zero (X := x₀.groupScheme)))
      (carayol_isGroupBaseChange_pullbackMap hx₀).isPullback
  obtain ⟨m_serre, h_serre⟩ := (New.Variety.eventually_span_coordSection x.groupScheme
    (X.embeds.of_isPullback x₀.isGroupBaseChange.isPullback)
    (carayol_isGroupBaseChange_pullbackMap hx₀).isPullback).exists_forall_of_atTop
  obtain ⟨c, hmc, hc⟩ : ∃ c > m_serre, (c : ResidueField O) ≠ 0 := by
    by_cases h_succ : ((m_serre + 1 : ℕ) : ResidueField O) = 0
    · refine ⟨(m_serre + 1).succ, Nat.lt_trans (Nat.lt_succ_self m_serre) (Nat.lt_succ_self _), ?_⟩
      rw [Nat.cast_succ, h_succ, zero_add]; exact one_ne_zero
    · exact ⟨m_serre + 1, Nat.lt_succ_self m_serre, h_succ⟩
  have h_pow_eq : (x₀.lineBundle.pull (x₀.pullbackMap hx₀).left).pow (c ^ 2) =
      (y.lineBundle.pow (c ^ 2)).pull (y.pullbackMap hx).left := by
    have h_eq : x₀.lineBundle.pull (x₀.pullbackMap hx₀).left =
        y.lineBundle.pull (y.pullbackMap hx).left :=
      (carayol_lineBundle_eq_pull hx₀).symm.trans (carayol_lineBundle_eq_pull hx)
    rw [h_eq]; simp only [New.LineBundle.pow, New.LineBundle.pull_pi]
  have h_span : ∀ h : ((y.lineBundle.pow (c ^ 2)).pull (y.pullbackMap hx).left).IsLinearSystem,
      Submodule.span B' (Set.range (New.Variety.coordSection (X := x.groupScheme) h)) = ⊤ := by
    rw [← h_pow_eq]; exact h_serre (c ^ 2) (by nlinarith)
  have hc_unit : IsUnit (c : B') := by simpa using hc.isUnit.map φ
  exact ⟨h_cst, carayol_span_coordSection_eq_top_of_isPullbackAlong a hx h_cst hmc.ne_zero hc_unit
    (h_span ((a.hasThetaCoords.pow (c ^ 2)).isLinearSystem.pull (y.pullbackMap hx).left))⟩

/-- `CarayolHasSpanningCoords` at any complex object carrying a `CarayolTorusModel`. -/
theorem carayol_hasSpanningCoords_of_complex_torusModel {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {x : CarayolThetaObject X (Spec (CommRingCat.of ℂ))} (a : CarayolTorusModel (X := X) x) :
    CarayolHasSpanningCoords (X := X) x := by
  have hres := carayol_hasSpanningCoords_of_torusModel (O := ℂ) a
  intro B _ _ _ φ
  let e : ℂ ≃+* ResidueField ℂ :=
    RingEquiv.ofBijective (residue ℂ) ⟨(residue ℂ).injective, residue_surjective⟩
  let ψ : ResidueField ℂ →+* B := φ.comp e.symm.toRingHom
  have hcomp : New.specMap ψ ≫ New.specMap (residue ℂ) ≫ x = New.specMap φ ≫ x := by
    rw [← Category.assoc, ← Spec.map_comp]
    congr 1; apply congrArg Spec.map; ext z
    exact congrArg φ (e.symm_apply_apply z)
  have hresB := hres B ψ
  dsimp only at hresB ⊢
  exact Eq.ndrec (motive := fun y : CarayolThetaObject X (Spec (CommRingCat.of B)) ↦
    New.HasConstFunctions y.groupScheme.hom ∧
      Submodule.span B (Set.range (New.Variety.coordSection
        (X.embeds.isLinearSystem.pull y.toFamily.left))) = ⊤) hresB hcomp

/-- Every ring homomorphism `φ : O →+* ℂ` from a `New.ValuativeArc O` acts on `New.ψf E` via a
unique unit `ε ∈ (New.Ô ℚ)ˣ`. -/
theorem carayol_exists_unit_on_roots_of_unity {E : Type} [Field E] [NumberField E]
    {O : Type} [CommRing O] [New.ValuativeArc O] (φ : O →+* ℂ) :
    ∃ ε : (New.Ô ℚ)ˣ, ∀ t : New.𝔸f E, ∃ c : O,
      algebraMap O ℂ c = New.ψf E t ∧ φ c = New.ψf E (t * New.finAdeleIncl ℚ E ε) := by
  have : IsIntegrallyClosed O := (ValuationRing.integers O ℂ).isIntegrallyClosed
  have h_lift (z : ℂ) (hz : IsOfFinOrder z) : ∃ c : O, algebraMap O ℂ c = z :=
    IsIntegrallyClosed.isIntegral_iff (R := O).mp
      ((IsPrimitiveRoot.orderOf z).isIntegral (orderOf_pos_iff.mpr hz)).tower_top
  choose! ζ hζ using h_lift
  let ι : New.𝔸f ℚ →+* New.𝔸f E := New.finAdeleIncl ℚ E
  let C (t : New.𝔸f E) : Set (New.𝔸f ℚ × New.𝔸f ℚ) :=
    {p | φ (ζ (New.ψf E t)) = New.ψf E (t * ι p.1) ∧ New.ψf E (t * ι (p.1 * p.2)) = New.ψf E t}
  have hC_closed (t : New.𝔸f E) : IsClosed (C t) := by
    apply (isClosed_eq _ (.subtypeVal _)).and (isClosed_eq ..) <;> fun_prop
  have h_fin (U : Finset (New.𝔸f E)) : ((New.Ô ℚ : Set _) ×ˢ (New.Ô ℚ : Set _) ∩ ⋂ t ∈ U, C t).Nonempty := by
    obtain ⟨N, hN, hU⟩ := New.exists_forall_mul_mem_Ô fun t : U ↦ (t : New.𝔸f E)
    have : NeZero N := ⟨hN⟩
    have h_inj : Function.Injective (algebraMap O ℂ) := IsFractionRing.injective O ℂ
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω N := ⟨_, Complex.isPrimitiveRoot_exp N hN⟩
    have hω_alg : algebraMap O ℂ (ζ ω) = ω := hζ ω (hω.isOfFinOrder hN)
    have hζω : IsPrimitiveRoot (ζ ω) N := .of_map_of_injective (by rwa [hω_alg]) h_inj
    have hφω : IsPrimitiveRoot (φ (ζ ω)) N := by
      rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic N φ]
      exact (hζω.isRoot_cyclotomic (Nat.pos_of_ne_zero hN)).map φ
    obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hφω.pow_eq_one
    obtain ⟨l, -, hl⟩ := hφω.eq_pow_of_pow_eq_one hω.pow_eq_one
    refine ⟨(k, l), by simp, Set.mem_biInter fun t ht ↦ ?_⟩
    have ht_alg : algebraMap O ℂ (ζ (New.ψf E t)) = New.ψf E t := hζ _ (New.isOfFinOrder_ψf t)
    have ht_pow : ζ (New.ψf E t) ^ N = 1 := by
      apply h_inj
      simp [ht_alg, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, New.ψf_eq_one_of_mem (hU ⟨t, ht⟩)]
    obtain ⟨a, -, ha⟩ := hζω.eq_pow_of_pow_eq_one ht_pow
    have h_pow : ω ^ a = New.ψf E t := by rw [← hω_alg, ← map_pow, ha, ht_alg]
    have h_act : φ (ζ (New.ψf E t)) = (New.ψf E t : ℂ) ^ k := by
      rw [← ha, map_pow, ← hk, pow_right_comm, h_pow]
    have h_undo : ((New.ψf E t : ℂ) ^ k) ^ l = New.ψf E t := by
      rw [← h_pow, pow_right_comm ω a k, hk, pow_right_comm, hl]
    refine ⟨?_, Circle.ext ?_⟩
    · change φ (ζ (New.ψf E t)) = New.ψf E (t * ι (k : New.𝔸f ℚ))
      rw [map_natCast, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, Circle.coe_pow, h_act]
    · change (New.ψf E (t * ι ((k : New.𝔸f ℚ) * (l : New.𝔸f ℚ))) : ℂ) = New.ψf E t
      rw [map_mul ι, map_natCast, map_natCast, ← mul_assoc, ← nsmul_eq_mul', ← nsmul_eq_mul',
        AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, Circle.coe_pow, Circle.coe_pow, h_undo]
  obtain ⟨⟨ε, ε'⟩, ⟨hε, hε'⟩, h_mem⟩ :=
    (New.isCompact_Ô.prod New.isCompact_Ô).inter_iInter_nonempty C hC_closed h_fin
  rw [Set.mem_iInter] at h_mem
  have h_unit : ε * ε' = 1 :=
    New.adeleMap_injective (algebraMap ℚ E) (New.eq_of_forall_ψf_mul_eq fun t ↦ by
      simpa [ι] using (h_mem t).2)
  exact ⟨Units.mkOfMulEqOne ⟨ε, hε⟩ ⟨ε', hε'⟩ (Subtype.ext h_unit), fun t ↦
    ⟨ζ (New.ψf E t), hζ (New.ψf E t) (New.isOfFinOrder_ψf t), (h_mem t).1⟩⟩

lemma carayol_riemannPhase_nsmul_heq {V : Type} [New.FinComplexSpace V]
    {L₁ L₂ : Submodule ℤ V} (hL : L₁ = L₂)
    {B₁ : New.ThetaTori.LatticeForm L₁} {B₂ : New.ThetaTori.LatticeForm L₂}
    (hB : HEq B₁ B₂) (m : ℕ) (u v : V) :
    ((m • B₁).riemannPhase u v : ℂ) = ((m • B₂).riemannPhase u v : ℂ) := by
  subst hL; cases eq_of_heq hB; rfl

omit [NumberField.IsTotallyReal F] in
lemma carayol_pullSection_quatAct_gen
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {φ : R₁ →+* R₂}
    {y : CarayolThetaObject X (Spec (CommRingCat.of R₁))}
    {x : CarayolThetaObject X (Spec (CommRingCat.of R₂))}
    (hpb : New.specMap φ ≫ y = x) (q : 𝒪.carrier)
    (w : 𝟙_ (Over (Spec (CommRingCat.of R₁))) ⟶ y.groupScheme) :
    (carayol_isGroupBaseChange_pullbackMap hpb).pullSection (w ≫ y.quatAct q) =
      (carayol_isGroupBaseChange_pullbackMap hpb).pullSection w ≫ x.quatAct q := by
  let hbc := carayol_isGroupBaseChange_pullbackMap hpb
  apply x.isGroupBaseChange.pointEquiv.injective
  rw [CarayolThetaObject.pointEquiv_quatAct]
  apply Over.OverMorphism.ext
  have hfam : x.toFamily.left = (y.pullbackMap hpb).left ≫ y.toFamily.left :=
    (y.isGroupBaseChange.isPullback.lift_fst _ _ _).symm
  have hqy : (y.quatAct q).left ≫ y.toFamily.left = y.toFamily.left ≫ (X.quatAct q).left := by
    simpa [New.IsGroupBaseChange.pointEquiv_apply] using
      congrArg CommaMorphism.left (y.pointEquiv_quatAct q (𝟙 y.groupScheme))
  change (hbc.pullSection (w ≫ y.quatAct q)).left ≫ x.toFamily.left =
    ((hbc.pullSection w).left ≫ x.toFamily.left) ≫ (X.quatAct q).left
  rw [hfam, ← Category.assoc, hbc.pullSection_comp, ← Category.assoc, hbc.pullSection_comp,
    Category.assoc, Category.assoc, Category.assoc, Over.comp_left, Category.assoc, hqy]

omit [NumberField.IsTotallyReal F] in
lemma carayol_pullSection_levelPoints_gen
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {φ : R₁ →+* R₂}
    {y : CarayolThetaObject X (Spec (CommRingCat.of R₁))}
    {x : CarayolThetaObject X (Spec (CommRingCat.of R₂))}
    (hpb : New.specMap φ ≫ y = x) (v : Lev) :
    (carayol_isGroupBaseChange_pullbackMap hpb).pullSection (y.levelPoints v) = x.levelPoints v := by
  let hbc := carayol_isGroupBaseChange_pullbackMap hpb
  apply x.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext
  have hfam : x.toFamily.left = (y.pullbackMap hpb).left ≫ y.toFamily.left :=
    (y.isGroupBaseChange.isPullback.lift_fst _ _ _).symm
  change (hbc.pullSection (y.levelPoints v)).left ≫ x.toFamily.left =
    (x.levelPoints v).left ≫ x.toFamily.left
  rw [hfam, ← Category.assoc, hbc.pullSection_comp, Category.assoc]
  change New.specMap φ ≫ (y.isGroupBaseChange.pullSection (X.levelPoints v)).left ≫ y.toFamily.left =
    (x.isGroupBaseChange.pullSection (X.levelPoints v)).left ≫ ((y.pullbackMap hpb).left ≫ y.toFamily.left)
  rw [y.isGroupBaseChange.pullSection_comp, ← Category.assoc, ← hfam,
    x.isGroupBaseChange.pullSection_comp, hpb]

omit [NumberField.IsTotallyReal F] in
lemma carayol_hasSpanningCoords_comp_ring
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
    {x : CarayolThetaObject X (Spec (CommRingCat.of R₁))}
    (hx : CarayolHasSpanningCoords (X := X) x) :
    CarayolHasSpanningCoords (X := X) (New.specMap φ ≫ x) := by
  intro B _ _ _ ψ
  have hcomp : New.specMap (ψ.comp φ) ≫ x = New.specMap ψ ≫ New.specMap φ ≫ x := by
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  have hB := hx B (ψ.comp φ)
  dsimp only at hB ⊢
  exact Eq.ndrec (motive := fun y : CarayolThetaObject X (Spec (CommRingCat.of B)) ↦
    New.HasConstFunctions y.groupScheme.hom ∧
      Submodule.span B (Set.range (New.Variety.coordSection
        (X.embeds.isLinearSystem.pull y.toFamily.left))) = ⊤) hB hcomp

/-- Opaque-`X` Weil-pairing commutator transport along `φ' : V →+* ℂ`. -/
lemma carayol_commutator_transport
    {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {V : ValuationSubring ℂ} (φ' : V →+* ℂ)
    {y : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (hpb : New.specMap φ' ≫ y = x)
    (m : CarayolTorusModel (X := X) y) {m_t : ℕ} {c_V : V}
    {u₁ u₂ : carayolTangentSpace F}
    (hk₁ : m_t • m.uniformisation.expMap u₁ = 0)
    (hk₂ : m_t • m.uniformisation.expMap u₂ = 0)
    (hphase : algebraMap V ℂ c_V = (m_t • m.B).riemannPhase u₁ u₂)
    {Φ Ψ : Module.End ℂ ((x.lineBundle.pow m_t).H0 ℂ)}
    (hΦ : New.Variety.IsTranslationLift (x.lineBundle.pow m_t)
      ((carayol_isGroupBaseChange_pullbackMap hpb).pullSection (m.uniformisation.expMap u₁)) Φ)
    (hΨ : New.Variety.IsTranslationLift (x.lineBundle.pow m_t)
      ((carayol_isGroupBaseChange_pullbackMap hpb).pullSection (m.uniformisation.expMap u₂)) Ψ)
    (hl : (x.lineBundle.pow m_t).IsLinearSystem) (i : Fin m_t → H) :
    Φ (Ψ (New.Variety.coordSection hl i)) = φ' c_V • Ψ (Φ (New.Variety.coordSection hl i)) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let hbc := carayol_isGroupBaseChange_pullbackMap hpb
  have hy_par : y.lineBundle.picClass.ParallelogramLaw := fun U u v ↦ by
    have h1 := X.class_laws.1 (y.isGroupBaseChange.pointEquiv u) (y.isGroupBaseChange.pointEquiv v)
    simp only [CarayolThetaObject.lineBundle, y.isGroupBaseChange.atPoint_picClass_pull,
      LinearEquiv.map_add, map_sub y.isGroupBaseChange.pointEquiv, LinearEquiv.map_zero]
    exact h1
  have htl (s : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme) (hk : m_t • s = 0) :
      ∃ Θ : Module.End V ((y.lineBundle.pow m_t).H0 V),
        New.Variety.IsTranslationLift (y.lineBundle.pow m_t) s Θ := by
    rw [New.Variety.exists_isTranslationLift_iff, New.LineBundle.picClass_pow,
      hy_par.nsmul_pairing_eq_pairing_nsmul, ← New.comp_nsmul, hk]
    simp [New.Pic.pairing]
  obtain ⟨Φ₀, hΦ₀⟩ := htl _ hk₁
  obtain ⟨Ψ₀, hΨ₀⟩ := htl _ hk₂
  have hcomm_y : ∀ (hl₀ : (y.lineBundle.pow m_t).IsLinearSystem) (j : Fin m_t → H),
      Φ₀ (Ψ₀ (New.Variety.coordSection hl₀ j)) = c_V • Ψ₀ (Φ₀ (New.Variety.coordSection hl₀ j)) :=
    (New.Variety.lift_commutator_iff_weil_pairing m.uniformisation m.hasThetaCoords hΦ₀ hΨ₀).mpr hphase
  have h_lb_pow : x.lineBundle.pow m_t = (y.lineBundle.pow m_t).pull (y.pullbackMap hpb).left := by
    rw [carayol_lineBundle_eq_pull hpb]; simp only [New.LineBundle.pow, New.LineBundle.pull_pi]
  let P := New.Variety.pullSections φ' (y.pullbackMap hpb).w h_lb_pow
  have hP := New.Variety.isSectionLift_pullSections φ' (y.pullbackMap hpb).w h_lb_pow
  have h_prop {s_y : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme}
      {Θ' : Module.End ℂ ((x.lineBundle.pow m_t).H0 ℂ)}
      {Θ : Module.End V ((y.lineBundle.pow m_t).H0 V)}
      (hΘ' : New.Variety.IsTranslationLift (x.lineBundle.pow m_t) (hbc.pullSection s_y) Θ')
      (hΘ : New.Variety.IsTranslationLift (y.lineBundle.pow m_t) s_y Θ) :
      ∃ r_c : ℂ, ∀ σ, Θ' (P σ) = r_c • P (Θ σ) := by
    have h_comp := hΘ'.comp hP
    rw [hbc.translation_comp s_y] at h_comp
    exact h_comp.exists_eq_smul
      (New.Variety.hasConstFunctions_of_isPullback (Over.w (AddMonObj.zero (X := x.groupScheme))) .of_id_fst)
      (hP.comp hΘ)
  obtain ⟨r₁, hr₁⟩ := h_prop hΦ hΦ₀
  obtain ⟨r₂, hr₂⟩ := h_prop hΨ hΨ₀
  have h_lin₀ : (y.lineBundle.pow m_t).IsLinearSystem :=
    .pi fun _ ↦ (X.embeds.of_isPullback y.isGroupBaseChange.isPullback).isLinearSystem
  have h_coord : P (New.Variety.coordSection h_lin₀ i) = New.Variety.coordSection hl i :=
    New.Variety.pullSections_coordSection ..
  calc Φ (Ψ (New.Variety.coordSection hl i))
      = Φ (r₂ • P (Ψ₀ (New.Variety.coordSection h_lin₀ i))) := by rw [← h_coord, hr₂]
    _ = (r₂ * r₁) • P (Φ₀ (Ψ₀ (New.Variety.coordSection h_lin₀ i))) := by rw [Φ.map_smul, hr₁, smul_smul]
    _ = (r₂ * r₁ * φ' c_V) • P (Ψ₀ (Φ₀ (New.Variety.coordSection h_lin₀ i))) := by
        rw [hcomm_y h_lin₀ i, P.map_smulₛₗ, smul_smul]
    _ = φ' c_V • Ψ (Φ (New.Variety.coordSection hl i)) := by
        rw [← h_coord, hr₁, Ψ.map_smul, hr₂, smul_smul, smul_smul]; congr 1; ring

omit [NumberField.IsTotallyReal F] in
lemma carayol_eq_zero_of_tors_pullSection {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {V : ValuationSubring ℂ} {φ' : V →+* ℂ}
    {y : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (hpb : New.specMap φ' ≫ y = x) {m₀ : ℕ} (hm_unit : IsUnit (m₀ : V))
    {s : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme}
    (hkill : m₀ • s = 0) (hq : (carayol_isGroupBaseChange_pullbackMap hpb).pullSection s = 0) :
    s = 0 := by
  have hsm : SmoothOfRelativeDimension (carayolAbelianDim F) y.groupScheme.hom := by
    simp only [CarayolThetaObject.groupScheme, Over.pullback_obj_left, Over.pullback_obj_hom]; infer_instance
  exact New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero hsm hm_unit hkill
    (((carayol_isGroupBaseChange_pullbackMap hpb).pointEquiv (T := 𝟙_ _)).symm.map_eq_zero_iff.mp hq)

end SpanningAndRoots

end Lib.HilbertGalois.Carayol
