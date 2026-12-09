module

public import Lib.HilbertGalois.Carayol.CarayolOpRiemannPoint
public import Lib.HilbertGalois.Carayol.CarayolPeakCharts
public import Lib.HilbertGalois.Carayol.CarayolThetaClosure
public import Lib.Shimura.ThetaNormality.RiemannRelation
import Lib.HilbertGalois.Carayol.CarayolUniversalAbelian
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Regular local combinations and maps from operator and PEL Riemann relations. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule MonoidalCategory
  CartesianMonoidalCategory
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma carayol_exists_isRegularOn_op_riemann {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {r : ℕ} (hr : 2 ≤ r)
    {R_sub : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R_sub)
    {J I : Type} [AddCommGroup J] [Fintype J] (incl : J → I)
    {M : Scheme} (π : M ⟶ Spec (CommRingCat.of R_sub))
    (hT : IsUnit (Nat.card J : R_sub)) {emb : CommRingCat.of R_sub ⟶ CommRingCat.of ℂ}
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M)} (hη_over : ∀ n, η n ≫ π = Spec.map emb)
    {P : I → New.LineBundle M J} (hP : ∀ a, (P a).IsLinearSystem)
    (h_index : ∀ (s : M) (a : J), ∃ o : J,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    {L : C.κ → Submodule ℤ (carayolTangentSpace F)} [∀ n, New.IsFullRankLattice (L n)]
    {B : ∀ n, New.ThetaTori.LatticeForm (L n)}
    {Fcm : ∀ _n, 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (L n) (B n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ J)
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
    {K : Type} [Fintype K]
    (pOp qOp : C.κ → Bool ⊕ K →
      (carayolTangentSpace F →L[ℂ] carayolTangentSpace F) ×
      (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (pAdj qAdj : C.κ → Bool ⊕ K → (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hpL : ∀ n l, ∀ x ∈ L n, (pOp n l).1 x ∈ L n ∧ pAdj n l x ∈ L n)
    (hqL : ∀ n l, ∀ x ∈ L n, (qOp n l).1 x ∈ L n ∧ qAdj n l x ∈ L n)
    (hp_adj : ∀ n l u v, B n ((pOp n l).1 u) v = B n u (pAdj n l v))
    (hq_adj : ∀ n l u v, B n ((qOp n l).1 u) v = B n u (qAdj n l v))
    (hp_comm : ∀ n l u, (pOp n l).1 (Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) u) =
      Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) ((pOp n l).1 u))
    (hq_comm : ∀ n l u, (qOp n l).1 (Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) u) =
      Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) ((qOp n l).1 u))
    (hp_sum : ∀ n, (∀ u, ∑ l, pAdj n l ((pOp n l).1 u) = r • u) ∧
      ∀ u, ∑ l, pAdj n l ((pOp n l).2 u) = 0)
    (hq_sum : ∀ n, (∀ u, ∑ l, qAdj n l ((qOp n l).1 u) = r • u) ∧
      ∀ u, ∑ l, qAdj n l ((qOp n l).2 u) = 0)
    (hq_inl : ∀ n (l : Bool), qOp n (.inl l) = (ContinuousLinearMap.id ℂ _, 0))
    {φp φq φpAdj φqAdj : Bool ⊕ K → J →+ J}
    (hφp : ∀ n l (x : (B n).dualLattice) (hx : (pOp n l).1 x.1 ∈ (B n).dualLattice),
      eT n (QuotientAddGroup.mk ⟨(pOp n l).1 x.1, hx⟩) = φp l (eT n (QuotientAddGroup.mk x)))
    (hφq : ∀ n l (x : (B n).dualLattice) (hx : (qOp n l).1 x.1 ∈ (B n).dualLattice),
      eT n (QuotientAddGroup.mk ⟨(qOp n l).1 x.1, hx⟩) = φq l (eT n (QuotientAddGroup.mk x)))
    (hφpAdj : ∀ n l (x : (B n).dualLattice) (hx : pAdj n l x.1 ∈ (B n).dualLattice),
      eT n (QuotientAddGroup.mk ⟨pAdj n l x.1, hx⟩) = φpAdj l (eT n (QuotientAddGroup.mk x)))
    (hφqAdj : ∀ n l (x : (B n).dualLattice) (hx : qAdj n l x.1 ∈ (B n).dualLattice),
      eT n (QuotientAddGroup.mk ⟨qAdj n l x.1, hx⟩) = φqAdj l (eT n (QuotientAddGroup.mk x)))
    (hφq_inl : ∀ l : Bool, φqAdj (.inl l) = AddMonoidHom.id J)
    (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → J) (s₀ : M) :
    ∃ U : M.Opens, s₀ ∈ U ∧ ∃ (μ' : J → (Bool ⊕ K) ⊕ (Bool ⊕ K) → J) (r_fn : New.PointFn M),
      r_fn.IsRegularOn U ∧ ∀ (n : C.κ) (y z : carayolTangentSpace F), New.LandsIn (η n) U →
        r_fn (CommRingCat.of ℂ) (η n) * ∑ s : J,
          (∏ l : (Bool ⊕ K) ⊕ (Bool ⊕ K), carayolThetaCoord (carayolRescaledAction (hact n) (hodd n))
            (θ₀ n) ((eT n).symm (μ' s l))
            ((carayolDoubledOp (qOp n) (pOp n) l).1 z +
              (carayolDoubledOp (qOp n) (pOp n) l).2 y)) =
          ∏ l : (Bool ⊕ K) ⊕ (Bool ⊕ K), carayolThetaCoord (carayolRescaledAction (hact n) (hodd n))
            (θ₀ n) ((eT n).symm (μ l))
            ((carayolDoubledOp (pOp n) (qOp n) l).1 z +
              (carayolDoubledOp (pOp n) (qOp n) l).2 y) := by
  let k_idx : J := ∑ l : Bool ⊕ K, φpAdj l (μ (.inr l)) -
    ∑ l : K, φqAdj (.inr l) (μ (.inl (.inr l)))
  obtain ⟨o, ho, -, ho_sub⟩ := h_index s₀ k_idx
  let ν : Bool ⊕ K → J := Sum.elim (fun x ↦ cond x (k_idx - o) o) (μ ∘ .inl ∘ .inr)
  let μ' (s : J) : (Bool ⊕ K) ⊕ (Bool ⊕ K) → J :=
    Sum.elim (fun l ↦ μ (.inr l) - φp l s) fun l ↦ ν l + φq l s
  let idx_sqrt : ℕ := ((nsmulAddMonoidHom r : J →+ J).ker.index).sqrt
  let τ_sec : Γ(M, ⊤) :=
    (↑(hT.map ((Scheme.ΓSpecIso (CommRingCat.of R_sub)).inv ≫ π.appTop).hom).unit⁻¹ : Γ(M, ⊤)) *
      (idx_sqrt : Γ(M, ⊤))
  let Q_lb : New.LineBundle M (J × J) := (P (incl 0)).mul (P (incl 0))
  let r_fn : New.PointFn M :=
    Q_lb.transition (o, k_idx - o) (μ (.inl (.inl true)), μ (.inl (.inl false))) *
      New.PointFn.ofSection τ_sec
  have hr_fn : r_fn.IsRegularOn (Q_lb.opens (o, k_idx - o) ⊓ ⊤) :=
    (((hP (incl 0)).mul (hP (incl 0))).isRegularOn_transition _ _).mul
      (New.PointFn.isRegularOn_ofSection τ_sec)
  have hs₀_mem : s₀ ∈ Q_lb.opens (o, k_idx - o) ⊓ ⊤ :=
    ⟨⟨ho 0 _ (by simp), ho_sub 0 _ (by simp)⟩, ⟨⟩⟩
  have h_card_ne : (Nat.card J : ℂ) ≠ 0 := by
    have h := (hT.map emb.hom).ne_zero
    simp only [map_natCast] at h
    exact h
  refine ⟨_, hs₀_mem, μ', r_fn, hr_fn, fun n y z hi ↦ ?_⟩
  have hi_inf := New.landsIn_inf.mp (New.landsIn_inf.mp hi).1
  have h_tau : New.PointFn.ofSection τ_sec (CommRingCat.of ℂ) (η n) =
      (Nat.card J : ℂ)⁻¹ * (idx_sqrt : ℂ) := carayol_tau_sec_val π hT (hη_over n) idx_sqrt
  change (Q_lb.transition (o, k_idx - o) (μ (.inl (.inl true)), μ (.inl (.inl false)))
      (CommRingCat.of ℂ) (η n) * New.PointFn.ofSection τ_sec (CommRingCat.of ℂ) (η n)) * _ = _
  rw [h_tau]
  exact carayol_op_riemann_at_pt (hact n) (hodd n) (eT n) (hΛ n) hr (hL₀ n) (hθ₀ n) (hpt0 n)
    (hcoords0 n) (pOp n) (qOp n) (pAdj n) (qAdj n) (hpL n) (hqL n) (hp_adj n) (hq_adj n)
    (hp_comm n) (hq_comm n) (hp_sum n) (hq_sum n) (hq_inl n) (hφp n) (hφq n) (hφpAdj n)
    (hφqAdj n) hφq_inl μ o hi_inf.1 hi_inf.2 h_card_ne y z

private lemma carayol_exists_isRegularOn_pel_riemann {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {r : ℕ} (hr : 2 ≤ r)
    {R_sub : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R_sub)
    {J I : Type} [AddCommGroup J] [Fintype J] (incl : J → I)
    {M : Scheme} (π : M ⟶ Spec (CommRingCat.of R_sub))
    (hT : IsUnit (Nat.card J : R_sub)) {emb : CommRingCat.of R_sub ⟶ CommRingCat.of ℂ}
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M)} (hη_over : ∀ n, η n ≫ π = Spec.map emb)
    {P : I → New.LineBundle M J} (hP : ∀ a, (P a).IsLinearSystem)
    (h_index : ∀ (s : M) (a : J), ∃ o : J,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    {L : C.κ → Submodule ℤ (carayolTangentSpace F)} [∀ n, New.IsFullRankLattice (L n)]
    {B : ∀ n, New.ThetaTori.LatticeForm (L n)}
    {Fcm : ∀ _n, 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (L n) (B n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ J)
    (heT_Fcm : ∀ c : 𝓞 (cmCompositum F d), ∃ φ_c : J →+ J,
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
    {K : Type} [Fintype K] {a b : Bool ⊕ K → 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)}
    (ha : ∑ l, star (a l).1 * (a l).1 = (r : 𝓞 _) ∧ ∑ l, star (a l).1 * (a l).2 = 0)
    (hb : ∑ l, star (b l).1 * (b l).1 = (r : 𝓞 _) ∧ ∑ l, star (b l).1 * (b l).2 = 0)
    (hb_inl : ∀ l : Bool, b (Sum.inl l) = (1, 0))
    (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → J) (s₀ : M) :
    ∃ U : M.Opens, s₀ ∈ U ∧ ∃ (μ' : J → (Bool ⊕ K) ⊕ (Bool ⊕ K) → J) (r_fn : New.PointFn M),
      r_fn.IsRegularOn U ∧ ∀ (n : C.κ) (y z : carayolTangentSpace F), New.LandsIn (η n) U →
        r_fn (CommRingCat.of ℂ) (η n) * ∑ s : J,
          (∏ l : (Bool ⊕ K) ⊕ (Bool ⊕ K), carayolThetaCoord (carayolRescaledAction (hact n) (hodd n))
            (θ₀ n) ((eT n).symm (μ' s l))
            (Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs b a l).1 z +
              Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs b a l).2 y)) =
          ∏ l : (Bool ⊕ K) ⊕ (Bool ⊕ K), carayolThetaCoord (carayolRescaledAction (hact n) (hodd n))
            (θ₀ n) ((eT n).symm (μ l))
            (Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs a b l).1 z +
              Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs a b l).2 y) := by
  classical
  choose φFcm hφFcm using heT_Fcm
  have h_sum (v : Bool ⊕ K → 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d))
      (hv : ∑ l, star (v l).1 * (v l).1 = (r : 𝓞 _) ∧ ∑ l, star (v l).1 * (v l).2 = 0)
      (n : C.κ) :
      (∀ u, ∑ l, Fcm n (star (v l).1) (Fcm n (v l).1 u) = r • u) ∧
      ∀ u, ∑ l, Fcm n (star (v l).1) (Fcm n (v l).2 u) = 0 := by
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · have h := congrArg (fun c ↦ Fcm n c u) hv.1
      simpa [map_sum, map_mul, ContinuousLinearMap.mul_apply'] using h
    · have h := congrArg (fun c ↦ Fcm n c u) hv.2
      simpa [map_sum, map_mul, ContinuousLinearMap.mul_apply'] using h
  by_cases hκ : Nonempty C.κ
  · have h1 : φFcm 1 = AddMonoidHom.id J := by
      ext t; let n0 := hκ.some; let x := ((eT n0).symm t).out
      have hmk : QuotientAddGroup.mk x = (eT n0).symm t := QuotientAddGroup.out_eq' _
      have hq : (QuotientAddGroup.mk ⟨Fcm n0 1 x.1, carayol_map_mem_dualLattice (hact n0) 1 x.2⟩ :
            CarayolDualTorsion (B n0)) = QuotientAddGroup.mk x := by
        apply QuotientAddGroup.eq.2; change -(Fcm n0 1 x.1) + x.1 ∈ L n0; simp
      have h := hφFcm 1 n0 x (carayol_map_mem_dualLattice (hact n0) 1 x.2)
      rw [hq, hmk, AddEquiv.apply_symm_apply] at h; exact h.symm
    let pOp (n : C.κ) (l : Bool ⊕ K) := (Fcm n (a l).1, Fcm n (a l).2)
    let qOp (n : C.κ) (l : Bool ⊕ K) := (Fcm n (b l).1, Fcm n (b l).2)
    have hres := carayol_exists_isRegularOn_op_riemann hr C incl π hT hη_over hP h_index hact hodd
      eT hΛ hL₀ hθ₀ hpt0 hcoords0 pOp qOp
      (fun n l ↦ Fcm n (star (a l).1)) (fun n l ↦ Fcm n (star (b l).1))
      (fun n l x hx ↦ ⟨(hact n).map_mem _ x hx, (hact n).map_mem _ x hx⟩)
      (fun n l x hx ↦ ⟨(hact n).map_mem _ x hx, (hact n).map_mem _ x hx⟩)
      (fun n l u v ↦ (hact n).adjoint _ u v) (fun n l u v ↦ (hact n).adjoint _ u v)
      (fun n l u ↦ by
        change (Fcm n (a l).1 * Fcm n _) u = (Fcm n _ * Fcm n (a l).1) u
        rw [← map_mul, mul_comm, map_mul])
      (fun n l u ↦ by
        change (Fcm n (b l).1 * Fcm n _) u = (Fcm n _ * Fcm n (b l).1) u
        rw [← map_mul, mul_comm, map_mul])
      (fun n ↦ h_sum a ha n) (fun n ↦ h_sum b hb n)
      (fun n l ↦ by simp [qOp, hb_inl l, ContinuousLinearMap.one_def])
      (φp := fun l ↦ φFcm (a l).1) (φq := fun l ↦ φFcm (b l).1)
      (φpAdj := fun l ↦ φFcm (star (a l).1)) (φqAdj := fun l ↦ φFcm (star (b l).1))
      (fun n l x hx ↦ hφFcm _ n x hx) (fun n l x hx ↦ hφFcm _ n x hx)
      (fun n l x hx ↦ hφFcm _ n x hx) (fun n l x hx ↦ hφFcm _ n x hx)
      (fun l ↦ by simp [hb_inl l, h1]) μ s₀
    obtain ⟨U, hs₀, μ', r_fn, hr_fn, h_eq⟩ := hres
    refine ⟨U, hs₀, μ', r_fn, hr_fn, fun n y z hi ↦ ?_⟩
    simpa [carayolDoubledOp, New.ThetaTori.ThetaTorus.doubledCoeffs, pOp, qOp] using h_eq n y z hi
  · refine ⟨⊤, ⟨⟩, fun _ ↦ μ, New.PointFn.ofSection 1, New.PointFn.isRegularOn_ofSection 1,
      fun n ↦ (hκ ⟨n⟩).elim⟩

def carayolPaddingTuple {E : Type} [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (a : Fin (r - 3) → 𝓞 E) (c : 𝓞 E) : Bool ⊕ Unit ⊕ Unit ⊕ Fin (r - 3) → 𝓞 E × 𝓞 E :=
  Sum.elim (fun _ ↦ (1, 0))
    (Sum.elim (fun _ ↦ (c, 1)) (Sum.elim (fun _ ↦ (1, -star c)) (fun l ↦ (a l, 0))))

lemma carayolPaddingTuple_sum {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    {a : Fin (r - 3) → 𝓞 E} {c : 𝓞 E}
    (ha : star c * c + 3 + ∑ l : Fin (r - 3), star (a l) * a l = (r : 𝓞 E)) :
    (∑ l, star (carayolPaddingTuple r a c l).1 * (carayolPaddingTuple r a c l).1 = (r : 𝓞 E) ∧
      ∑ l, star (carayolPaddingTuple r a c l).1 * (carayolPaddingTuple r a c l).2 = 0) ∧
    (∀ l : Bool, carayolPaddingTuple r a c (.inl l) = (1, 0)) := by
  refine ⟨⟨?_, ?_⟩, fun l ↦ by simp [carayolPaddingTuple]⟩
  · simp [carayolPaddingTuple, ← ha]; ring
  · simp [carayolPaddingTuple]

lemma carayolPaddingTuple_one_zero {E : Type} [Field E] [NumberField E] [IsCMField E]
    {r : ℕ} (hr3 : 3 ≤ r) :
    (∑ l, star (carayolPaddingTuple r (1 : Fin (r - 3) → 𝓞 E) 0 l).1 *
        (carayolPaddingTuple r (1 : Fin (r - 3) → 𝓞 E) 0 l).1 = (r : 𝓞 E) ∧
      ∑ l, star (carayolPaddingTuple r (1 : Fin (r - 3) → 𝓞 E) 0 l).1 *
        (carayolPaddingTuple r (1 : Fin (r - 3) → 𝓞 E) 0 l).2 = 0) ∧
    (∀ l : Bool, carayolPaddingTuple r (1 : Fin (r - 3) → 𝓞 E) 0 (.inl l) = (1, 0)) := by
  refine carayolPaddingTuple_sum ?_
  simp only [star_zero, zero_mul, zero_add, Pi.one_apply, star_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast; omega

lemma carayol_exists_maps_of_riemann {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {r : ℕ} (hr : 2 ≤ r)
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
    {K : Type} [Fintype K] {a b : Bool ⊕ K → 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)}
    (ha : ∑ l, star (a l).1 * (a l).1 = (r : 𝓞 _) ∧ ∑ l, star (a l).1 * (a l).2 = 0)
    (hb : ∑ l, star (b l).1 * (b l).1 = (r : 𝓞 _) ∧ ∑ l, star (b l).1 * (b l).2 = 0)
    (ha_inl : ∀ l : Bool, a (.inl l) = (1, 0)) (hb_inl : ∀ l : Bool, b (.inl l) = (1, 0))
    (ψ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → (A ⊗ A ⟶ A))
    (hψ : ∀ l n y z, lift (e n z) (e n y) ≫ ψ l =
      e n (Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs b a l).1 z +
        Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs b a l).2 y)) :
    ∃ G : (Bool ⊕ K) ⊕ (Bool ⊕ K) → (A ⊗ A ⟶ A),
      (∀ l n y z, lift (e n z) (e n y) ≫ G l =
        e n (Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs a b l).1 z +
          Fcm n (New.ThetaTori.ThetaTorus.doubledCoeffs a b l).2 y)) ∧
      (New.LineBundle.pi fun l ↦ N.pull (G l).left).picClass =
        (New.LineBundle.pi fun l ↦ N.pull (ψ l).left).picClass := by
  let comb (n : C.κ) (c : 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d))
      (z y : carayolTangentSpace F) : carayolTangentSpace F := Fcm n c.1 z + Fcm n c.2 y
  have h_loc {a' b' : Bool ⊕ K → 𝓞 (cmCompositum F d) × 𝓞 (cmCompositum F d)}
      (ha' : ∑ l, star (a' l).1 * (a' l).1 = (r : 𝓞 _) ∧ ∑ l, star (a' l).1 * (a' l).2 = 0)
      (hb' : ∑ l, star (b' l).1 * (b' l).1 = (r : 𝓞 _) ∧ ∑ l, star (b' l).1 * (b' l).2 = 0)
      (hb'_inl : ∀ l : Bool, b' (.inl l) = (1, 0)) :
      New.Variety.ThetaNull.IsLocalCombination C.J
        (fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦
          (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
        (fun s (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → C.J) ↦ ∏ l, C.fiberCoords s.1.1
          (comb s.1.1 (New.ThetaTori.ThetaTorus.doubledCoeffs a' b' l) s.2 s.1.2) (μ l))
        (fun s (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → C.J) ↦ ∏ l, C.fiberCoords s.1.1
          (comb s.1.1 (New.ThetaTori.ThetaTorus.doubledCoeffs b' a' l) s.2 s.1.2) (μ l)) := by
    intro μ t
    obtain ⟨U, hU, μ', r_fn, hr_fn, h_sum⟩ := carayol_exists_isRegularOn_pel_riemann hr C incl π hT
      hη_over hP h_index hact hodd eT heT_Fcm hΛ hL₀ hθ₀ hpt0 hcoords0 ha' hb' hb'_inl μ
      ((A ⊗ A).hom t)
    refine ⟨(A ⊗ A).hom ⁻¹ᵁ U, hU, μ', r_fn.pull (A ⊗ A).hom, hr_fn.pull (A ⊗ A).hom, fun s hs ↦ ?_⟩
    have h_base : (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left ≫ (A ⊗ A).hom = η s.1.1 := Over.w _
    rw [New.landsIn_preimage, h_base] at hs
    simp_rw [comb, hfib]
    simpa [New.PointFn.pull, h_base] using h_sum s.1.1 s.1.2 s.2 hs
  exact exists_carayol_maps_of_localCombination hN he_coords he_pairs ψ hψ
    (h_loc ha hb hb_inl) (h_loc hb ha ha_inl)

lemma carayol_exists_maps_of_op_riemann {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {r : ℕ} (hr : 2 ≤ r) {R_sub : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    (C : CarayolComplexPointData F d R_sub) [AddCommGroup C.J] [Fintype C.J] (incl : C.J → C.I)
    {M : Scheme} (π : M ⟶ Spec (CommRingCat.of R_sub)) (hT : IsUnit (Nat.card C.J : R_sub))
    {emb : CommRingCat.of R_sub ⟶ CommRingCat.of ℂ} {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M)}
    (hη_over : ∀ n, η n ≫ π = Spec.map emb) {P : C.I → New.LineBundle M C.J} (hP : ∀ a, (P a).IsLinearSystem)
    (h_index : ∀ (s : M) (a : C.J), ∃ o : C.J, CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧ CarayolIsNonvanishingIndex incl P s (a - o))
    {A : Over M} {N : New.LineBundle A.left C.J} (hN : N.IsProjEmbedding A.hom)
    {e : ∀ n : C.κ, carayolTangentSpace F → (Over.mk (η n) ⟶ A)} (he_coords : ∀ n u, N.IsHomogeneousCoords (e n u).left (C.fiberCoords n u))
    (he_pairs : New.IsSeparatingFamily fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
    {L : C.κ → Submodule ℤ (carayolTangentSpace F)} [∀ n, New.IsFullRankLattice (L n)] {B : ∀ n, New.ThetaTori.LatticeForm (L n)}
    {Fcm : ∀ _n, 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (L n) (B n) (Fcm n) (carayolHalfInt F d)) (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ C.J) {Λ : ∀ n, AddSubgroup (CarayolDualTorsion (B n))}
    (hΛ : ∀ n (x : (B n).dualLattice), QuotientAddGroup.mk x ∈ Λ n ↔ ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Λ n → (B n).riemannPhase x y = 1)
    (hL₀ : ∀ _n, carayolRTorsionLattice (L _n) r ≤ lagrangianLattice (B _n) (Λ _n)) {θ₀ : C.κ → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B n).thetaSpace (L := lagrangianLattice (B n) (Λ n)) (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    {pt0 : C.κ → carayolTangentSpace F} (hpt0 : ∀ n, pt0 n ∈ L n)
    (hcoords0 : ∀ n, (P (incl 0)).IsHomogeneousCoords (η n) (fun t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt0 n)))
    (hfib : ∀ n u (t : C.J), C.fiberCoords n u t = carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u)
    {K : Type} [Fintype K]
    (pOp qOp : C.κ → Bool ⊕ K → (carayolTangentSpace F →L[ℂ] carayolTangentSpace F) × (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (pAdj qAdj : C.κ → Bool ⊕ K → (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hpL : ∀ n l, ∀ x ∈ L n, (pOp n l).1 x ∈ L n ∧ pAdj n l x ∈ L n) (hqL : ∀ n l, ∀ x ∈ L n, (qOp n l).1 x ∈ L n ∧ qAdj n l x ∈ L n)
    (hp_adj : ∀ n l u v, B n ((pOp n l).1 u) v = B n u (pAdj n l v)) (hq_adj : ∀ n l u v, B n ((qOp n l).1 u) v = B n u (qAdj n l v))
    (hp_comm : ∀ n l u, (pOp n l).1 (Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) u) = Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) ((pOp n l).1 u))
    (hq_comm : ∀ n l u, (qOp n l).1 (Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) u) = Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) ((qOp n l).1 u))
    (hp_sum : ∀ n, (∀ u, ∑ l, pAdj n l ((pOp n l).1 u) = r • u) ∧ ∀ u, ∑ l, pAdj n l ((pOp n l).2 u) = 0)
    (hq_sum : ∀ n, (∀ u, ∑ l, qAdj n l ((qOp n l).1 u) = r • u) ∧ ∀ u, ∑ l, qAdj n l ((qOp n l).2 u) = 0)
    (hp_inl : ∀ n (l : Bool), pOp n (.inl l) = (ContinuousLinearMap.id ℂ _, 0)) (hq_inl : ∀ n (l : Bool), qOp n (.inl l) = (ContinuousLinearMap.id ℂ _, 0))
    {φp φq φpAdj φqAdj : Bool ⊕ K → C.J →+ C.J}
    (hφp : ∀ n l (x : (B n).dualLattice) (hx : (pOp n l).1 x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨(pOp n l).1 x.1, hx⟩) = φp l (eT n (QuotientAddGroup.mk x)))
    (hφq : ∀ n l (x : (B n).dualLattice) (hx : (qOp n l).1 x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨(qOp n l).1 x.1, hx⟩) = φq l (eT n (QuotientAddGroup.mk x)))
    (hφpAdj : ∀ n l (x : (B n).dualLattice) (hx : pAdj n l x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨pAdj n l x.1, hx⟩) = φpAdj l (eT n (QuotientAddGroup.mk x)))
    (hφqAdj : ∀ n l (x : (B n).dualLattice) (hx : qAdj n l x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨qAdj n l x.1, hx⟩) = φqAdj l (eT n (QuotientAddGroup.mk x)))
    (hφp_inl : ∀ l : Bool, φpAdj (.inl l) = AddMonoidHom.id C.J) (hφq_inl : ∀ l : Bool, φqAdj (.inl l) = AddMonoidHom.id C.J)
    (ψ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → (A ⊗ A ⟶ A))
    (hψ : ∀ l n y z, lift (e n z) (e n y) ≫ ψ l = e n ((carayolDoubledOp (qOp n) (pOp n) l).1 z + (carayolDoubledOp (qOp n) (pOp n) l).2 y)) :
    ∃ G : (Bool ⊕ K) ⊕ (Bool ⊕ K) → (A ⊗ A ⟶ A),
      (∀ l n y z, lift (e n z) (e n y) ≫ G l = e n ((carayolDoubledOp (pOp n) (qOp n) l).1 z + (carayolDoubledOp (pOp n) (qOp n) l).2 y)) ∧
      (New.LineBundle.pi fun l ↦ N.pull (G l).left).picClass = (New.LineBundle.pi fun l ↦ N.pull (ψ l).left).picClass := by
  have h_loc (p' q' : C.κ → Bool ⊕ K → (carayolTangentSpace F →L[ℂ] carayolTangentSpace F) × (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
      (pA' qA' : C.κ → Bool ⊕ K → (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
      (hpL' : ∀ n l, ∀ x ∈ L n, (p' n l).1 x ∈ L n ∧ pA' n l x ∈ L n) (hqL' : ∀ n l, ∀ x ∈ L n, (q' n l).1 x ∈ L n ∧ qA' n l x ∈ L n)
      (hp_adj' : ∀ n l u v, B n ((p' n l).1 u) v = B n u (pA' n l v)) (hq_adj' : ∀ n l u v, B n ((q' n l).1 u) v = B n u (qA' n l v))
      (hp_comm' : ∀ n l u, (p' n l).1 (Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) u) = Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) ((p' n l).1 u))
      (hq_comm' : ∀ n l u, (q' n l).1 (Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) u) = Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) ((q' n l).1 u))
      (hp_sum' : ∀ n, (∀ u, ∑ l, pA' n l ((p' n l).1 u) = r • u) ∧ ∀ u, ∑ l, pA' n l ((p' n l).2 u) = 0)
      (hq_sum' : ∀ n, (∀ u, ∑ l, qA' n l ((q' n l).1 u) = r • u) ∧ ∀ u, ∑ l, qA' n l ((q' n l).2 u) = 0)
      (hq_inl' : ∀ n (l : Bool), q' n (.inl l) = (ContinuousLinearMap.id ℂ _, 0))
      {φp' φq' φpA' φqA' : Bool ⊕ K → C.J →+ C.J}
      (hφp' : ∀ n l (x : (B n).dualLattice) (hx : (p' n l).1 x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨(p' n l).1 x.1, hx⟩) = φp' l (eT n (QuotientAddGroup.mk x)))
      (hφq' : ∀ n l (x : (B n).dualLattice) (hx : (q' n l).1 x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨(q' n l).1 x.1, hx⟩) = φq' l (eT n (QuotientAddGroup.mk x)))
      (hφpA' : ∀ n l (x : (B n).dualLattice) (hx : pA' n l x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨pA' n l x.1, hx⟩) = φpA' l (eT n (QuotientAddGroup.mk x)))
      (hφqA' : ∀ n l (x : (B n).dualLattice) (hx : qA' n l x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨qA' n l x.1, hx⟩) = φqA' l (eT n (QuotientAddGroup.mk x)))
      (hφq_inl' : ∀ l : Bool, φqA' (.inl l) = AddMonoidHom.id C.J) :
      New.Variety.ThetaNull.IsLocalCombination C.J (fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦ (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left)
        (fun s (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → C.J) ↦ ∏ l, C.fiberCoords s.1.1 ((carayolDoubledOp (p' s.1.1) (q' s.1.1) l).1 s.2 + (carayolDoubledOp (p' s.1.1) (q' s.1.1) l).2 s.1.2) (μ l))
        (fun s (μ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → C.J) ↦ ∏ l, C.fiberCoords s.1.1 ((carayolDoubledOp (q' s.1.1) (p' s.1.1) l).1 s.2 + (carayolDoubledOp (q' s.1.1) (p' s.1.1) l).2 s.1.2) (μ l)) := by
    intro μ t
    obtain ⟨U, hU, μ', r_fn, hr_fn, h_sum⟩ := carayol_exists_isRegularOn_op_riemann hr C incl π hT hη_over hP h_index hact hodd eT hΛ hL₀ hθ₀ hpt0 hcoords0
      p' q' pA' qA' hpL' hqL' hp_adj' hq_adj' hp_comm' hq_comm' hp_sum' hq_sum' hq_inl' hφp' hφq' hφpA' hφqA' hφq_inl' μ ((A ⊗ A).hom t)
    refine ⟨(A ⊗ A).hom ⁻¹ᵁ U, hU, μ', r_fn.pull (A ⊗ A).hom, hr_fn.pull (A ⊗ A).hom, fun s hs ↦ ?_⟩
    have h_base : (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left ≫ (A ⊗ A).hom = η s.1.1 := Over.w _
    rw [New.landsIn_preimage, h_base] at hs; simp_rw [hfib]; simpa [New.PointFn.pull, h_base] using h_sum s.1.1 s.1.2 s.2 hs
  exact exists_carayol_maps_of_localCombination hN he_coords he_pairs ψ hψ
    (h_loc pOp qOp pAdj qAdj hpL hqL hp_adj hq_adj hp_comm hq_comm hp_sum hq_sum hq_inl hφp hφq hφpAdj hφqAdj hφq_inl)
    (h_loc qOp pOp qAdj pAdj hqL hpL hq_adj hp_adj hq_comm hp_comm hq_sum hp_sum hp_inl hφq hφp hφqAdj hφpAdj hφp_inl)

end Lib.HilbertGalois.Carayol
