module

public import Lib.HilbertGalois.Carayol.CarayolPeakCharts
public import Lib.HilbertGalois.Carayol.CarayolQuatActionProps
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.HilbertGalois.Carayol.CarayolAbelianFibre
import Lib.HilbertGalois.Carayol.CarayolAbelianLaws
import Lib.HilbertGalois.Carayol.CarayolUniversalAbelian

/-! Upgrade of the flat theta closure `A → M` to a `4g`-dimensional `𝓞 E_d`-abelian scheme
with `CarayolClassLaws`, `𝓞 E_d`-linear level sections `σ`, and scaled `𝒪`-endomorphisms
`m_D • FD q`. -/
@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule MonoidalCategory
  CartesianMonoidalCategory
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayol_exists_scaled_quatGen_map {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {S_bad : Finset (New.FinPlace F)} {N₀ r : ℕ} (hr3 : 3 ≤ r)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w}
    (C : CarayolComplexPointData F d (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw))
    [AddCommGroup C.J] [Fintype C.J] (incl : C.J → C.I)
    {M : Scheme} (π : M ⟶ Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw)))
    (hT : IsUnit (Nat.card C.J : carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw))
    {emb : CommRingCat.of (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw) ⟶ CommRingCat.of ℂ}
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M)} (hη_over : ∀ n, η n ≫ π = Spec.map emb)
    {P : C.I → New.LineBundle M C.J} (hP : ∀ a, (P a).IsLinearSystem)
    (h_index : ∀ (s : M) (a : C.J), ∃ o : C.J,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    {A : Over M} [New.AddObj A] {N : New.LineBundle A.left C.J} (hN : N.IsProjEmbedding A.hom)
    {ε : ∀ n : C.κ, carayolTangentSpace F →+ (Over.mk (η n) ⟶ A)}
    (he_coords : ∀ n u, N.IsHomogeneousCoords (ε n u).left (C.fiberCoords n u))
    (he_pairs : New.IsSeparatingFamily fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦
      (lift (ε s.1.1 s.2) (ε s.1.1 s.1.2)).left)
    (zOf : C.κ → UpperHalfPlane) (fOf : C.κ → CarayolSignedFrame d e₀)
    [∀ n, New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))]
    {B : ∀ n : C.κ, New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))}
    {Fcm : ∀ _n : C.κ, 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hB : ∀ n u v, B n u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) (r ^ 2 * N₀) (zOf n) u v)
    (hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d (zOf n) c u)
    (hact : ∀ n, New.ThetaTori.IsHermitianAction _ (B n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ C.J)
    (heT_quat : ∀ q : carayolAlg D (cmCompositum F d),
      q ∈ carayolOrder 𝒪 d → carayolInv P_pel.α q ∈ carayolOrder 𝒪 d →
      ∃ φ_q : C.J →+ C.J,
        ∀ (n : C.κ) (x : (B n).dualLattice)
          (hx : carayolQuatActionFun d e₀ (zOf n) q x.1 ∈ (B n).dualLattice),
          eT n (QuotientAddGroup.mk ⟨carayolQuatActionFun d e₀ (zOf n) q x.1, hx⟩) =
            φ_q (eT n (QuotientAddGroup.mk x)))
    {Λ : ∀ n, AddSubgroup (CarayolDualTorsion (B n))}
    (hΛ : ∀ n (x : (B n).dualLattice), QuotientAddGroup.mk x ∈ Λ n ↔
      ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Λ n → (B n).riemannPhase x y = 1)
    (hL₀ : ∀ n, carayolRTorsionLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n)) r ≤
      lagrangianLattice (B n) (Λ n))
    {θ₀ : C.κ → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B n).thetaSpace (L := lagrangianLattice (B n) (Λ n))
      (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    {pt0 : C.κ → carayolTangentSpace F}
    (hpt0 : ∀ n, pt0 n ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))
    (hcoords0 : ∀ n, (P (incl 0)).IsHomogeneousCoords (η n) (fun t ↦
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt0 n)))
    (hfib : ∀ n u (t : C.J), C.fiberCoords n u t =
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u)
    {a_k : carayolAlg D (cmCompositum F d)} {n_k : ℕ} {b_k : Fin n_k → carayolAlg D (cmCompositum F d)}
    (ha_ord : a_k ∈ carayolOrder 𝒪 d ∧ carayolInv P_pel.α a_k ∈ carayolOrder 𝒪 d)
    (hb_ord : ∀ l, b_k l ∈ carayolOrder 𝒪 d ∧ carayolInv P_pel.α (b_k l) ∈ carayolOrder 𝒪 d)
    {l₁ l₂ : Fin n_k} (hl₁₂ : l₁ ≠ l₂) (hbl₁ : b_k l₁ = 1) (hbl₂ : b_k l₂ = 1)
    (hsum : carayolInv P_pel.α a_k * a_k + ∑ l, carayolInv P_pel.α (b_k l) * b_k l = (r : carayolAlg D _)) :
    ∃ f_k : A ⟶ A, ∀ n u, ε n u ≫ f_k = ε n (carayolQuatActionFun d e₀ (zOf n) a_k u) := by
  classical
  let E := cmCompositum F d
  have hinv_invol : ∀ x : carayolAlg D E, carayolInv P_pel.α (carayolInv P_pel.α x) = x :=
    carayolInv_involutive (P_pel.star_base D.a) (P_pel.star_base D.b) P_pel.α_herm
  have hinv_zero : carayolInv P_pel.α (0 : carayolAlg D E) = 0 := by
    simp [carayolInv, show carayolStar (0 : carayolAlg D E) = 0 from by ext <;> simp [carayolStar]]
  have hinv_one : carayolInv P_pel.α (1 : carayolAlg D E) = 1 := by
    rw [carayolInv, show carayolStar (1 : carayolAlg D E) = 1 from by ext <;> simp [carayolStar],
      mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let K := (Unit ⊕ {l : Fin n_k // l ≠ l₁ ∧ l ≠ l₂}) ⊕ Fin (r - 2)
  let p_alg : Bool ⊕ K → carayolAlg D E :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (Sum.elim (fun _ ↦ a_k) (fun l ↦ b_k l.1)) (fun _ ↦ 0))
  let q_alg : Bool ⊕ K → carayolAlg D E :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
  have hp_ord (x : Bool ⊕ K) : p_alg x ∈ carayolOrder 𝒪 d ∧ carayolInv P_pel.α (p_alg x) ∈ carayolOrder 𝒪 d := by
    rcases x with _ | ((_ | l) | _)
    · exact ⟨(carayolOrder 𝒪 d).one_mem, hinv_one ▸ (carayolOrder 𝒪 d).one_mem⟩
    · exact ha_ord
    · exact hb_ord l.1
    · exact ⟨(carayolOrder 𝒪 d).zero_mem, hinv_zero ▸ (carayolOrder 𝒪 d).zero_mem⟩
  have hq_ord (x : Bool ⊕ K) : q_alg x ∈ carayolOrder 𝒪 d ∧ carayolInv P_pel.α (q_alg x) ∈ carayolOrder 𝒪 d := by
    rcases x with _ | (_ | _)
    · exact ⟨(carayolOrder 𝒪 d).one_mem, hinv_one ▸ (carayolOrder 𝒪 d).one_mem⟩
    · exact ⟨(carayolOrder 𝒪 d).zero_mem, hinv_zero ▸ (carayolOrder 𝒪 d).zero_mem⟩
    · exact ⟨(carayolOrder 𝒪 d).one_mem, hinv_one ▸ (carayolOrder 𝒪 d).one_mem⟩
  have hp_alg_sum : ∑ x : Bool ⊕ K, carayolInv P_pel.α (p_alg x) * p_alg x = (r : carayolAlg D E) := by
    let g : Fin n_k → carayolAlg D E := fun l ↦ carayolInv P_pel.α (b_k l) * b_k l
    have hsplit : ∑ l : Fin n_k, g l = g l₁ + g l₂ + ∑ l : {l : Fin n_k // l ≠ l₁ ∧ l ≠ l₂}, g l.1 := by
      have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ l₁)
      have h2 := Finset.add_sum_erase (Finset.univ.erase l₁) g (Finset.mem_erase.mpr ⟨hl₁₂.symm, Finset.mem_univ l₂⟩)
      have hf : (Finset.univ.erase l₁).erase l₂ = Finset.univ.filter (fun l : Fin n_k ↦ l ≠ l₁ ∧ l ≠ l₂) := by
        ext l; simp [and_comm]
      rw [← h1, ← h2, hf, ← Finset.sum_subtype (Finset.univ.filter (fun l : Fin n_k ↦ l ≠ l₁ ∧ l ≠ l₂))
        (fun l ↦ by simp) (fun l ↦ g l), add_assoc]
    have hg1 : g l₁ = 1 := by simp [g, hbl₁, hinv_one]
    have hg2 : g l₂ = 1 := by simp [g, hbl₂, hinv_one]
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [p_alg, Sum.elim_inl, Sum.elim_inr, hinv_one, hinv_zero, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [← hsum, hsplit, hg1, hg2]; abel
  have hq_alg_sum : ∑ x : Bool ⊕ K, carayolInv P_pel.α (q_alg x) * q_alg x = (r : carayolAlg D E) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    simp only [q_alg, Sum.elim_inl, Sum.elim_inr, hinv_one, hinv_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hr2 : (2 : carayolAlg D E) + ((r - 2 : ℕ) : carayolAlg D E) = (r : carayolAlg D E) := by
      rw [show (2 : carayolAlg D E) = ((2 : ℕ) : carayolAlg D E) by norm_num, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    simpa [one_add_one_eq_two] using hr2
  let φn (n : C.κ) := carayolQuatActionHom hindef d e₀ (zOf n)
  have hφ_eq (n : C.κ) (q : carayolAlg D E) (u : carayolTangentSpace F) :
      φn n q u = carayolQuatActionFun d e₀ (zOf n) q u := rfl
  let pOp (n : C.κ) (x : Bool ⊕ K) := (φn n (p_alg x), (0 : carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
  let pAdj (n : C.κ) (x : Bool ⊕ K) := φn n (carayolInv P_pel.α (p_alg x))
  let qOp (n : C.κ) (x : Bool ⊕ K) := (φn n (q_alg x), (0 : carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
  let qAdj (n : C.κ) (x : Bool ⊕ K) := φn n (carayolInv P_pel.α (q_alg x))
  have h_props (n : C.κ) (q : carayolAlg D E) :=
    carayolQuatActionFun_props hindef 𝒪 d P_pel (b := b) hα_unit (r ^ 2 * N₀) (fOf n) (zOf n) q
  have h_lat (n : C.κ) (q : carayolAlg D E) (hq : q ∈ carayolOrder 𝒪 d) (w)
      (hw : w ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n)) :
      φn n q w ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n) := by
    obtain ⟨FD, hFD, _, _, hFD_lat, _⟩ := h_props n q; simpa [hφ_eq, hFD] using hFD_lat hq w hw
  have h_adj (n : C.κ) (q : carayolAlg D E) (u v : carayolTangentSpace F) :
      B n (φn n q u) v = B n u (φn n (carayolInv P_pel.α q) v) := by
    obtain ⟨FD, hFD, _, _, _, hFD_adj⟩ := h_props n q
    rw [hB n, hB n]; simpa [hφ_eq, hFD] using hFD_adj u v
  have h_comm (n : C.κ) (q : carayolAlg D E) (c : 𝓞 E) (u : carayolTangentSpace F) :
      φn n q (Fcm n c u) = Fcm n c (φn n q u) := by
    obtain ⟨FD, hFD, hFD_cm, _, _, _⟩ := h_props n q
    rw [hFcm n, hFcm n]; simpa [hφ_eq, hFD] using hFD_cm c u
  have h_sum_fn (f_alg : Bool ⊕ K → carayolAlg D E)
      (hf : ∑ x, carayolInv P_pel.α (f_alg x) * f_alg x = (r : carayolAlg D E)) (n : C.κ) (u : carayolTangentSpace F) :
      ∑ x, φn n (carayolInv P_pel.α (f_alg x)) (φn n (f_alg x) u) = r • u := by
    have h1 := congrArg (fun q ↦ φn n q u) hf
    simpa [map_sum, map_mul, map_natCast, ContinuousLinearMap.mul_apply'] using h1
  have h_ex_dual (q : carayolAlg D E) (hq : q ∈ carayolOrder 𝒪 d ∧ carayolInv P_pel.α q ∈ carayolOrder 𝒪 d) :
      ∃ φ_q : C.J →+ C.J, ∀ (n : C.κ) (x : (B n).dualLattice) (hx : φn n q x.1 ∈ (B n).dualLattice),
        eT n (QuotientAddGroup.mk ⟨φn n q x.1, hx⟩) = φ_q (eT n (QuotientAddGroup.mk x)) := by
    by_cases hq1 : q = 1
    · refine ⟨AddMonoidHom.id C.J, fun n x hx ↦ ?_⟩
      subst hq1; simp only [map_one, one_apply_eq_self, AddMonoidHom.id_apply]
    · exact heT_quat q hq.1 hq.2
  have hφp_ex (x : Bool ⊕ K) := h_ex_dual (p_alg x) (hp_ord x)
  have hφq_ex (x : Bool ⊕ K) := h_ex_dual (q_alg x) (hq_ord x)
  have hφpA_ex (x : Bool ⊕ K) := h_ex_dual (carayolInv P_pel.α (p_alg x)) ⟨(hp_ord x).2, (hinv_invol _).symm ▸ (hp_ord x).1⟩
  have hφqA_ex (x : Bool ⊕ K) := h_ex_dual (carayolInv P_pel.α (q_alg x)) ⟨(hq_ord x).2, (hinv_invol _).symm ▸ (hq_ord x).1⟩
  choose φp hφp using hφp_ex; choose φq hφq using hφq_ex
  let φpAdj : Bool ⊕ K → C.J →+ C.J := fun x ↦ match x with
    | .inl _ => AddMonoidHom.id C.J
    | .inr k => (hφpA_ex (.inr k)).choose
  let φqAdj : Bool ⊕ K → C.J →+ C.J := fun x ↦ match x with
    | .inl _ => AddMonoidHom.id C.J
    | .inr k => (hφqA_ex (.inr k)).choose
  have hφpA_spec (n : C.κ) (x : Bool ⊕ K) (v : (B n).dualLattice) (hv : pAdj n x v.1 ∈ (B n).dualLattice) :
      eT n (QuotientAddGroup.mk ⟨pAdj n x v.1, hv⟩) = φpAdj x (eT n (QuotientAddGroup.mk v)) := by
    cases x with
    | inl b' =>
      have hp1 : pAdj n (.inl b') v.1 = v.1 := by simp [pAdj, p_alg, hinv_one]
      have hsub : (⟨pAdj n (.inl b') v.1, hv⟩ : (B n).dualLattice) = v := Subtype.ext hp1
      rw [hsub]; rfl
    | inr k => exact (hφpA_ex (.inr k)).choose_spec n v hv
  have hφqA_spec (n : C.κ) (x : Bool ⊕ K) (v : (B n).dualLattice) (hv : qAdj n x v.1 ∈ (B n).dualLattice) :
      eT n (QuotientAddGroup.mk ⟨qAdj n x v.1, hv⟩) = φqAdj x (eT n (QuotientAddGroup.mk v)) := by
    cases x with
    | inl b' =>
      have hq1 : qAdj n (.inl b') v.1 = v.1 := by simp [qAdj, q_alg, hinv_one]
      have hsub : (⟨qAdj n (.inl b') v.1, hv⟩ : (B n).dualLattice) = v := Subtype.ext hq1
      rw [hsub]; rfl
    | inr k => exact (hφqA_ex (.inr k)).choose_spec n v hv
  let ψ : (Bool ⊕ K) ⊕ (Bool ⊕ K) → (A ⊗ A ⟶ A) := Sum.elim (fun _ ↦ 0)
    (Sum.elim (fun _ ↦ fst A A) (Sum.elim (fun _ ↦ 0) (fun _ ↦ fst A A)))
  have hψ (l : (Bool ⊕ K) ⊕ (Bool ⊕ K)) (n : C.κ) (y z : carayolTangentSpace F) :
      lift (ε n z) (ε n y) ≫ ψ l =
        ε n ((carayolDoubledOp (qOp n) (pOp n) l).1 z + (carayolDoubledOp (qOp n) (pOp n) l).2 y) := by
    rcases l with _ | (_ | (_ | _)) <;>
      simp [ψ, carayolDoubledOp, pOp, qOp, q_alg, φn]
  obtain ⟨G, hG, -⟩ := carayol_exists_maps_of_op_riemann (by omega) C incl π hT hη_over hP h_index hN
    (fun n u ↦ he_coords n u) he_pairs hact hodd eT hΛ hL₀ hθ₀ hpt0 hcoords0 hfib
    pOp qOp pAdj qAdj
    (fun n x w hw ↦ ⟨h_lat n (p_alg x) (hp_ord x).1 w hw, h_lat n _ (hp_ord x).2 w hw⟩)
    (fun n x w hw ↦ ⟨h_lat n (q_alg x) (hq_ord x).1 w hw, h_lat n _ (hq_ord x).2 w hw⟩)
    (fun n x u v ↦ h_adj n (p_alg x) u v) (fun n x u v ↦ h_adj n (q_alg x) u v)
    (fun n x u ↦ h_comm n (p_alg x) _ u) (fun n x u ↦ h_comm n (q_alg x) _ u)
    (fun n ↦ ⟨h_sum_fn p_alg hp_alg_sum n, fun u ↦ by simp [pOp]⟩)
    (fun n ↦ ⟨h_sum_fn q_alg hq_alg_sum n, fun u ↦ by simp [qOp]⟩)
    (fun n _ ↦ by simp [pOp, p_alg, ContinuousLinearMap.one_def])
    (fun n _ ↦ by simp [qOp, q_alg, ContinuousLinearMap.one_def])
    (fun n x v hv ↦ hφp x n v hv) (fun n x v hv ↦ hφq x n v hv)
    hφpA_spec hφqA_spec (fun _ ↦ rfl) (fun _ ↦ rfl) ψ hψ
  refine ⟨lift (𝟙 A) (𝟙 A) ≫ G (.inr (.inr (.inl (.inl ())))), fun n u ↦ ?_⟩
  simpa [← Category.assoc, carayolDoubledOp, pOp, p_alg, hφ_eq] using hG (.inr (.inr (.inl (.inl ())))) n u u

theorem exists_carayol_abelianScheme_and_scaled_quatAct {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {S_bad : Finset (New.FinPlace F)} {N₀ r m_D i_cut : ℕ} (hr3 : 3 ≤ r) (hm_pos : 0 < m_D)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w}
    {C : CarayolComplexPointData F d (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw)}
    [AddCommGroup C.J] [AddCommGroup C.I] [Module (𝓞 (cmCompositum F d)) C.I] (incl : C.J → C.I)
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw)))}
    [IsProper M.hom] [AlgebraicGeometry.IsReduced M.left] [IsLocallyNoetherian M.left]
    {ι : Type} [Finite ι] (j : ι → C.κ)
    {η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_sep : New.IsSeparatingFamily η)
    (hη_over : ∀ n, η n ≫ M.hom = Spec.map C.emb)
    (hη_dense : New.IsDenseFamily fun i ↦ η (j i))
    (hT : IsUnit (Nat.card C.J : carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw))
    {P : C.I → New.LineBundle M.left C.J} (hP : ∀ a, (P a).IsLinearSystem)
    (hcoords : ∀ n a, (P a).IsHomogeneousCoords (η n) (C.levelCoords n a))
    {A : Over M.left} {N : New.LineBundle A.left C.J}
    {e : ∀ n : C.κ, carayolTangentSpace F → (Over.mk (η n) ⟶ A)}
    (hfc : New.Variety.ThetaNull.IsFlatClosure C.fiberCoords N e)
    (h_index : ∀ (s : M.left) (a : C.J), ∃ o : C.J,
      CarayolIsNonvanishingIndex incl P s o ∧ CarayolIsNonvanishingIndex incl P s (-o) ∧
      CarayolIsNonvanishingIndex incl P s (a - o))
    (zOf : C.κ → UpperHalfPlane) (fOf : C.κ → CarayolSignedFrame d e₀)
    {B : ∀ n : C.κ, New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))}
    {Fcm : ∀ _n : C.κ, 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hB : ∀ n u v, B n u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) (r ^ 2 * N₀) (zOf n) u v)
    (hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d (zOf n) c u)
    (hact : ∀ n, New.ThetaTori.IsHermitianAction _ (B n) (Fcm n) (carayolHalfInt F d))
    (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ C.J)
    (heT_Fcm : ∀ c : 𝓞 (cmCompositum F d), ∃ φ_c : C.J →+ C.J,
      ∀ (n : C.κ) (x : (B n).dualLattice) (hx : Fcm n c x.1 ∈ (B n).dualLattice),
        eT n (QuotientAddGroup.mk ⟨Fcm n c x.1, hx⟩) = φ_c (eT n (QuotientAddGroup.mk x)))
    (heT_quat : ∀ q : carayolAlg D (cmCompositum F d),
      q ∈ carayolOrder 𝒪 d → carayolInv P_pel.α q ∈ carayolOrder 𝒪 d →
      ∃ φ_q : C.J →+ C.J,
        ∀ (n : C.κ) (x : (B n).dualLattice)
          (hx : carayolQuatActionFun d e₀ (zOf n) q x.1 ∈ (B n).dualLattice),
          eT n (QuotientAddGroup.mk ⟨carayolQuatActionFun d e₀ (zOf n) q x.1, hx⟩) =
            φ_q (eT n (QuotientAddGroup.mk x)))
    {Λ : ∀ n, AddSubgroup (CarayolDualTorsion (B n))}
    (hΛ : ∀ n (x : (B n).dualLattice), QuotientAddGroup.mk x ∈ Λ n ↔
      ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Λ n → (B n).riemannPhase x y = 1)
    (hL₀ : ∀ n, carayolRTorsionLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n)) r ≤
      lagrangianLattice (B n) (Λ n))
    {θ₀ : C.κ → carayolTangentSpace F → ℂ}
    (hθ₀ : ∀ n, θ₀ n ∈ (B n).thetaSpace (L := lagrangianLattice (B n) (Λ n))
      (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0)
    {pt : C.κ → C.I → carayolTangentSpace F}
    (hpt_incl : ∀ n (t : C.J), pt n (incl t) - ((eT n).symm t).out.1 ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))
    (hpt_zero : ∀ n, pt n (incl 0) ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))
    (hpt_add : ∀ n (a₁ a₂ : C.I),
      pt n (a₁ + a₂) - (pt n a₁ + pt n a₂) ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))
    (hpt_E : ∀ n (c : 𝓞 (cmCompositum F d)) (a : C.I),
      pt n (c • a) - Fcm n c (pt n a) ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n))
    (hfib : ∀ n u (t : C.J), C.fiberCoords n u t =
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u)
    (hlev : ∀ n (a : C.I) (t : C.J), C.levelCoords n a t = C.fiberCoords n (pt n a) t)
    (h_pad_one : New.Variety.HasPadding (cmCompositum F d) r 1)
    (h_pad_beta : New.Variety.HasPadding (cmCompositum F d) r (carayolHalfInt F d))
    (h_pad_D : ∃ (ι_D : Type) (_ : Fintype ι_D) (g_D : ι_D → 𝒪.carrier),
      AddSubgroup.closure (Set.range g_D) = ⊤ ∧
      ∀ k : ι_D, ∃ (n_k : ℕ) (b_k : Fin n_k → carayolAlg D (cmCompositum F d)),
        let a_k : carayolAlg D (cmCompositum F d) :=
          (m_D : ℤ) • quatMap (algebraMap F (cmCompositum F d)) (g_D k).val
        a_k ∈ carayolOrder 𝒪 d ∧ carayolInv P_pel.α a_k ∈ carayolOrder 𝒪 d ∧
        (∀ l, b_k l ∈ carayolOrder 𝒪 d ∧ carayolInv P_pel.α (b_k l) ∈ carayolOrder 𝒪 d) ∧
        (∃ l₁ l₂ : Fin n_k, l₁ ≠ l₂ ∧ b_k l₁ = 1 ∧ b_k l₂ = 1) ∧
        carayolInv P_pel.α a_k * a_k + ∑ l, carayolInv P_pel.α (b_k l) * b_k l = (r : carayolAlg D _)) :
    ∃ (_ : New.IsAbelianScheme A) (_ : New.ModuleObj (𝓞 (cmCompositum F d)) A)
      (ε : ∀ n : C.κ, carayolTangentSpace F →+ (Over.mk (η n) ⟶ A))
      (σ : C.I →ₗ[𝓞 (cmCompositum F d)] (𝟙_ (Over M.left) ⟶ A))
      (fD_scaled : 𝒪.carrier → (A ⟶ A)),
      e = (fun n u ↦ ε n u) ∧ CarayolClassLaws (F := F) (d := d) N.picClass ∧
      SmoothOfRelativeDimension (carayolAbelianDim F) A.hom ∧
      (∀ a, N.pull (σ a).left = P a) ∧
      (∀ a n, toUnit (Over.mk (η n)) ≫ σ a = e n (pt n a)) ∧
      (∀ n u, ε n u = 0 ↔ u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n)) ∧
      (∀ c n u, c • e n u = e n (carayolCMActionFun τ₀ (fun _ ↦ -1) d (zOf n) c u)) ∧
      (∀ q n u, e n u ≫ fD_scaled q = e n ((m_D : ℤ) •
        carayolQuatActionFun d e₀ (zOf n) (quatMap (algebraMap F (cmCompositum F d)) q.val) u)) := by
  classical
  let _ := i_cut; have _ := hm_pos; have _ := hpt_incl
  let _ : CommRing (carayolGoodLocRing D d S_bad r (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw) := inferInstance
  obtain ⟨hN_emb, h_flat, he_coords, he_fibre, h_reduced, he_sep⟩ := hfc
  have _ : Flat A.hom := h_flat; have _ : IsProper A.hom := hN_emb.isProper
  have hL_full (n : C.κ) : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n)) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P_pel.α Q b (fOf n) (zOf n)
  have he_pairs : New.IsSeparatingFamily fun s : (C.κ × carayolTangentSpace F) × carayolTangentSpace F ↦
      (lift (e s.1.1 s.2) (e s.1.1 s.1.2)).left :=
    he_sep.prod (y := fun s : C.κ × carayolTangentSpace F ↦ e s.1 s.2)
      (e := fun s : C.κ × carayolTangentSpace F ↦ e s.1) hη_dense he_sep.1 fun s ↦ (he_fibre s.1).right
  have hη_sep' : New.IsSeparatingFamily fun n : C.κ ↦ (toUnit (Over.mk (η n))).left := by simpa using hη_sep
  have h_section (a : C.I) : ∃ σ_a : 𝟙_ (Over M.left) ⟶ A,
      (∀ n : C.κ, toUnit (Over.mk (η n)) ≫ σ_a = e n (pt n a)) ∧ N.pull σ_a.left = P a :=
    hη_sep'.exists_map_of_coords (hP a) hN_emb
      (fun n ↦ by simpa [funext (hlev n a)] using hcoords n a) fun n ↦ he_coords n (pt n a)
  choose σ₀ hσ₀ hσ₀_pull using h_section
  have h_zero_pt (n : C.κ) : e n (pt n (incl 0)) = e n 0 := by
    let h₁ := carayolRescaledAction (hact n) (hodd n); have _ := hL_full n
    have hθ_mem := (carayolThetaCoord_mem_and_span h₁ (hΛ n) (hθ₀ n).1 (hθ₀ n).2).1
    let l := pt n (incl 0); let c : ℂ := h₁.multiplier l * Complex.exp (B n l 0 + B n l l / 2)
    have hc_ne : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have h_eq : C.fiberCoords n l = c • C.fiberCoords n 0 := by
      ext t; simpa [hfib, c, add_comm (0 : carayolTangentSpace F) l] using (hθ_mem ((eT n).symm t)).2 l (hpt_zero n) 0
    have h_c0 : N.IsHomogeneousCoords (e n 0).left (C.fiberCoords n l) := by rw [h_eq]; exact (he_coords n 0).smul hc_ne.isUnit
    exact Over.OverMorphism.ext (hN_emb.eq_of_isHomogeneousCoords (by simp) (he_coords n l) h_c0 (N.exists_landsIn _))
  have h_zero (n : C.κ) : toUnit (Over.mk (η n)) ≫ σ₀ (incl 0) = e n 0 := (hσ₀ (incl 0) n).trans (h_zero_pt n)
  have hcoords0 (n : C.κ) : (P (incl 0)).IsHomogeneousCoords (η n) (fun t ↦
      carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n (incl 0))) := by
    convert hcoords n (incl 0) using 1; ext t; rw [hlev, hfib]
  obtain ⟨⟨add, h_add⟩, h_act⟩ := carayol_exists_add_and_intAction hr3 C incl M.hom hT hη_over
    hP h_index hN_emb he_coords he_pairs hact hodd eT heT_Fcm hΛ hL₀ hθ₀ hpt_zero hcoords0 hfib h_zero h_pad_one
  choose f hf using h_act
  obtain ⟨hAb, hMod, ε, he_eq, he_smul_Fcm⟩ :=
    New.exists_isAbelianScheme j hη_dense he_fibre he_sep h_reduced hf add (σ₀ (incl 0)) h_add h_zero
  subst he_eq; beta_reduce at he_coords he_fibre he_sep he_pairs hσ₀ he_smul_Fcm h_zero
  have hClass : CarayolClassLaws (F := F) (d := d) N.picClass :=
    carayol_hasClassLaws_of_riemann hr3 C incl M.hom hT hη_over hP h_index hN_emb he_coords
      he_pairs hact hodd eT heT_Fcm hΛ hL₀ hθ₀ hpt_zero hcoords0 hfib he_smul_Fcm h_pad_one h_pad_beta
  have h_fib (n : C.κ) (d_s : ℕ) (h_sm : SmoothOfRelativeDimension d_s (Limits.pullback.snd A.hom (η n))) :
      d_s = carayolAbelianDim F ∧ ∀ u, ε n u = 0 ↔ u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n) := by
    have _ := hL_full n
    exact carayol_fibre_dim_and_ker hN_emb hClass.1 (hact n) (hodd n) (eT n) (hΛ n) (hθ₀ n)
      (fun u ↦ by convert he_coords n u using 1; ext t; rw [hfib]) (he_fibre n) d_s h_sm
  have hSmooth : SmoothOfRelativeDimension (carayolAbelianDim F) A.hom :=
    carayol_abelianScheme_smoothOfRelativeDimension he_sep.2 fun s d_s h_sm ↦ (h_fib s.1 d_s h_sm).1
  have hε_ker (n : C.κ) (u : carayolTangentSpace F) :
      ε n u = 0 ↔ u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n) (zOf n) :=
    (h_fib n (carayolAbelianDim F) inferInstance).2 u
  have hσ_add (a₁ a₂ : C.I) : σ₀ (a₁ + a₂) = σ₀ a₁ + σ₀ a₂ := by
    refine hη_sep'.hom_ext fun n ↦ sub_eq_zero.1 ?_
    rw [hσ₀, New.comp_add, hσ₀, hσ₀, ← map_add, ← map_sub]; exact (hε_ker n _).2 (hpt_add n a₁ a₂)
  have hσ_smul (c : 𝓞 (cmCompositum F d)) (a : C.I) : σ₀ (c • a) = c • σ₀ a := by
    refine hη_sep'.hom_ext fun n ↦ sub_eq_zero.1 ?_
    rw [hσ₀, New.ModuleObj.comp_smul, hσ₀, he_smul_Fcm, ← map_sub]; exact (hε_ker n _).2 (hpt_E n c a)
  let σ : C.I →ₗ[𝓞 (cmCompositum F d)] (𝟙_ (Over M.left) ⟶ A) := ⟨⟨σ₀, hσ_add⟩, hσ_smul⟩
  obtain ⟨ι_D, _, g_D, h_span_D, h_pad_gen⟩ := h_pad_D
  have hfD_gen (k : ι_D) : ∃ f_k : A ⟶ A, ∀ n u, ε n u ≫ f_k = ε n ((m_D : ℤ) •
      carayolQuatActionFun d e₀ (zOf n) (quatMap (algebraMap F (cmCompositum F d)) (g_D k).val) u) := by
    obtain ⟨n_k, b_k, ha1, ha2, hb_ord, ⟨l₁, l₂, hl₁₂, hbl₁, hbl₂⟩, hsum⟩ := h_pad_gen k
    obtain ⟨f_k, hf_k⟩ := carayol_exists_scaled_quatGen_map hindef 𝒪 d P_pel hα_unit hr3 C incl M.hom hT hη_over
      hP h_index hN_emb he_coords he_pairs zOf fOf hB hFcm hact hodd eT heT_quat hΛ hL₀ hθ₀ hpt_zero hcoords0 hfib
      ⟨ha1, ha2⟩ hb_ord hl₁₂ hbl₁ hbl₂ hsum
    refine ⟨f_k, fun n u ↦ (hf_k n u).trans (congrArg (ε n) ?_)⟩
    change (carayolQuatActionHom hindef d e₀ (zOf n) ((m_D : ℤ) • quatMap (algebraMap F (cmCompositum F d)) (g_D k).val)) u =
      (m_D : ℤ) • (carayolQuatActionHom hindef d e₀ (zOf n) (quatMap (algebraMap F (cmCompositum F d)) (g_D k).val)) u
    rw [map_zsmul]; rfl
  let Q_set : Set 𝒪.carrier := {q | ∃ f_q : A ⟶ A, ∀ n u, ε n u ≫ f_q = ε n ((m_D : ℤ) •
    carayolQuatActionFun d e₀ (zOf n) (quatMap (algebraMap F (cmCompositum F d)) q.val) u)}
  have hQ0 : (0 : 𝒪.carrier) ∈ Q_set := ⟨0, fun n u ↦ by
    let φn := carayolQuatActionHom hindef d e₀ (zOf n)
    have h0 : quatMap (algebraMap F (cmCompositum F d)) (0 : 𝒪.carrier).val = 0 := by simp [quatMap]
    change ε n u ≫ 0 = ε n ((m_D : ℤ) • φn _ u); rw [h0]; simp⟩
  have hQsub : ∀ q₁ ∈ Q_set, ∀ q₂ ∈ Q_set, q₁ + -q₂ ∈ Q_set := by
    rintro q₁ ⟨f₁, hf₁⟩ q₂ ⟨f₂, hf₂⟩; refine ⟨f₁ - f₂, fun n u ↦ ?_⟩
    let φn := carayolQuatActionHom hindef d e₀ (zOf n)
    have h_comp : ε n u ≫ (f₁ - f₂) = ε n u ≫ f₁ - ε n u ≫ f₂ := by
      rw [sub_eq_add_neg, ← neg_one_smul (𝓞 (cmCompositum F d)) f₂, New.comp_add,
        New.ModuleObj.comp_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [h_comp, hf₁, hf₂, ← map_sub]; congr 1; symm
    have hq_sub : quatMap (algebraMap F (cmCompositum F d)) (q₁ + -q₂).val =
        quatMap (algebraMap F (cmCompositum F d)) q₁.val + (-quatMap (algebraMap F (cmCompositum F d)) q₂.val) := by
      simp [quatMap, ← sub_eq_add_neg]
    change (m_D : ℤ) • φn (quatMap (algebraMap F (cmCompositum F d)) (q₁ + -q₂).val) u =
      (m_D : ℤ) • φn (quatMap (algebraMap F (cmCompositum F d)) q₁.val) u -
      (m_D : ℤ) • φn (quatMap (algebraMap F (cmCompositum F d)) q₂.val) u
    rw [hq_sub, map_add, map_neg, add_apply, neg_apply, smul_add, smul_neg, ← sub_eq_add_neg]
  let O_sub : AddSubgroup 𝒪.carrier := .ofSub Q_set ⟨0, hQ0⟩ hQsub
  have h_all : ∀ q : 𝒪.carrier, q ∈ Q_set := fun q ↦
    (h_span_D.ge.trans ((AddSubgroup.closure_le O_sub).2 (Set.range_subset_iff.2 fun k ↦ hfD_gen k))) (trivial : q ∈ ⊤)
  choose fD_scaled hfD_scaled using h_all
  exact ⟨hAb, hMod, ε, σ, fD_scaled, rfl, hClass, hSmooth, hσ₀_pull, hσ₀, hε_ker,
    fun c n u ↦ by simpa only [← hFcm n c u] using he_smul_Fcm c n u, hfD_scaled⟩

end Lib.HilbertGalois.Carayol
