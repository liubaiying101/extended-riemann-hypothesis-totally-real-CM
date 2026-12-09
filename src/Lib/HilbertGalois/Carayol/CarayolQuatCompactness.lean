module

public import Lib.HilbertGalois.Carayol.CarayolQuatCosetFinite
public import Lib.HilbertGalois.Carayol.CarayolQuatRealGroup
import Lib.HilbertGalois.Carayol.CarayolQuatCovering
import Lib.HilbertGalois.Carayol.CarayolQuatGramFinite
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Compactness of `Γ_L \ ∏_τ D_τ¹` for an indefinite Shimura-curve quaternion algebra

Let `[F : ℚ] ≥ 2`, `D` split at `τ₀` and ramified at every other real place, and `L` a quaternion
lattice. Then `∏_τ D_τ¹ = Γ_L · C` for a compact set `C`, where `Γ_L` is the norm-one stabilizer
of `L` embedded diagonally.

Proof:
1. `exists_quatMoved_short_independent` gives a short independent tuple `x` in `L` for each `h`.
2. Its Gram data lies in a finite set (`finite_quatGram`).
3. Fix a representative tuple `x⁽ᵏ⁾` for each Gram datum. Then `x = u x⁽ᵏ⁾` with `nrd u = 1`
   (`exists_nrd_one_of_gram_eq`), and `u = γ u₀` with `γ ∈ Γ_L` and `u₀` in a finite set
   (`exists_finset_quatLatticeStab_cosets`).
4. Hence `h · u₀ · x⁽ᵏ⁾` is short, and the elements `g` of norm one with `g • coords x⁽ᵏ⁾ᵢ`
   bounded form a compact set, because the `coords x⁽ᵏ⁾ᵢ` are independent.

* `isCompact_quatRealNormOne_bounded`: for an independent tuple `v`, `{g ∈ ∏ D_τ¹ | ‖g • v i‖ ≤ R}`
  is compact.
* `exists_isCompact_quatRealNormOne_cover`: `∏_τ D_τ¹ = Γ_L · C`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatCompactness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma continuous_quatRealEncode (D : QuatAlg F) :
    Continuous (quatRealEncode D) := by
  have h : quatRealEncode D = fun g ↦ quatRealAct D g (quatRealEncode D 1) := by
    ext1 g
    simp [quatRealAct, quatRealDecode_encode]
  rw [h]
  exact (continuous_quatRealAct D).comp (continuous_id.prodMk continuous_const)

private lemma continuous_quatRealDecode (D : QuatAlg F) :
    Continuous (quatRealDecode D) := by
  refine continuous_pi fun τ ↦ continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
  fin_cases i <;>
    simpa [Function.comp_def, quatRealDecode, QuaternionAlgebra.equivTuple] using
      (PiLp.continuous_apply 2 _ (τ, _)).div_const _

omit [NumberField F] in
private lemma continuous_star_quat (D : QuatAlg F) :
    Continuous (star : (∀ τ : InfinitePlace F, D.atInfPlace τ) →
      (∀ τ : InfinitePlace F, D.atInfPlace τ)) := by
  refine continuous_pi fun τ ↦ ?_
  have hstar : Continuous (star : D.atInfPlace τ → D.atInfPlace τ) := by
    refine continuous_induced_rng.mpr (continuous_pi fun i ↦ ?_)
    have h : Continuous (QuaternionAlgebra.equivTuple (realEmb τ D.a) (0 : ℝ) (realEmb τ D.b) :
        D.atInfPlace τ → Fin 4 → ℝ) := continuous_induced_dom
    fin_cases i
    · simpa [Function.comp_def, QuaternionAlgebra.equivTuple] using (continuous_apply 0).comp h
    · simpa [Function.comp_def, QuaternionAlgebra.equivTuple] using ((continuous_apply 1).comp h).neg
    · simpa [Function.comp_def, QuaternionAlgebra.equivTuple] using ((continuous_apply 2).comp h).neg
    · simpa [Function.comp_def, QuaternionAlgebra.equivTuple] using ((continuous_apply 3).comp h).neg
  exact hstar.comp (continuous_apply τ)

private lemma continuous_quatRealForm (D : QuatAlg F) (τ : InfinitePlace F) :
    Continuous (quatRealForm D τ) := by
  have h : quatRealForm D τ = fun y ↦
      (SignType.sign (quatFormCoeff D τ 0) : ℝ) * y (τ, 0) ^ 2 +
      (SignType.sign (quatFormCoeff D τ 1) : ℝ) * y (τ, 1) ^ 2 +
      (SignType.sign (quatFormCoeff D τ 2) : ℝ) * y (τ, 2) ^ 2 +
      (SignType.sign (quatFormCoeff D τ 3) : ℝ) * y (τ, 3) ^ 2 := by
    ext1 y
    simp only [quatRealForm, Fin.sum_univ_four]
  rw [h]
  have hterm : ∀ i : Fin 4, Continuous fun y : quatRealSpace F ↦
      (SignType.sign (quatFormCoeff D τ i) : ℝ) * y (τ, i) ^ 2 := fun i ↦
    continuous_const.mul ((PiLp.continuous_apply 2 _ (τ, i)).pow 2)
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

/-- The norm-one group is a closed subset of `∏_τ D_τ`. -/
theorem isClosed_quatRealNormOne (D : QuatAlg F) : IsClosed (quatRealNormOne D) := by
  have hset : quatRealNormOne D =
      ⋂ τ : InfinitePlace F, (fun h ↦ quatRealForm D τ (quatRealEncode D h)) ⁻¹' {1} := by
    ext h
    simp [quatRealNormOne, quatRealForm_encode]
  rw [hset]
  exact isClosed_iInter fun τ ↦ isClosed_singleton.preimage
    ((continuous_quatRealForm D τ).comp (continuous_quatRealEncode D))

omit [NumberField.IsTotallyReal F] in
private lemma finrank_quatRealSpace_pos : 0 < Module.finrank ℝ (quatRealSpace F) := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_pos Fintype.card_pos (by decide)

/-- For a linearly independent spanning family `v` of `ℝ^{4g}`, the norm-one elements moving every
`v i` into the ball of radius `R` form a compact set. -/
theorem isCompact_quatRealNormOne_bounded (D : QuatAlg F)
    {v : Fin (Module.finrank ℝ (quatRealSpace F)) → quatRealSpace F} (hv : LinearIndependent ℝ v)
    (R : ℝ) :
    IsCompact {g | g ∈ quatRealNormOne D ∧ ∀ i, ‖quatRealAct D g (v i)‖ ≤ R} := by
  have : Nonempty (Fin (Module.finrank ℝ (quatRealSpace F))) :=
    ⟨⟨0, finrank_quatRealSpace_pos (F := F)⟩⟩
  let S : Set (∀ τ : InfinitePlace F, D.atInfPlace τ) :=
    {g | g ∈ quatRealNormOne D ∧ ∀ i, ‖quatRealAct D g (v i)‖ ≤ R}
  have hS_closed : IsClosed S := by
    have hset : S = quatRealNormOne D ∩
        ⋂ i, (fun g ↦ ‖quatRealAct D g (v i)‖) ⁻¹' Set.Iic R := by
      ext g; simp [S]
    rw [hset]
    refine (isClosed_quatRealNormOne D).inter (isClosed_iInter fun i ↦ isClosed_Iic.preimage ?_)
    exact ((continuous_quatRealAct D).comp (continuous_id.prodMk continuous_const)).norm
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (hspan ▸ Submodule.mem_top : quatRealEncode D 1 ∈ Submodule.span ℝ (Set.range v))
  let M : ℝ := ∑ i, |c i| * R
  have hbound : ∀ g ∈ S, ‖quatRealEncode D g‖ ≤ M := by
    intro g hg
    have h1 : quatRealEncode D g = quatRealActLin D g (quatRealEncode D 1) := by
      simp [quatRealActLin, quatRealAct, quatRealDecode_encode]
    rw [h1, ← hc, map_sum]
    calc ‖∑ i, quatRealActLin D g (c i • v i)‖
        ≤ ∑ i, ‖quatRealActLin D g (c i • v i)‖ := norm_sum_le _ _
      _ = ∑ i, |c i| * ‖quatRealAct D g (v i)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]; rfl
      _ ≤ ∑ i, |c i| * R := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hg.2 i) (abs_nonneg _)
  let T : Set (quatRealSpace F) := (quatRealDecode D) ⁻¹' S ∩ Metric.closedBall 0 M
  have hT_compact : IsCompact T :=
    (isCompact_closedBall (0 : quatRealSpace F) M).inter_left
      (hS_closed.preimage (continuous_quatRealDecode D))
  have hS_eq : S = quatRealDecode D '' T := by
    ext g
    refine ⟨fun hg ↦ ⟨quatRealEncode D g, ⟨?_, ?_⟩, quatRealDecode_encode D g⟩, ?_⟩
    · simpa [quatRealDecode_encode] using hg
    · simpa [Metric.mem_closedBall, dist_zero_right] using hbound g hg
    · rintro ⟨y, ⟨hy, _⟩, rfl⟩; exact hy
  change IsCompact S
  rw [hS_eq]
  exact hT_compact.image (continuous_quatRealDecode D)

private def quatEquivFin4 (D : QuatAlg F) : D.Carrier ≃ₗ[F] (Fin 4 → F) where
  toFun q := quatCoordVec q
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv q := by rcases q with ⟨_, _, _, _⟩; ext <;> simp [quatCoordVec]
  right_inv v := by ext i; fin_cases i <;> simp [quatCoordVec]
  map_add' p q := by ext i; fin_cases i <;> simp [quatCoordVec]
  map_smul' c q := by ext i; fin_cases i <;> simp [quatCoordVec]

private lemma finrank_quatCarrier_eq (D : QuatAlg F) :
    Module.finrank ℚ D.Carrier = Module.finrank ℝ (quatRealSpace F) := by
  have hfin_F : Module.finrank F D.Carrier = 4 :=
    (quatEquivFin4 D).finrank_eq.trans (Module.finrank_fin_fun F)
  have hfin_Q : Module.finrank ℚ D.Carrier = Module.finrank ℚ F * 4 := by
    rw [← Module.finrank_mul_finrank ℚ F D.Carrier, hfin_F]
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := F))
  have hfin_R : Module.finrank ℝ (quatRealSpace F) = Fintype.card (InfinitePlace F) * 4 := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  rw [hfin_Q, hfin_R, hcard]

private def quatRealCoordsQLin (D : QuatAlg F) : D.Carrier →ₗ[ℚ] quatRealSpace F where
  toFun := quatRealCoords D
  map_add' := quatRealCoords_add D
  map_smul' q x := by
    have hsmul : q • x = (q : F) • x := by
      rw [← smul_one_smul F q x, Rat.smul_def, mul_one]
    have hto : quatToReal D (q • x) = (q : ℝ) • quatToReal D x := by
      rw [hsmul]
      ext τ <;> simp [quatToReal, quatMap]
    change quatRealEncode D (quatToReal D (q • x)) = q • quatRealEncode D (quatToReal D x)
    rw [hto, quatRealEncode_smul]
    rfl

private lemma isQuatLattice_closure_of_linearIndependent {D : QuatAlg F}
    {x : Fin (Module.finrank ℝ (quatRealSpace F)) → D.Carrier}
    (hx : LinearIndependent ℝ (fun i ↦ quatRealCoords D (x i))) :
    IsQuatLattice (AddSubgroup.closure (Set.range x)) := by
  classical
  have : Nonempty (Fin (Module.finrank ℝ (quatRealSpace F))) :=
    ⟨⟨0, finrank_quatRealSpace_pos (F := F)⟩⟩
  refine ⟨AddGroup.fg_iff.mpr ⟨Set.range (fun i ↦ (⟨x i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ :
      AddSubgroup.closure (Set.range x))), eq_top_iff.mpr fun z _ ↦ ?_, Set.finite_range _⟩,
    fun z ↦ ?_⟩
  · rcases z with ⟨y, hy⟩
    refine AddSubgroup.closure_induction (p := fun y hy ↦ (⟨y, hy⟩ :
        AddSubgroup.closure (Set.range x)) ∈ AddSubgroup.closure (Set.range (fun i ↦
          (⟨x i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩ : AddSubgroup.closure (Set.range x)))))
      (fun _ ⟨i, hi⟩ ↦ ?_) ?_ ?_ ?_ hy
    · subst hi
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    · exact zero_mem _
    · intro a b ha hb iha ihb
      exact add_mem iha ihb
    · intro a ha iha
      exact neg_mem iha
  have hxQ : LinearIndependent ℚ x := by
    have h1 : LinearIndependent ℚ (fun i ↦ quatRealCoordsQLin D (x i)) :=
      hx.restrict_scalars (fun a b h ↦ by simpa [smul_eq_mul] using h)
    exact h1.of_comp (quatRealCoordsQLin D)
  have hspan : Submodule.span ℚ (Set.range x) = ⊤ :=
    hxQ.span_eq_top_of_card_eq_finrank (by simp [finrank_quatCarrier_eq])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (hspan ▸ Submodule.mem_top : z ∈ Submodule.span ℚ (Set.range x))
  let m : ℕ := ∏ i, (c i).den
  have hm : 0 < m := Finset.prod_pos fun i _ ↦ (c i).pos
  refine ⟨m, hm, ?_⟩
  have hmul : ∀ i, ∃ k : ℤ, (k : ℚ) = (m : ℚ) * c i := by
    intro i
    refine ⟨(∏ j ∈ Finset.univ.erase i, ((c j).den : ℤ)) * (c i).num, ?_⟩
    have hprod : (m : ℚ) = (∏ j ∈ Finset.univ.erase i, ((c j).den : ℚ)) * ((c i).den : ℚ) := by
      dsimp [m]
      push_cast
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((c j).den : ℚ)) (Finset.mem_univ i),
        mul_comm]
    rw [Int.cast_mul, Int.cast_prod, hprod, mul_assoc]
    congr 1
    rw [mul_comm, Rat.mul_den_eq_num]
  choose k hk using hmul
  have hz_eq : m • z = ∑ i, k i • x i := by
    have h1 : (m : ℚ) • z = ∑ i, (k i : ℚ) • x i := by
      rw [← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, hk i]
    simpa [← Int.cast_smul_eq_zsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] using h1
  rw [hz_eq]
  refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
  exact AddSubgroup.zsmul_mem (AddSubgroup.closure (Set.range x))
    (AddSubgroup.subset_closure ⟨i, rfl⟩) (k i)

/-- **Compactness of `Γ_L \ ∏_τ D_τ¹`.** Every element of the real norm-one group is `γ * c` with
`γ` in the norm-one stabilizer of `L` (embedded at the real places) and `c` in a fixed compact set. -/
theorem exists_isCompact_quatRealNormOne_cover {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    {L : AddSubgroup D.Carrier} (hL : IsQuatLattice L) :
    ∃ C : Set (∀ τ : InfinitePlace F, D.atInfPlace τ), IsCompact C ∧ C ⊆ quatRealNormOne D ∧
      ∀ h ∈ quatRealNormOne D, ∃ γ ∈ quatLatticeStab D L, ∃ c ∈ C, h = quatToReal D γ * c := by
  classical
  let n : ℕ := Module.finrank ℝ (quatRealSpace F)
  have hn_pos : 0 < n := finrank_quatRealSpace_pos (F := F)
  let m : ℕ := n - 1
  have hn : n = m + 1 := (Nat.sub_add_cancel hn_pos).symm
  obtain ⟨R, _, hR⟩ := exists_quatMoved_short_independent hF hindef hL
  let Q : Set (Fin n → Fin n → D.Carrier) :=
    {q | ∃ x : Fin n → D.Carrier, (∀ i, x i ∈ L) ∧
      LinearIndependent ℝ (fun i ↦ quatRealCoords D (x i)) ∧
      (∃ g ∈ quatRealNormOne D, ∀ i, ‖quatRealAct D g (quatRealCoords D (x i))‖ ≤ R) ∧
      q = fun i j ↦ star (x i) * x j}
  have hQ_sub : Q ⊆ {q : Fin n → Fin n → D.Carrier | ∃ x : Fin n → D.Carrier, (∀ i, x i ∈ L) ∧
      (∃ g ∈ quatRealNormOne D, ∀ i, ‖quatRealAct D g (quatRealCoords D (x i))‖ ≤ R) ∧
      q = fun i j ↦ star (x i) * x j} := by
    rintro q ⟨x, hxL, _, hg, hq⟩; exact ⟨x, hxL, hg, hq⟩
  have hQ_fin : Q.Finite := (finite_quatGram hL R n).subset hQ_sub
  let F_gram : Finset (Fin n → Fin n → D.Carrier) := hQ_fin.toFinset
  let xRep : (Fin n → Fin n → D.Carrier) → Fin n → D.Carrier := fun q ↦
    if hq : q ∈ Q then hq.choose else 0
  have hxRep_L : ∀ q ∈ F_gram, ∀ i, xRep q i ∈ L := fun q hq ↦ by
    have hq' : q ∈ Q := hQ_fin.mem_toFinset.mp hq
    simpa [xRep, hq'] using hq'.choose_spec.1
  have hxRep_ind : ∀ q ∈ F_gram, LinearIndependent ℝ (fun i ↦ quatRealCoords D (xRep q i)) :=
    fun q hq ↦ by
      have hq' : q ∈ Q := hQ_fin.mem_toFinset.mp hq
      simpa [xRep, hq'] using hq'.choose_spec.2.1
  have hxRep_gram : ∀ q ∈ F_gram, q = fun i j ↦ star (xRep q i) * xRep q j := fun q hq ↦ by
    have hq' : q ∈ Q := hQ_fin.mem_toFinset.mp hq
    simpa [xRep, hq'] using hq'.choose_spec.2.2.2
  let M : (Fin n → Fin n → D.Carrier) → AddSubgroup D.Carrier := fun q ↦
    AddSubgroup.closure (Set.range (xRep q))
  have hM_lat : ∀ q ∈ F_gram, IsQuatLattice (M q) := fun q hq ↦
    isQuatLattice_closure_of_linearIndependent (hxRep_ind q hq)
  let sCoset : ∀ q : Fin n → Fin n → D.Carrier, Finset D.Carrier := fun q ↦
    if hq : q ∈ F_gram then (exists_finset_quatLatticeStab_cosets (hM_lat q hq) hL).choose else ∅
  let C_piece : (Fin n → Fin n → D.Carrier) → D.Carrier →
      Set (∀ τ : InfinitePlace F, D.atInfPlace τ) := fun q u₀ ↦
    if _ : LinearIndependent ℝ (fun i ↦ quatRealCoords D (u₀ * xRep q i)) then
      {g | g ∈ quatRealNormOne D ∧
        ∀ i, ‖quatRealAct D g (quatRealCoords D (u₀ * xRep q i))‖ ≤ R}
    else ∅
  let C : Set (∀ τ : InfinitePlace F, D.atInfPlace τ) :=
    ⋃ q ∈ F_gram, ⋃ u₀ ∈ sCoset q, star '' C_piece q u₀
  refine ⟨C, ?_, ?_, ?_⟩
  · refine F_gram.isCompact_biUnion fun q _ ↦ (sCoset q).isCompact_biUnion fun u₀ _ ↦ ?_
    refine IsCompact.image ?_ (continuous_star_quat D)
    dsimp [C_piece]
    split_ifs with hv
    · exact isCompact_quatRealNormOne_bounded D hv R
    · exact isCompact_empty
  · intro c hc
    simp only [C, Set.mem_iUnion, Set.mem_image, exists_prop] at hc
    rcases hc with ⟨q, _, u₀, _, g, hg, rfl⟩
    dsimp [C_piece] at hg
    split_ifs at hg
    · exact star_mem_quatRealNormOne hg.1
    · simp at hg
  · intro h hh
    have hsh : star h ∈ quatRealNormOne D := star_mem_quatRealNormOne hh
    obtain ⟨x, hxL, hx_ind, hx_len⟩ := hR (star h) hsh
    have hx_coords_ind : LinearIndependent ℝ (fun i ↦ quatRealCoords D (x i)) :=
      hx_ind.of_comp (quatRealActLin D (star h))
    let q : Fin n → Fin n → D.Carrier := fun i j ↦ star (x i) * x j
    have hq_mem : q ∈ F_gram := hQ_fin.mem_toFinset.mpr ⟨x, hxL, hx_coords_ind, ⟨star h, hsh, hx_len⟩, rfl⟩
    have hx0_ne : xRep q (Fin.cast hn.symm 0) ≠ 0 := by
      intro h0
      have hz := (hxRep_ind q hq_mem).ne_zero (Fin.cast hn.symm 0)
      simp [h0, quatRealCoords_zero] at hz
    have hgram_eq : ∀ i j : Fin (m + 1),
        star (xRep q (Fin.cast hn.symm i)) * xRep q (Fin.cast hn.symm j) =
        star (x (Fin.cast hn.symm i)) * x (Fin.cast hn.symm j) := by
      intro i j
      have := congrFun (congrFun (hxRep_gram q hq_mem) (Fin.cast hn.symm i)) (Fin.cast hn.symm j)
      exact this.symm
    obtain ⟨u, hu_nrd, hu_eq⟩ :=
      exists_nrd_one_of_gram_eq hF hindef hx0_ne hgram_eq
    have hu_eq' : ∀ j : Fin n, x j = u * xRep q j := fun j ↦ by
      simpa using hu_eq (Fin.cast hn j)
    have hu_mul_L : ∀ y ∈ M q, u * y ∈ L := by
      intro y hy
      refine AddSubgroup.closure_induction (fun _ ⟨i, hi⟩ ↦ ?_) ?_ ?_ ?_ hy
      · rw [← hi, ← hu_eq' i]; exact hxL i
      · simp
      · intro a b _ _ ha hb; rw [mul_add]; exact L.add_mem ha hb
      · intro a _ ha; rw [mul_neg]; exact L.neg_mem ha
    have hsCoset_spec := (exists_finset_quatLatticeStab_cosets (hM_lat q hq_mem) hL).choose_spec
    obtain ⟨u₀, hu₀_mem, γ, hγ_stab, hu_fac⟩ := hsCoset_spec u hu_nrd hu_mul_L
    have hu₀_s : u₀ ∈ sCoset q := by simpa [sCoset, hq_mem] using hu₀_mem
    let g : ∀ τ : InfinitePlace F, D.atInfPlace τ := star h * quatToReal D γ
    have hg_norm : g ∈ quatRealNormOne D :=
      mul_mem_quatRealNormOne hsh (quatToReal_mem_quatRealNormOne hγ_stab.1)
    have hact_eq : ∀ i, quatRealAct D g (quatRealCoords D (u₀ * xRep q i)) =
        quatRealAct D (star h) (quatRealCoords D (x i)) := by
      intro i
      rw [quatRealAct_mul, quatRealAct_coords, ← mul_assoc, ← hu_fac, ← hu_eq' i]
    have hv_ind : LinearIndependent ℝ (fun i ↦ quatRealCoords D (u₀ * xRep q i)) := by
      have hcomp : LinearIndependent ℝ (fun i ↦ quatRealActLin D g (quatRealCoords D (u₀ * xRep q i))) := by
        simpa [quatRealActLin, hact_eq] using hx_ind
      exact hcomp.of_comp (quatRealActLin D g)
    have hg_piece : g ∈ C_piece q u₀ := by
      dsimp [C_piece]
      split_ifs
      refine ⟨hg_norm, fun i ↦ ?_⟩
      rw [hact_eq i]
      exact hx_len i
    refine ⟨γ, hγ_stab, star g, ?_, ?_⟩
    · simp only [C, Set.mem_iUnion, Set.mem_image, exists_prop]
      exact ⟨q, hq_mem, u₀, hu₀_s, g, hg_piece, rfl⟩
    · have hstar_g : star g = star (quatToReal D γ) * h := by
        funext τ
        change star (star (h τ) * quatToReal D γ τ) = star (quatToReal D γ τ) * h τ
        rw [star_mul, star_star]
      rw [hstar_g, ← mul_assoc, (mul_star_of_mem_quatRealNormOne (quatToReal_mem_quatRealNormOne hγ_stab.1)).1,
        one_mul]

end QuatCompactness

end Lib.HilbertGalois.Carayol
