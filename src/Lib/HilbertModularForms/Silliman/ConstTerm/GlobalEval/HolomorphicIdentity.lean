module

public import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Cauchy Root Bound and Holomorphic Clopen-Interior Identity Principle (`GlobalEval`)

1. `cauchy_root_bound`: Cauchy's `1 + max |a_i|` root bound for monic polynomials over `ℂ`.
2. `continuousOn_holomorphicAt_pt`, `interior_preimage_isClosed_eq_empty_of_holomorphicAt`,
   `dense_compl_preimage_isClosed_of_holomorphicAt`, `irreducibleSpace_of_holomorphicAt_dense`:
   clopen-interior identity principle for holomorphic families `φ : P → (Spec ℂ ⟶ X)` on any
   connected open set `U ⊆ P` (no countability required).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Topology
open New New.PointFn
open scoped Classical Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section CauchyRootBound

/-- Cauchy's root bound: any complex root `w` of a monic polynomial `P : Polynomial ℂ` whose
lower-degree coefficients have norm at most `B ≥ 0` satisfies `‖w‖ ≤ 1 + B`. -/
theorem cauchy_root_bound {P : Polynomial ℂ} (hP : P.Monic) {w : ℂ} (hw : P.eval w = 0)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ i < P.natDegree, ‖P.coeff i‖ ≤ B) :
    ‖w‖ ≤ 1 + B := by
  by_cases hw1 : ‖w‖ ≤ 1
  · linarith
  · push Not at hw1
    set n := P.natDegree
    have hpow : w ^ n = -(∑ i ∈ Finset.range n, P.coeff i * w ^ i) := by
      have h1 := Polynomial.eval_eq_sum_range (p := P) w
      rw [hw, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    have hle1 : ‖w‖ ^ n ≤ B * ∑ i ∈ Finset.range n, ‖w‖ ^ i := by
      calc ‖w‖ ^ n = ‖w ^ n‖ := (norm_pow w n).symm
        _ = ‖∑ i ∈ Finset.range n, P.coeff i * w ^ i‖ := by rw [hpow, norm_neg]
        _ ≤ ∑ i ∈ Finset.range n, ‖P.coeff i * w ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, B * ‖w‖ ^ i := Finset.sum_le_sum fun i hi ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_right (hB i (Finset.mem_range.mp hi)) (by positivity)
        _ = B * ∑ i ∈ Finset.range n, ‖w‖ ^ i := (Finset.mul_sum _ _ _).symm
    have hsub_pos : 0 < ‖w‖ - 1 := by linarith
    have hmul : ‖w‖ ^ n * (‖w‖ - 1) ≤ B * ‖w‖ ^ n := by
      calc ‖w‖ ^ n * (‖w‖ - 1)
          ≤ (B * ∑ i ∈ Finset.range n, ‖w‖ ^ i) * (‖w‖ - 1) :=
            mul_le_mul_of_nonneg_right hle1 hsub_pos.le
        _ = B * ((∑ i ∈ Finset.range n, ‖w‖ ^ i) * (‖w‖ - 1)) := mul_assoc _ _ _
        _ = B * (‖w‖ ^ n - 1) := by rw [geom_sum_mul]
        _ ≤ B * ‖w‖ ^ n := mul_le_mul_of_nonneg_left (by linarith) hB_nn
    have hwn_pos : 0 < ‖w‖ ^ n := pow_pos (by linarith) n
    have hle2 : ‖w‖ - 1 ≤ B := le_of_mul_le_mul_left (by linarith) hwn_pos
    linarith

end CauchyRootBound

section HolomorphicIdentityPrinciple

variable {P : Type} [FinComplexSpace P] {X : Scheme}

/-- A holomorphic family of complex points `φ : P → (Spec ℂ ⟶ X)` on an open set `U` induces a
continuous map `U → X` on underlying topological spaces. -/
theorem continuousOn_holomorphicAt_pt {U : Set P}
    {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)} (hφ : ∀ z ∈ U, HolomorphicAt φ z) :
    ContinuousOn (fun z ↦ φ z (IsLocalRing.closedPoint ℂ)) U := by
  intro z₀ hz₀
  rw [ContinuousWithinAt, tendsto_nhds]
  intro O hO hmem
  have hev := (hφ z₀ hz₀ (isRegularOn_ofSection (0 : Γ(X, ⟨O, hO⟩)))
    (landsIn_iff_mem.mpr hmem)).1
  exact Filter.mem_of_superset (nhdsWithin_le_nhds hev) fun z hz ↦ landsIn_iff_mem.mp hz

/-- Clopen-interior identity principle: for a holomorphic family `φ : P → (Spec ℂ ⟶ X)` on a
connected open set `U ⊆ P` and a closed set `Z ⊆ X`, if some `z₁ ∈ U` maps outside `Z`, then
`U ∩ (φ · pt)⁻¹(Z)` has empty interior. -/
theorem interior_preimage_isClosed_eq_empty_of_holomorphicAt {U : Set P} (hU : IsOpen U)
    (hU_conn : IsConnected U) {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hφ : ∀ z ∈ U, HolomorphicAt φ z) {Z : Set X} (hZ : IsClosed Z)
    {z₁ : P} (hz₁ : z₁ ∈ U) (hz₁_not : φ z₁ (IsLocalRing.closedPoint ℂ) ∉ Z) :
    interior (U ∩ (fun z ↦ φ z (IsLocalRing.closedPoint ℂ)) ⁻¹' Z) = ∅ := by
  set S : Set P := U ∩ (fun z ↦ φ z (IsLocalRing.closedPoint ℂ)) ⁻¹' Z
  set I : Set P := interior S
  by_contra hne
  obtain ⟨w_ne, hw_ne⟩ := Set.ne_empty_iff_nonempty.mp hne
  have hcl_sub : closure I ∩ U ⊆ I := by
    intro z₀ ⟨hz₀_cl, hz₀_U⟩
    obtain ⟨W, hW, hz₀W⟩ := exists_isAffineOpen_landsIn (φ z₀)
    obtain ⟨N, ⟨hN_open, hz₀N, hN_conn⟩, hN⟩ : ∃ N : Set P,
        (IsOpen N ∧ z₀ ∈ N ∧ IsConnected N) ∧ ∀ z ∈ N, z ∈ U ∧ LandsIn (φ z) W :=
      (LocallyConnectedSpace.open_connected_basis z₀).mem_iff.mp
        ((hU.eventually_mem hz₀_U).and (hφ z₀ hz₀_U (isRegularOn_ofSection (0 : Γ(X, W))) hz₀W).1)
    obtain ⟨w₀, hw₀N, hw₀I⟩ := mem_closure_iff.mp hz₀_cl N hN_open hz₀N
    have hN_sub : N ⊆ S := fun z hzN ↦ ⟨(hN z hzN).1, by
      by_contra hz_not
      obtain ⟨s, hs_le, hzs⟩ := hW.exists_basicOpen_le (V := ⟨Zᶜ, hZ.isOpen_compl⟩)
        ⟨_, hz_not⟩ (landsIn_iff_mem.mp (hN z hzN).2)
      have han : AnalyticOnNhd ℂ (fun e ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ e)) N :=
        fun e he ↦ (hφ e (hN e he).1 (isRegularOn_ofSection s) (hN e he).2).2
      have hev : (fun e ↦ PointFn.ofSection s (CommRingCat.of ℂ) (φ e)) =ᶠ[𝓝 w₀] 0 := by
        filter_upwards [(hN_open.inter isOpen_interior).mem_nhds ⟨hw₀N, hw₀I⟩] with e ⟨heN, heI⟩
        by_contra hne0
        have he_basic : LandsIn (φ e) (X.basicOpen s) :=
          (landsIn_basicOpen (hN e heN).2 s).mpr (Ne.isUnit hne0)
        exact hs_le (landsIn_iff_mem.mp he_basic) (interior_subset heI).2
      have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hN_conn.isPreconnected
        hw₀N hev hzN
      have hne_z : PointFn.ofSection s (CommRingCat.of ℂ) (φ z) ≠ 0 :=
        ((landsIn_basicOpen (hN z hzN).2 s).mp (landsIn_iff_mem.mpr hzs)).ne_zero
      exact hne_z hzero⟩
    exact mem_interior.mpr ⟨N, hN_sub, hN_open, hz₀N⟩
  have hU_sub : U ⊆ I :=
    hU_conn.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨w_ne, (interior_subset hw_ne).1, hw_ne⟩ hcl_sub
  exact hz₁_not (interior_subset (hU_sub hz₁)).2

/-- Complement of the preimage of a closed set `Z` not containing `φ(U)` meets every open
neighborhood of every point of `U`. -/
theorem dense_compl_preimage_isClosed_of_holomorphicAt {U : Set P} (hU : IsOpen U)
    (hU_conn : IsConnected U) {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hφ : ∀ z ∈ U, HolomorphicAt φ z) {Z : Set X} (hZ : IsClosed Z)
    {z₁ : P} (hz₁ : z₁ ∈ U) (hz₁_not : φ z₁ (IsLocalRing.closedPoint ℂ) ∉ Z)
    {V : Set P} (hV : IsOpen V) {z₀ : P} (hz₀U : z₀ ∈ U) (hz₀V : z₀ ∈ V) :
    ∃ z ∈ V ∩ U, φ z (IsLocalRing.closedPoint ℂ) ∉ Z := by
  by_contra hnone; push Not at hnone
  have hsub : V ∩ U ⊆ U ∩ (fun z ↦ φ z (IsLocalRing.closedPoint ℂ)) ⁻¹' Z :=
    fun z ⟨hzV, hzU⟩ ↦ ⟨hzU, hnone z ⟨hzV, hzU⟩⟩
  have hmem : z₀ ∈ interior (U ∩ (fun z ↦ φ z (IsLocalRing.closedPoint ℂ)) ⁻¹' Z) :=
    mem_interior.mpr ⟨V ∩ U, hsub, hV.inter hU, ⟨hz₀V, hz₀U⟩⟩
  rw [interior_preimage_isClosed_eq_empty_of_holomorphicAt hU hU_conn hφ hZ hz₁ hz₁_not] at hmem
  exact hmem

/-- A scheme admitting a holomorphic family of complex points on a connected open set `U` whose
image is dense is irreducible (no countability hypothesis required). -/
theorem irreducibleSpace_of_holomorphicAt_dense {U : Set P} (hU : IsOpen U)
    (hU_conn : IsConnected U) {φ : P → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hφ : ∀ z ∈ U, HolomorphicAt φ z)
    (hdense : Dense (Set.range fun z : U ↦ φ z.1 (IsLocalRing.closedPoint ℂ))) :
    IrreducibleSpace X := by
  have : Nonempty X := ⟨φ hU_conn.nonempty.choose (IsLocalRing.closedPoint ℂ)⟩
  refine { toNonempty := inferInstance, isPreirreducible_univ := fun u v hu hv hnu hnv ↦ ?_ }
  obtain ⟨_, hz₁u, ⟨z₁, hz₁U⟩, rfl⟩ := hdense.inter_open_nonempty u hu (Set.univ_inter u ▸ hnu)
  obtain ⟨_, hz₂v, ⟨z₂, hz₂U⟩, rfl⟩ := hdense.inter_open_nonempty v hv (Set.univ_inter v ▸ hnv)
  have hcont := continuousOn_holomorphicAt_pt hφ z₂ hz₂U
  rw [ContinuousWithinAt, tendsto_nhds] at hcont
  obtain ⟨V, hV_nhds, hVU_sub⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hcont v hv hz₂v)
  obtain ⟨V₀, hV₀_sub, hV₀_open, hz₂V₀⟩ := mem_nhds_iff.mp hV_nhds
  obtain ⟨w, ⟨hwV₀, hwU⟩, hw_not⟩ := dense_compl_preimage_isClosed_of_holomorphicAt
    hU hU_conn hφ hu.isClosed_compl hz₁U (not_not.mpr hz₁u) hV₀_open hz₂U hz₂V₀
  exact ⟨φ w (IsLocalRing.closedPoint ℂ), trivial, not_not.mp hw_not, hVU_sub ⟨hV₀_sub hwV₀, hwU⟩⟩

end HolomorphicIdentityPrinciple

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
