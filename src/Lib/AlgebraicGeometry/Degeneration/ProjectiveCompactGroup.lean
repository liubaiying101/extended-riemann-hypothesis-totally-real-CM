module

public import Lib.AlgebraicGeometry.Degeneration.DVRNormedField
public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeRank
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Compactness of `A(E)` and Torsion Fiber Counting

1. `finite_quotient_of_open_chart_ball`: finite index of an open chart norm-ball subgroup in `A(E)`.
2. `surjective_torsion_of_card_le` and `exists_twoTorsion_reps_with_fiber_card`: `m`-torsion surjectivity
   and mod-2 fiber counting over `Y / Y²`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section CompactnessQuotient

private lemma continuous_mvPolynomial_eval {K κ : Type} [TopologicalSpace K]
    [CommSemiring K] [ContinuousAdd K] [ContinuousMul K] (P : MvPolynomial κ K) :
    Continuous (fun v : κ → K ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact continuous_const.congr fun _ ↦ (MvPolynomial.eval_C c).symm
  | add p q hp hq => exact (hp.add hq).congr fun _ ↦ (MvPolynomial.eval_add).symm
  | mul_X p i hp => exact (hp.mul (continuous_apply i)).congr fun _ ↦ by simp

private lemma eval_map_ringHom {R S κ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (v : κ → R) (P : MvPolynomial κ R) :
    MvPolynomial.eval (fun j ↦ f (v j)) (P.map f) = f (MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with | C c => simp | add p q hp hq => simp [hp, hq] | mul_X p j hp => simp [hp]

private lemma spec_preimage_id {E : Type} [CommRing E] :
    (Spec.preimage (𝟙 (Spec (CommRingCat.of E)))).hom = RingHom.id E :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective (by simp : Spec.map (Spec.preimage (𝟙 (Spec (CommRingCat.of E)))) = Spec.map (𝟙 (CommRingCat.of E))))

private lemma one_pt_left_eq {E : Type} [CommRing E] {A : Over (Spec (CommRingCat.of E))} [GrpObj A] :
    (1 : Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ A).left = (MonObj.one (X := A)).left := by
  change (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of E)))) ≫ η[A]).left = _
  rw [Over.comp_left, show (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of E))))).left = 𝟙 _ by simp, Category.id_comp]

private lemma pullback_eval_chart {E κ : Type} [Field E] {A : Over (Spec (CommRingCat.of E))}
    [GrpObj A] {W₀ : A.left.Opens} (_hW₀ : IsAffineOpen W₀) (m_inv : A ⟶ A)
    {U_i : A.left.Opens} (hU_i : IsAffineOpen U_i) (f₀ : Γ(A.left, U_i))
    (hf₀_le : A.left.basicOpen f₀ ≤ m_inv.left ⁻¹ᵁ W₀)
    (φ : MvPolynomial κ E →+* Γ(A.left, U_i)) (hφ_surj : Function.Surjective φ)
    (coord : (Spec (CommRingCat.of E) ⟶ A.left) → κ → E)
    (hφ_ev : ∀ {t : Spec (CommRingCat.of E) ⟶ A.left}, t ≫ A.hom = 𝟙 _ →
      New.LandsIn t U_i → ∀ P : MvPolynomial κ E,
      New.PointFn.ofSection (φ P) (.of E) t = MvPolynomial.eval (coord t) P)
    (Q₀ : MvPolynomial κ E) (hQ₀ : φ Q₀ = f₀) (g₀ : Γ(A.left, W₀)) :
    ∃ (P : MvPolynomial κ E) (d : ℕ), ∀ (t : Spec (CommRingCat.of E) ⟶ A.left),
      t ≫ A.hom = 𝟙 _ → New.LandsIn t (A.left.basicOpen f₀) →
      New.PointFn.ofSection g₀ (.of E) (t ≫ m_inv.left) =
        MvPolynomial.eval (coord t) P / (MvPolynomial.eval (coord t) Q₀) ^ d := by
  have hloc := hU_i.isLocalization_basicOpen f₀
  let res_f₀ := A.left.presheaf.map (homOfLE (A.left.basicOpen_le f₀)).op
  let : Algebra Γ(A.left, U_i) Γ(A.left, A.left.basicOpen f₀) := res_f₀.hom.toAlgebra
  obtain ⟨⟨g_s, ⟨_, d, rfl⟩⟩, hmul⟩ := IsLocalization.surj (.powers f₀) (m_inv.left.appLE W₀ _ hf₀_le g₀)
  obtain ⟨P, rfl⟩ := hφ_surj g_s
  refine ⟨P, d, fun t ht_over ht_f₀ ↦ ?_⟩
  have ht_i : New.LandsIn t U_i := ht_f₀.mono (A.left.basicOpen_le f₀)
  have hf₀_ne : MvPolynomial.eval (coord t) Q₀ ≠ 0 := by
    rw [← hφ_ev ht_over ht_i Q₀, hQ₀]; exact ((New.PointFn.landsIn_basicOpen ht_i f₀).mp ht_f₀).ne_zero
  have hev := congrArg (fun s ↦ New.PointFn.ofSection s (.of E) t) hmul
  dsimp only at hev
  rw [map_mul, Pi.mul_apply, Pi.mul_apply, New.PointFn.ofSection_appLE m_inv.left hf₀_le g₀ ht_f₀] at hev
  change _ * New.PointFn.ofSection (res_f₀ (f₀ ^ d)) (.of E) t = New.PointFn.ofSection (res_f₀ (φ P)) (.of E) t at hev
  rw [New.PointFn.ofSection_map (s := f₀ ^ d) (homOfLE (A.left.basicOpen_le f₀)).op ht_f₀,
    New.PointFn.ofSection_map (s := φ P) (homOfLE (A.left.basicOpen_le f₀)).op ht_f₀,
    New.PointFn.ofSection_eq ht_i (f₀ ^ d), map_pow, ← New.PointFn.ofSection_eq ht_i f₀,
    ← hQ₀, hφ_ev ht_over ht_i Q₀, hφ_ev ht_over ht_i P] at hev
  exact eq_div_of_mul_eq (pow_ne_zero d hf₀_ne) hev

/-- If `A / E` is a group scheme with a projective embedding `L` and `V` is a complete DVR with
finite residue field and fraction field `E`, then any subgroup `H ≤ A(E)` containing a `K`-norm
ball around the identity in an affine chart `W₀ ∋ 1` has finite index in `A(E)`. -/
theorem finite_quotient_of_open_chart_ball
    {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Finite (IsLocalRing.ResidueField V)]
    [Field E] [Algebra V E] [IsFractionRing V E]
    (A : Over (Spec (CommRingCat.of E))) [GrpObj A]
    {κ : Type} [Fintype κ] [Nonempty κ] (L : New.LineBundle A.left κ)
    (hL : L.IsProjEmbedding A.hom)
    {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀)
    (e0_mem : (MonObj.one (X := A)).left (IsLocalRing.closedPoint E) ∈ W₀)
    (eps : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[E] E)
    (heps : letI := A.hom.sectionsAlgebra W₀
      Spec.map (CommRingCat.ofHom eps.toRingHom) ≫ hW₀.fromSpec = (MonObj.one (X := A)).left)
    {N : ℕ} (gens : Fin N → Γ(A.left, W₀))
    (_hgens : letI := A.hom.sectionsAlgebra W₀; Algebra.adjoin E (Set.range gens) = ⊤)
    (H : Subgroup (Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ A))
    (hH_open : letI := A.hom.sectionsAlgebra W₀; ∃ ε > 0, ∀ p : Γ(A.left, W₀) →ₐ[E] E,
      (∀ r : Fin N, ‖(WithVal.equiv (dvrValuation V E)).symm (p (gens r) - eps (gens r))‖ ≤ ε) →
      Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ hW₀.fromSpec) (by
        rw [Category.assoc, A.hom.fromSpec_toSpec hW₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show p.toRingHom.comp (algebraMap E Γ(A.left, W₀)) = RingHom.id E from RingHom.ext p.commutes,
          CommRingCat.ofHom_id, Spec.map_id]; rfl) ∈ H) :
    Finite ((Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ A) ⧸ H) := by
  classical
  let K := DVRFrac V E; let e : K ≃+* E := WithVal.equiv (dvrValuation V E)
  let A_pts := (Over.mk (𝟙 (Spec (CommRingCat.of E))) ⟶ A)
  by_contra h_inf
  have : Infinite (A_pts ⧸ H) := not_finite_iff_infinite.mp h_inf
  let emb := Infinite.natEmbedding (A_pts ⧸ H); let a : ℕ → A_pts := fun n ↦ Quotient.out (emb n)
  have ha_distinct (m n : ℕ) (hmn : m ≠ n) : (a m)⁻¹ * a n ∉ H := fun hmem ↦
    emb.injective.ne hmn (by simpa [a] using (QuotientGroup.eq (s := H)).mpr hmem)
  have ha_chart (x : A_pts) : ∃ i : κ, New.LandsIn x.left (L.opens i) ∧
      ∀ j : κ, ‖e.symm (L.transition i j (.of E) x.left)‖ ≤ 1 := by
    obtain ⟨j₀, hj₀⟩ := L.exists_landsIn x.left; let u : κ → E := fun j ↦ L.transition j₀ j (.of E) x.left
    have hcu := hL.isLinearSystem.isHomogeneousCoords_transition hj₀
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖e.symm (u j)‖) Finset.univ_nonempty
    have hu1 : 1 ≤ ‖e.symm (u i₀)‖ := by simpa [u, L.transition_self j₀ (.of E) x.left hj₀] using hi₀ j₀ (Finset.mem_univ j₀)
    have hui_ne : u i₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu1; norm_num at hu1
    refine ⟨i₀, (hcu.landsIn_iff_isUnit i₀).mpr (Ne.isUnit hui_ne), fun j ↦ ?_⟩
    rw [hcu.transition_eq_mul_inverse (Ne.isUnit hui_ne) j, Ring.inverse_eq_inv', map_mul, map_inv₀, norm_mul, norm_inv]
    exact mul_inv_le_one_of_le₀ (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
  choose idx_of hlands_of hnorm_of using fun n ↦ ha_chart (a n)
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx_of
  have : Infinite {n : ℕ // idx_of n = i₀} := hi₀_inf
  let sub₀ : ℕ → ℕ := fun k ↦ ((Infinite.natEmbedding {n : ℕ // idx_of n = i₀}) k).1
  let v_seq : ℕ → κ → K := fun k j ↦ e.symm (L.transition i₀ j (.of E) (a (sub₀ k)).left)
  have hv_mem : ∀ k, v_seq k ∈ Set.univ.pi (fun _ : κ ↦ Metric.closedBall (0 : K) 1) := fun k j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk := ((Infinite.natEmbedding {n : ℕ // idx_of n = i₀}) k).2; have hn := hnorm_of (sub₀ k) j; rwa [hk] at hn
  obtain ⟨v_lim, _, φ_sub, hφ_mono, hv_tendsto⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall_dvrFrac (V := V) (E := E) 1).tendsto_subseq hv_mem
  let b : ℕ → A_pts := fun k ↦ a (sub₀ (φ_sub k))
  have hb_lands (k) : New.LandsIn (b k).left (L.opens i₀) := ((Infinite.natEmbedding {n : ℕ // idx_of n = i₀}) (φ_sub k)).2 ▸ hlands_of (sub₀ (φ_sub k))
  have hb_distinct (k₁ k₂) (hne : k₁ ≠ k₂) : (b k₁)⁻¹ * b k₂ ∉ H := ha_distinct _ _ (fun heq ↦ hne (hφ_mono.injective ((Infinite.natEmbedding _).injective (Subtype.ext heq))))
  obtain ⟨hU, φ, hφ_surj, hφ_base, hφ_ev⟩ := hL.exists_affine_chart (R := .of E) (s := A.hom) i₀
  have hcoord_ev {t : Spec (.of E) ⟶ A.left} (ht : t ≫ A.hom = 𝟙 _) (htL : New.LandsIn t (L.opens i₀))
      (P : MvPolynomial κ E) : New.PointFn.ofSection (φ P) (.of E) t = MvPolynomial.eval (fun j ↦ L.transition i₀ j (.of E) t) P := by rw [hφ_ev htL P, ht, spec_preimage_id]; rfl
  have hker_vanish (P : MvPolynomial κ E) (hP0 : φ P = 0) : MvPolynomial.eval (fun j ↦ e (v_lim j)) P = 0 := by
    have hev_zero (k) : MvPolynomial.eval (fun j ↦ v_seq (φ_sub k) j) (P.map e.symm.toRingHom) = 0 := by
      have hk := hcoord_ev (b k).w (hb_lands k) P; rw [hP0, New.PointFn.ofSection_eq (hb_lands k), map_zero] at hk
      change MvPolynomial.eval (fun j ↦ e.symm.toRingHom (L.transition i₀ j (.of E) (b k).left)) (P.map e.symm.toRingHom) = 0; rw [eval_map_ringHom, ← hk, map_zero]
    have hlim : MvPolynomial.eval v_lim (P.map e.symm.toRingHom) = 0 := tendsto_nhds_unique
      ((continuous_mvPolynomial_eval (P.map e.symm.toRingHom)).continuousAt.tendsto.comp hv_tendsto) (tendsto_const_nhds.congr fun k ↦ (hev_zero k).symm)
    apply e.symm.injective; change e.symm.toRingHom (MvPolynomial.eval (fun j ↦ e (v_lim j)) P) = e.symm 0
    rw [map_zero, ← hlim, ← eval_map_ringHom e.symm.toRingHom (fun j ↦ e (v_lim j)) P]
    exact congrArg (fun v ↦ MvPolynomial.eval v (P.map e.symm.toRingHom)) (funext fun j ↦ e.symm_apply_apply (v_lim j))
  let ev_lim : Γ(A.left, L.opens i₀) →+* E :=
    { toFun := fun r ↦ MvPolynomial.eval (fun j ↦ e (v_lim j)) (Function.surjInv hφ_surj r)
      map_one' := by
        have h1 := hker_vanish (Function.surjInv hφ_surj 1 - 1) (by rw [map_sub, Function.surjInv_eq hφ_surj, map_one, sub_self])
        rwa [map_sub, map_one, sub_eq_zero] at h1
      map_mul' := fun x y ↦ by
        have h1 := hker_vanish (Function.surjInv hφ_surj (x * y) - Function.surjInv hφ_surj x * Function.surjInv hφ_surj y)
          (by simp [Function.surjInv_eq hφ_surj])
        rwa [map_sub, map_mul, sub_eq_zero] at h1
      map_zero' := hker_vanish _ (Function.surjInv_eq hφ_surj 0)
      map_add' := fun x y ↦ by
        have h1 := hker_vanish (Function.surjInv hφ_surj (x + y) - (Function.surjInv hφ_surj x + Function.surjInv hφ_surj y))
          (by simp [Function.surjInv_eq hφ_surj])
        rwa [map_sub, map_add, sub_eq_zero] at h1 }
  have hev_lim_φ (P : MvPolynomial κ E) : ev_lim (φ P) = MvPolynomial.eval (fun j ↦ e (v_lim j)) P := by
    have h1 := hker_vanish (Function.surjInv hφ_surj (φ P) - P) (by simp [Function.surjInv_eq hφ_surj])
    dsimp only [ev_lim]; rwa [map_sub, sub_eq_zero] at h1
  let a_lim : A_pts := Over.homMk (Spec.map (CommRingCat.ofHom ev_lim) ≫ hU.fromSpec) (by
    rw [Category.assoc, ← hφ_base, New.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show ev_lim.comp (φ.comp MvPolynomial.C) = RingHom.id E from RingHom.ext fun c ↦ by
        change ev_lim (φ (MvPolynomial.C c)) = c; rw [hev_lim_φ, MvPolynomial.eval_C], CommRingCat.ofHom_id, Spec.map_id]; rfl)
  have ha_lim_lands : New.LandsIn a_lim.left (L.opens i₀) := New.landsIn_fromSpec hU _
  have ha_lim_coord (j : κ) : L.transition i₀ j (.of E) a_lim.left = e (v_lim j) := by
    have h1 := hcoord_ev a_lim.w ha_lim_lands (MvPolynomial.X j); rw [MvPolynomial.eval_X] at h1
    change New.PointFn.ofSection (φ (MvPolynomial.X j)) (.of E) (Spec.map (CommRingCat.ofHom ev_lim) ≫ hU.fromSpec) = _ at h1
    rw [New.PointFn.ofSection_map_fromSpec hU (φ (MvPolynomial.X j)) (CommRingCat.ofHom ev_lim)] at h1
    change ev_lim (φ (MvPolynomial.X j)) = _ at h1; rw [hev_lim_φ, MvPolynomial.eval_X] at h1; exact h1.symm
  let tA : A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of E))) := Over.homMk A.hom (Category.comp_id A.hom)
  let m_inv : A ⟶ A := CartesianMonoidalCategory.lift (tA ≫ a_lim⁻¹) (𝟙 A) ≫ μ[A]
  have hm_inv_apply (y : A_pts) : y ≫ m_inv = a_lim⁻¹ * y := by
    change y ≫ (CartesianMonoidalCategory.lift (tA ≫ a_lim⁻¹) (𝟙 A) ≫ μ[A]) = CartesianMonoidalCategory.lift a_lim⁻¹ y ≫ μ[A]
    rw [← Category.assoc]; congr 1; ext1
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        Over.mkIdTerminal.hom_ext (y ≫ tA) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd, Category.comp_id]
  have ha_lim_inv : a_lim.left (IsLocalRing.closedPoint E) ∈ m_inv.left ⁻¹ᵁ W₀ := by
    change (a_lim ≫ m_inv).left (IsLocalRing.closedPoint E) ∈ W₀; rw [hm_inv_apply a_lim, inv_mul_cancel, one_pt_left_eq]; exact e0_mem
  obtain ⟨f₀, hf₀_le, ha_lim_f₀⟩ := hU.exists_basicOpen_le ⟨_, ha_lim_inv⟩ (ha_lim_lands (Set.mem_univ _))
  obtain ⟨Q₀, hQ₀⟩ := hφ_surj f₀
  have hQ₀_lim : MvPolynomial.eval v_lim (Q₀.map e.symm.toRingHom) ≠ 0 := by
    have hne := ((New.PointFn.landsIn_basicOpen ha_lim_lands f₀).mp (New.landsIn_iff_mem.mpr ha_lim_f₀)).ne_zero
    rw [← hQ₀, hcoord_ev a_lim.w ha_lim_lands Q₀] at hne; intro h0; apply hne; apply e.symm.injective
    change e.symm.toRingHom _ = e.symm 0; rw [map_zero, ← h0, ← eval_map_ringHom e.symm.toRingHom (fun j ↦ L.transition i₀ j (.of E) a_lim.left) Q₀]
    congr 2; funext j; exact (congrArg e.symm (ha_lim_coord j)).trans (e.symm_apply_apply _)
  have hQ₀_ev_large : ∀ᶠ k in Filter.atTop, New.LandsIn (b k).left (A.left.basicOpen f₀) := by
    filter_upwards [((continuous_mvPolynomial_eval (Q₀.map e.symm.toRingHom)).continuousAt.tendsto.comp hv_tendsto).eventually_ne hQ₀_lim] with k hk
    rw [New.PointFn.landsIn_basicOpen (hb_lands k) f₀, isUnit_iff_ne_zero, ← hQ₀, hcoord_ev (b k).w (hb_lands k) Q₀]
    intro h0; apply hk; change MvPolynomial.eval (fun j ↦ e.symm.toRingHom (L.transition i₀ j (.of E) (b k).left)) (Q₀.map e.symm.toRingHom) = 0
    rw [eval_map_ringHom, h0, map_zero]
  obtain ⟨ε, hε, hH_ball⟩ := hH_open
  choose P_of d_of hrat_spec using fun r : Fin N ↦ pullback_eval_chart hW₀ m_inv hU f₀ hf₀_le φ hφ_surj
    (fun t j ↦ L.transition i₀ j (.of E) t) (fun {t} ht htL P ↦ hcoord_ev ht htL P) Q₀ hQ₀ (gens r)
  have heps_val (r : Fin N) : eps (gens r) = MvPolynomial.eval (fun j ↦ e (v_lim j)) (P_of r) / (MvPolynomial.eval (fun j ↦ e (v_lim j)) Q₀) ^ d_of r := by
    let _ := A.hom.sectionsAlgebra W₀
    have h1 := hrat_spec r a_lim.left a_lim.w (New.landsIn_iff_mem.mpr ha_lim_f₀)
    have hlim_1 : a_lim.left ≫ m_inv.left = (1 : A_pts).left := by rw [← Over.comp_left, hm_inv_apply a_lim, inv_mul_cancel]
    rw [hlim_1, one_pt_left_eq, ← heps, New.PointFn.ofSection_map_fromSpec hW₀ (gens r) (CommRingCat.ofHom eps.toRingHom)] at h1
    change eps (gens r) = _ at h1; simp only [ha_lim_coord] at h1; exact h1
  have h_close (r : Fin N) : ∀ᶠ k in Filter.atTop, ‖e.symm (New.PointFn.ofSection (gens r) (.of E) ((b k).left ≫ m_inv.left) - eps (gens r))‖ ≤ ε := by
    have htendDiv := ((continuous_mvPolynomial_eval ((P_of r).map e.symm.toRingHom)).continuousAt.tendsto.comp hv_tendsto).div
      (((continuous_mvPolynomial_eval (Q₀.map e.symm.toRingHom)).continuousAt.tendsto.comp hv_tendsto).pow (d_of r)) (pow_ne_zero _ hQ₀_lim)
    filter_upwards [hQ₀_ev_large, (Metric.tendsto_nhds.mp htendDiv) ε hε] with k hk_f0 hk_ball
    have h1 (P : MvPolynomial κ E) : e.symm (MvPolynomial.eval (fun j ↦ L.transition i₀ j (.of E) (b k).left) P) =
        MvPolynomial.eval (fun j ↦ v_seq (φ_sub k) j) (P.map e.symm.toRingHom) := (eval_map_ringHom e.symm.toRingHom _ P).symm
    have h2 (P : MvPolynomial κ E) : e.symm (MvPolynomial.eval (fun j ↦ e (v_lim j)) P) = MvPolynomial.eval v_lim (P.map e.symm.toRingHom) := by
      change e.symm.toRingHom (MvPolynomial.eval (fun j ↦ e (v_lim j)) P) = _
      rw [← eval_map_ringHom e.symm.toRingHom (fun j ↦ e (v_lim j)) P]
      exact congrArg (fun v ↦ MvPolynomial.eval v (P.map e.symm.toRingHom)) (funext fun j ↦ e.symm_apply_apply (v_lim j))
    rw [hrat_spec r (b k).left (b k).w hk_f0, heps_val r, map_sub, map_div₀, map_pow, map_div₀, map_pow, h1, h1, h2, h2, ← dist_eq_norm]
    exact hk_ball.le
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hQ₀_ev_large.and (Filter.eventually_all.mpr h_close))
  have hmem_H (k : ℕ) (hk : k₀ ≤ k) : a_lim⁻¹ * b k ∈ H := by
    let _ := A.hom.sectionsAlgebra W₀
    have hk_W0 : New.LandsIn (a_lim⁻¹ * b k).left W₀ := by rw [← hm_inv_apply (b k), Over.comp_left]; exact (hk₀ k hk).1.mono hf₀_le
    have h_alg : CommRingCat.ofHom (algebraMap E Γ(A.left, W₀)) ≫ New.PointFn.evalSection (a_lim⁻¹ * b k).left hk_W0 = 𝟙 (CommRingCat.of E) :=
      Spec.map_injective (by rw [Spec.map_comp, ← A.hom.fromSpec_toSpec hW₀, ← Category.assoc,
        New.PointFn.map_evalSection_fromSpec hW₀ hk_W0, (a_lim⁻¹ * b k).w, Spec.map_id]; rfl)
    let p_hom : Γ(A.left, W₀) →ₐ[E] E := { (New.PointFn.evalSection (a_lim⁻¹ * b k).left hk_W0).hom with
      commutes' := fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom h_alg) c }
    have hp_eq : Over.homMk (Spec.map (CommRingCat.ofHom p_hom.toRingHom) ≫ hW₀.fromSpec) (by
        rw [Category.assoc, A.hom.fromSpec_toSpec hW₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show p_hom.toRingHom.comp (algebraMap E Γ(A.left, W₀)) = RingHom.id E from RingHom.ext p_hom.commutes,
          CommRingCat.ofHom_id, Spec.map_id]; rfl) = a_lim⁻¹ * b k := Over.OverMorphism.ext (New.PointFn.map_evalSection_fromSpec hW₀ hk_W0)
    rw [← hp_eq]; refine hH_ball p_hom fun r ↦ ?_; have hr := (hk₀ k hk).2 r; rwa [← Over.comp_left, hm_inv_apply (b k), New.PointFn.ofSection_eq hk_W0] at hr
  exact hb_distinct k₀ (k₀ + 1) (by omega) (by
    rw [show (b k₀)⁻¹ * b (k₀ + 1) = (a_lim⁻¹ * b k₀)⁻¹ * (a_lim⁻¹ * b (k₀ + 1)) by group]; exact H.mul_mem (H.inv_mem (hmem_H k₀ le_rfl)) (hmem_H (k₀ + 1) (Nat.le_succ k₀)))

end CompactnessQuotient

section TorsionFibers

private def powKernelSub (G : Type*) [CommGroup G] (m : ℕ) : Subgroup G where
  carrier := {g | g ^ m = 1}
  one_mem' := one_pow m
  mul_mem' {a b} ha hb := show (a * b) ^ m = 1 by rw [mul_pow, show a ^ m = 1 from ha, show b ^ m = 1 from hb, mul_one]
  inv_mem' {a} ha := show a⁻¹ ^ m = 1 by rw [inv_pow, show a ^ m = 1 from ha, inv_one]

private lemma natCard_units_pow_of_primitiveRoot {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {ζ : F} (hζ : IsPrimitiveRoot ζ m) : Nat.card {x : Fˣ // x ^ m = 1} = m := by
  classical
  let f : Polynomial F := Polynomial.X ^ m - 1; have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm 1
  let e_emb : {x : Fˣ // x ^ m = 1} ↪ f.roots.toFinset :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr (by simp [f, ← Units.val_pow_eq_pow_val, hx]))⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Units.ext (congrArg (Subtype.val : f.roots.toFinset → F) h))⟩
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by have h1 := hζ.pow_eq_one; rw [h0, zero_pow hm.ne'] at h1; exact zero_ne_one h1
  let g_emb : Fin m ↪ {x : Fˣ // x ^ m = 1} :=
    ⟨fun k ↦ ⟨Units.mk0 ζ hζ_ne ^ (k : ℕ), Units.ext (by
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← pow_mul, mul_comm (k : ℕ) m, pow_mul, hζ.pow_eq_one, one_pow])⟩,
      fun i j h ↦ Fin.ext (hζ.pow_inj i.isLt j.isLt (by simpa using congrArg (fun z : {x : Fˣ // x ^ m = 1} ↦ (z.1 : F)) h))⟩
  have : Finite {x : Fˣ // x ^ m = 1} := Finite.of_injective _ e_emb.injective
  let _ := Fintype.ofFinite {x : Fˣ // x ^ m = 1}; rw [Nat.card_eq_fintype_card]
  have h1 : f.roots.toFinset.card ≤ m := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans (by
    rw [show f = Polynomial.X ^ m - Polynomial.C 1 by simp [f], Polynomial.natDegree_X_pow_sub_C]))
  have h2 := Fintype.card_le_of_injective _ g_emb.injective; rw [Fintype.card_fin] at h2; exact le_antisymm ((Fintype.card_le_of_injective _ e_emb.injective).trans (by simpa using h1)) h2

private lemma torsion_diagram {F A : Type*} [Field F] [CommGroup A] {g : ℕ}
    (u : (Fin g → Fˣ) →* A) (b : Fin g → u.ker) (hb_span : Subgroup.closure (Set.range fun j ↦ (b j).1) = u.ker)
    (eY : u.ker ≃* Multiplicative (Fin g → ℤ)) {m : ℕ} (hm : 0 < m) {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (hb_root : ∀ j : Fin g, ∃ r : Fin g → Fˣ, r ^ m = (b j).1) [Finite {a : A // a ^ m = 1}]
    (hcard_le : Nat.card {a : A // a ^ m = 1} ≤ m ^ (2 * g)) :
    let Ym : Subgroup u.ker := Subgroup.map (zpowGroupHom m) ⊤
    ∃ (f : powKernelSub ((Fin g → Fˣ) ⧸ u.ker) m →* u.ker ⧸ Ym) (e_u : powKernelSub ((Fin g → Fˣ) ⧸ u.ker) m ≃ {a : A // a ^ m = 1}),
      (∀ q, (e_u q).1 = QuotientGroup.kerLift u q.1) ∧ Function.Surjective f ∧
      (∀ q, f q = QuotientGroup.mk ⟨(Quotient.out q.1) ^ m, by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.out_eq']; exact q.2⟩) ∧
      (∀ q ∈ f.ker, ∃ t : Fin g → Fˣ, t ^ m = 1 ∧ QuotientGroup.mk (s := u.ker) t = q.1) ∧
      Nat.card f.ker = m ^ g ∧ Nat.card {a : A // a ^ m = 1} = m ^ (2 * g) := by
  classical
  let Y := u.ker; let Q := (Fin g → Fˣ) ⧸ Y; let Q_m := powKernelSub Q m; let T_m := powKernelSub (Fin g → Fˣ) m
  let Ym : Subgroup Y := Subgroup.map (zpowGroupHom m) ⊤
  have hroots (y : Fin g → Fˣ) (hy : y ∈ Y) : ∃ r : Fin g → Fˣ, r ^ m = y := by
    have hyc : y ∈ Subgroup.closure (Set.range fun j ↦ (b j).1) := hb_span.symm ▸ (hy : y ∈ u.ker)
    obtain ⟨c, hc⟩ := mem_closure_range_iff_prod_zpow (fun j ↦ (b j).1) hyc; choose r_of hr_of using hb_root
    refine ⟨∏ j : Fin g, r_of j ^ c j, ?_⟩
    rw [← Finset.prod_pow, ← hc]; exact Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hr_of j]
  let f : Q_m →* Y ⧸ Ym :=
    { toFun := fun ⟨q, hq⟩ ↦ QuotientGroup.mk ⟨(Quotient.out q) ^ m, by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.out_eq']; exact hq⟩
      map_one' := (QuotientGroup.eq_one_iff _).mpr ⟨⟨Quotient.out (1 : Q), (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' (1 : Q))⟩, Subgroup.mem_top _, Subtype.ext (by simp)⟩
      map_mul' := fun ⟨q₁, _⟩ ⟨q₂, _⟩ ↦ by
        change QuotientGroup.mk _ = QuotientGroup.mk _ * QuotientGroup.mk _; rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
        refine ⟨⟨(Quotient.out (q₁ * q₂))⁻¹ * (Quotient.out q₁ * Quotient.out q₂), ?_⟩, Subgroup.mem_top _, Subtype.ext (by simp [mul_pow, inv_pow])⟩
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', QuotientGroup.out_eq', inv_mul_cancel] }
  have hker_f : f.ker ≃* T_m := by
    let j_ker : T_m →* f.ker :=
      { toFun := fun ⟨t, ht⟩ ↦ ⟨⟨QuotientGroup.mk t, by change (QuotientGroup.mk (s := Y) t) ^ m = 1; rw [← QuotientGroup.mk_pow, ht, QuotientGroup.mk_one]⟩, by
          change f _ = 1; dsimp [f]; rw [QuotientGroup.eq_one_iff]
          refine ⟨⟨Quotient.out (QuotientGroup.mk (s := Y) t) * t⁻¹, ?_⟩, Subgroup.mem_top _, Subtype.ext (by simp [mul_pow, show t ^ m = 1 from ht])⟩
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', mul_inv_cancel]⟩
        map_one' := Subtype.ext (Subtype.ext rfl), map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
    refine (MulEquiv.ofBijective j_ker ⟨(injective_iff_map_eq_one j_ker).mpr fun ⟨t, ht⟩ h1 ↦ ?_, fun ⟨⟨q, _⟩, hfq⟩ ↦ ?_⟩).symm
    · have htY : t ∈ Y := (QuotientGroup.eq_one_iff _).mp (congr_arg (fun z ↦ (z.1 : Q)) h1)
      have het : eY ⟨t, htY⟩ ^ m = 1 := by rw [← map_pow, show (⟨t, htY⟩ : Y) ^ m = 1 from Subtype.ext ht, map_one]
      have h0 : Multiplicative.toAdd (eY ⟨t, htY⟩) = 0 := funext fun j ↦ (mul_eq_zero.mp (by simpa [toAdd_pow, toAdd_one] using congr_fun (congr_arg Multiplicative.toAdd het) j)).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
      exact Subtype.ext (congr_arg (Subtype.val : Y → Fin g → Fˣ) (eY.injective ((Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)).trans (map_one eY).symm)))
    · obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q; change f _ = 1 at hfq; dsimp [f] at hfq; rw [QuotientGroup.eq_one_iff, Subgroup.mem_map] at hfq
      obtain ⟨z, _, hzpow⟩ := hfq
      refine ⟨⟨Quotient.out (QuotientGroup.mk (s := Y) t) * z.1⁻¹, (by change _ ^ m = 1; have hzm := congr_arg Subtype.val hzpow; dsimp at hzm; change (z : Fin g → Fˣ) ^ (m : ℤ) = _ at hzm; rw [zpow_natCast] at hzm; rw [mul_pow, inv_pow, hzm, mul_inv_cancel])⟩, Subtype.ext (Subtype.ext ?_)⟩
      change QuotientGroup.mk (s := Y) _ = QuotientGroup.mk t; rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', (QuotientGroup.eq_one_iff _).mpr z.2, inv_one, mul_one]
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨t, ht⟩ := hroots y hy
    refine ⟨⟨QuotientGroup.mk t, by change (QuotientGroup.mk (s := Y) t) ^ m = 1; rw [← QuotientGroup.mk_pow, ht, (QuotientGroup.eq_one_iff _).mpr hy]⟩, ?_⟩
    change QuotientGroup.mk _ = QuotientGroup.mk _; rw [QuotientGroup.eq]
    refine ⟨⟨(Quotient.out (QuotientGroup.mk (s := Y) t))⁻¹ * t, ?_⟩, Subgroup.mem_top _, Subtype.ext (by simp [mul_pow, inv_pow, ht])⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_mul_cancel]
  have hker_card : Nat.card f.ker = m ^ g := by
    let eT : T_m ≃ (Fin g → {x : Fˣ // x ^ m = 1}) := ⟨fun ⟨t, ht⟩ i ↦ ⟨t i, congr_fun ht i⟩, fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ (f i).2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr hker_f.toEquiv, Nat.card_congr eT, Nat.card_fun, natCard_units_pow_of_primitiveRoot hm hζ, Nat.card_fin]
  have hYm_card : Nat.card (Y ⧸ Ym) = m ^ g := by
    have : NeZero m := ⟨hm.ne'⟩
    let qm : Y →* Multiplicative (Fin g → ZMod m) := ⟨⟨fun y ↦ Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd (eY y) j : ZMod m)), by ext j; simp⟩, fun _ _ ↦ by rw [← ofAdd_add]; exact congrArg Multiplicative.ofAdd (funext fun j ↦ by simp)⟩
    have hqm_surj : Function.Surjective qm := fun z ↦ ⟨eY.symm (Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd z j).val)), Multiplicative.toAdd.injective (funext fun j ↦ by simp [qm])⟩
    have hqm_ker : qm.ker = Ym := by
      ext y; simp only [MonoidHom.mem_ker, Subgroup.mem_map, Subgroup.mem_top, true_and, zpowGroupHom_apply, qm, Ym]
      refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ Multiplicative.toAdd.injective (funext fun j ↦ by simp [← hz, ZMod.natCast_self])⟩
      choose k hk using fun j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [toAdd_one] using congr_fun (congr_arg Multiplicative.toAdd h) j)
      exact ⟨eY.symm (Multiplicative.ofAdd k), eY.injective (Multiplicative.toAdd.injective (funext fun j ↦ by simp [hk j]))⟩
    rw [← hqm_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qm hqm_surj).toEquiv, Nat.card_congr (Multiplicative.toAdd : Multiplicative (Fin g → ZMod m) ≃ (Fin g → ZMod m)), Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hQ_card : Nat.card Q_m = m ^ (2 * g) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker; rwa [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv, mul_comm, hker_card, hYm_card, ← pow_add, ← two_mul] at h1
  let ι_u : Q_m → {a : A // a ^ m = 1} := fun ⟨q, hq⟩ ↦ ⟨QuotientGroup.kerLift u q, by rw [← map_pow, hq, map_one]⟩
  have hinj : Function.Injective ι_u := fun _ _ h ↦ Subtype.ext (QuotientGroup.kerLift_injective u (congrArg Subtype.val h))
  have hFQ : Finite Q_m := Nat.finite_of_card_ne_zero (hQ_card ▸ pow_ne_zero _ hm.ne'); let _ := Fintype.ofFinite Q_m; let _ := Fintype.ofFinite {a : A // a ^ m = 1}
  have hcard_eq : Fintype.card Q_m = Fintype.card {a : A // a ^ m = 1} := le_antisymm (Fintype.card_le_of_injective ι_u hinj) (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hQ_card]; exact hcard_le)
  refine ⟨f, Equiv.ofBijective ι_u ((Fintype.bijective_iff_injective_and_card ι_u).mpr ⟨hinj, hcard_eq⟩), fun _ ↦ rfl, hf_surj, fun ⟨_, _⟩ ↦ rfl,
    fun ⟨q, hqq⟩ hq ↦ by
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q; change f ⟨QuotientGroup.mk t, hqq⟩ = 1 at hq; dsimp [f] at hq
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_map] at hq; obtain ⟨z, _, hz⟩ := hq
      have hzm : (z : Fin g → Fˣ) ^ m = (Quotient.out (QuotientGroup.mk (s := Y) t)) ^ m := by simpa [zpow_natCast] using congrArg Subtype.val hz
      exact ⟨Quotient.out (QuotientGroup.mk (s := Y) t) * z.1⁻¹, by rw [mul_pow, inv_pow, ← hzm, mul_inv_cancel],
        by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', (QuotientGroup.eq_one_iff _).mpr z.2, inv_one, mul_one]⟩,
    hker_card, by rw [Nat.card_eq_fintype_card, ← hcard_eq, ← Nat.card_eq_fintype_card, hQ_card]⟩

/-- If `u.ker` is rank-`g` free abelian, `F` has a primitive `m`-th root of unity, every basis period has an
`m`-th root in `(Fˣ)^g`, and `#A[m] ≤ m^(2g)`, then `u` surjects onto `A[m]` and `#A[m] = m^(2g)`. -/
theorem surjective_torsion_of_card_le {F A : Type*} [Field F] [CommGroup A] {g : ℕ}
    (u : (Fin g → Fˣ) →* A) (b : Fin g → u.ker) (hb_span : Subgroup.closure (Set.range fun j ↦ (b j).1) = u.ker)
    (h_free : Nonempty (u.ker ≃* Multiplicative (Fin g → ℤ))) {m : ℕ} (hm : 0 < m) {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (hb_root : ∀ j : Fin g, ∃ r : Fin g → Fˣ, r ^ m = (b j).1) [Finite {a : A // a ^ m = 1}]
    (hcard_le : Nat.card {a : A // a ^ m = 1} ≤ m ^ (2 * g)) :
    (∀ a : A, a ^ m = 1 → ∃ x : Fin g → Fˣ, u x = a ∧ x ^ m ∈ u.ker) ∧ Nat.card {a : A // a ^ m = 1} = m ^ (2 * g) := by
  obtain ⟨eY⟩ := h_free; obtain ⟨_, e_u, he_u, _, _, _, _, hA_card⟩ := torsion_diagram u b hb_span eY hm hζ hb_root hcard_le
  refine ⟨fun a ha ↦ ?_, hA_card⟩; let q := e_u.symm ⟨a, ha⟩; obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q.1
  refine ⟨x, ?_, (QuotientGroup.eq_one_iff _).mp (by simpa [powKernelSub, ← hx] using q.2)⟩
  have h1 := congrArg Subtype.val (e_u.apply_symm_apply ⟨a, ha⟩); rwa [he_u q, ← hx] at h1

/-- Specializing `surjective_torsion_of_card_le` to `m = 2` over characteristic `0`: `#A[2] = 2^(2g)`,
every `δ ∈ A[2]` lifts to `(x_of δ, y_of δ)` with fiber size `2^g` over `Y/Y²` and `y_of δ = 1` on `1`. -/
theorem exists_twoTorsion_reps_with_fiber_card {F A : Type*} [Field F] [CharZero F] [CommGroup A]
    {g : ℕ} (u : (Fin g → Fˣ) →* A) (b : Fin g → u.ker) (hb_span : Subgroup.closure (Set.range fun j ↦ (b j).1) = u.ker)
    (h_free : Nonempty (u.ker ≃* Multiplicative (Fin g → ℤ))) (hb_root : ∀ j : Fin g, ∃ r : Fin g → Fˣ, r ^ 2 = (b j).1)
    [Fintype {a : A // a ^ 2 = 1}] (hcard_le : Nat.card {a : A // a ^ 2 = 1} ≤ 2 ^ (2 * g)) :
    Fintype.card {a : A // a ^ 2 = 1} = 2 ^ (2 * g) ∧
      ∃ (x_of : {a : A // a ^ 2 = 1} → (Fin g → Fˣ)) (y_of : {a : A // a ^ 2 = 1} → u.ker),
        (∀ δ : {a : A // a ^ 2 = 1}, u (x_of δ) = δ.1 ∧ (x_of δ) ^ 2 = (y_of δ).1) ∧
        (∀ q : u.ker ⧸ (Subgroup.map (zpowGroupHom 2) ⊤), Nat.card {δ : {a : A // a ^ 2 = 1} // QuotientGroup.mk (y_of δ) = q} = 2 ^ g) ∧
        (∀ δ : {a : A // a ^ 2 = 1}, QuotientGroup.mk (s := Subgroup.map (zpowGroupHom 2) ⊤) (y_of δ) = 1 → y_of δ = 1) := by
  classical
  have hζ2 : IsPrimitiveRoot (-1 : F) 2 := by rw [IsPrimitiveRoot.iff_def]; exact ⟨by norm_num, fun l hl ↦
    even_iff_two_dvd.mp ((neg_one_pow_eq_one_iff_even fun h ↦ two_ne_zero (by linear_combination -h : (2 : F) = 0)).mp hl)⟩
  obtain ⟨eY⟩ := h_free
  obtain ⟨f, e_u, he_u, hf_surj, hf_eq, hker_lift, hker_card, hA_card⟩ := torsion_diagram u b hb_span eY Nat.two_pos hζ2 hb_root hcard_le
  let x_of : {a : A // a ^ 2 = 1} → Fin g → Fˣ := fun δ ↦ if h : e_u.symm δ ∈ f.ker then Classical.choose (hker_lift _ h) else Quotient.out (e_u.symm δ).1
  let y_of : {a : A // a ^ 2 = 1} → u.ker := fun δ ↦ if h : e_u.symm δ ∈ f.ker then 1 else ⟨(Quotient.out (e_u.symm δ).1) ^ 2, by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.out_eq']; exact (e_u.symm δ).2⟩
  have hcoset (δ) : QuotientGroup.mk (s := Subgroup.map (zpowGroupHom 2) ⊤) (y_of δ) = f (e_u.symm δ) := by
    dsimp only [y_of]; split_ifs with h
    · rw [QuotientGroup.mk_one, h.symm]
    · exact (hf_eq (e_u.symm δ)).symm
  refine ⟨by rw [← Nat.card_eq_fintype_card, hA_card], x_of, y_of, fun δ ↦ ?_, fun q ↦ ?_, fun δ h1 ↦ ?_⟩
  · dsimp only [x_of, y_of]; split_ifs with h
    · obtain ⟨ht2, htm⟩ := Classical.choose_spec (hker_lift _ h); refine ⟨?_, by simpa using ht2⟩
      change QuotientGroup.kerLift u (QuotientGroup.mk _) = δ.1; rw [htm, ← he_u (e_u.symm δ)]; exact congrArg Subtype.val (e_u.apply_symm_apply δ)
    · refine ⟨?_, rfl⟩; change QuotientGroup.kerLift u (QuotientGroup.mk (Quotient.out (e_u.symm δ).1)) = δ.1
      rw [QuotientGroup.out_eq', ← he_u (e_u.symm δ)]; exact congrArg Subtype.val (e_u.apply_symm_apply δ)
  · obtain ⟨q₀, rfl⟩ := hf_surj q
    let e_fib : {δ : {a : A // a ^ 2 = 1} // QuotientGroup.mk (y_of δ) = f q₀} ≃ f.ker :=
      ⟨fun ⟨δ, hδ⟩ ↦ ⟨e_u.symm δ * q₀⁻¹, by simp [MonoidHom.mem_ker, hcoset δ ▸ hδ]⟩,
       fun ⟨w, hw⟩ ↦ ⟨e_u (w * q₀), by simp [hcoset, MonoidHom.mem_ker.mp hw]⟩, fun ⟨_, _⟩ ↦ Subtype.ext (by simp), fun ⟨_, _⟩ ↦ Subtype.ext (by simp)⟩
    exact (Nat.card_congr e_fib).trans hker_card
  · have hker : e_u.symm δ ∈ f.ker := by rwa [MonoidHom.mem_ker, ← hcoset]
    dsimp only [y_of]; simp [hker]

end TorsionFibers

end Lib.AlgebraicGeometry.Degeneration
