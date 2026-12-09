module

public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Extensions of Compactness and Torsion Counting

1. `finite_quotient_of_open_chart_ball_of_properSpace`: finite index of an open chart norm-ball
   subgroup in `A(K)` for any `[NormedField K] [ProperSpace K]`.
2. `natCard_torsion_quotient_of_free_lattice`: exact `m`-torsion cardinality `m ^ d` for `V ⧸ Λ`
   when `V` is a `ℚ`-vector space and `Λ ≃+ Fin d → ℤ`.
3. `fieldBaseChangePtsHom`, `fieldBaseChange_pts_injective`, `natCard_torsion_le_of_field_embed`:
   injectivity of field-extension base change on `A(K) ↪ A(L)` and torsion cardinality transfer.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section ProperSpaceCompactness

private lemma continuous_mvPolynomial_eval_ext {K κ : Type} [TopologicalSpace K]
    [CommSemiring K] [ContinuousAdd K] [ContinuousMul K] (P : MvPolynomial κ K) :
    Continuous (fun v : κ → K ↦ MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact continuous_const.congr fun _ ↦ (MvPolynomial.eval_C c).symm
  | add p q hp hq => exact (hp.add hq).congr fun _ ↦ (MvPolynomial.eval_add).symm
  | mul_X p i hp => exact (hp.mul (continuous_apply i)).congr fun _ ↦ by simp

private lemma spec_preimage_id_ext {K : Type} [CommRing K] :
    (Spec.preimage (𝟙 (Spec (CommRingCat.of K)))).hom = RingHom.id K :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective (by simp : Spec.map (Spec.preimage (𝟙 (Spec (CommRingCat.of K)))) = Spec.map (𝟙 (CommRingCat.of K))))

private lemma one_pt_left_eq_ext {K : Type} [CommRing K] {A : Over (Spec (CommRingCat.of K))} [GrpObj A] :
    (1 : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A).left = (MonObj.one (X := A)).left := by
  change (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ η[A]).left = _
  rw [Over.comp_left, show (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))).left = 𝟙 _ by simp, Category.id_comp]

private lemma pullback_eval_chart_ext {K κ : Type} [Field K] {A : Over (Spec (CommRingCat.of K))}
    [GrpObj A] {W₀ : A.left.Opens} (_hW₀ : IsAffineOpen W₀) (m_inv : A ⟶ A)
    {U_i : A.left.Opens} (hU_i : IsAffineOpen U_i) (f₀ : Γ(A.left, U_i))
    (hf₀_le : A.left.basicOpen f₀ ≤ m_inv.left ⁻¹ᵁ W₀)
    (φ : MvPolynomial κ K →+* Γ(A.left, U_i)) (hφ_surj : Function.Surjective φ)
    (coord : (Spec (CommRingCat.of K) ⟶ A.left) → κ → K)
    (hφ_ev : ∀ {t : Spec (CommRingCat.of K) ⟶ A.left}, t ≫ A.hom = 𝟙 _ →
      New.LandsIn t U_i → ∀ P : MvPolynomial κ K,
      New.PointFn.ofSection (φ P) (.of K) t = MvPolynomial.eval (coord t) P)
    (Q₀ : MvPolynomial κ K) (hQ₀ : φ Q₀ = f₀) (g₀ : Γ(A.left, W₀)) :
    ∃ (P : MvPolynomial κ K) (d : ℕ), ∀ (t : Spec (CommRingCat.of K) ⟶ A.left),
      t ≫ A.hom = 𝟙 _ → New.LandsIn t (A.left.basicOpen f₀) →
      New.PointFn.ofSection g₀ (.of K) (t ≫ m_inv.left) =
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
  have hev := congrArg (fun s ↦ New.PointFn.ofSection s (.of K) t) hmul
  dsimp only at hev
  rw [map_mul, Pi.mul_apply, Pi.mul_apply, New.PointFn.ofSection_appLE m_inv.left hf₀_le g₀ ht_f₀] at hev
  change _ * New.PointFn.ofSection (res_f₀ (f₀ ^ d)) (.of K) t = New.PointFn.ofSection (res_f₀ (φ P)) (.of K) t at hev
  rw [New.PointFn.ofSection_map (s := f₀ ^ d) (homOfLE (A.left.basicOpen_le f₀)).op ht_f₀,
    New.PointFn.ofSection_map (s := φ P) (homOfLE (A.left.basicOpen_le f₀)).op ht_f₀,
    New.PointFn.ofSection_eq ht_i (f₀ ^ d), map_pow, ← New.PointFn.ofSection_eq ht_i f₀,
    ← hQ₀, hφ_ev ht_over ht_i Q₀, hφ_ev ht_over ht_i P] at hev
  exact eq_div_of_mul_eq (pow_ne_zero d hf₀_ne) hev

/-- If `A / K` is a group scheme with a projective embedding `L` over a proper normed field `K`,
then any subgroup `H ≤ A(K)` containing a `K`-norm ball around the identity in an affine chart
`W₀ ∋ 1` has finite index in `A(K)`. -/
theorem finite_quotient_of_open_chart_ball_of_properSpace
    {K : Type} [NormedField K] [ProperSpace K]
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
    {κ : Type} [Fintype κ] [Nonempty κ] (L : New.LineBundle A.left κ)
    (hL : L.IsProjEmbedding A.hom)
    {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀)
    (e0_mem : (MonObj.one (X := A)).left (IsLocalRing.closedPoint K) ∈ W₀)
    (eps : letI := A.hom.sectionsAlgebra W₀; Γ(A.left, W₀) →ₐ[K] K)
    (heps : letI := A.hom.sectionsAlgebra W₀
      Spec.map (CommRingCat.ofHom eps.toRingHom) ≫ hW₀.fromSpec = (MonObj.one (X := A)).left)
    {N : ℕ} (gens : Fin N → Γ(A.left, W₀))
    (_hgens : letI := A.hom.sectionsAlgebra W₀; Algebra.adjoin K (Set.range gens) = ⊤)
    (H : Subgroup (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A))
    (hH_open : letI := A.hom.sectionsAlgebra W₀; ∃ ε > 0, ∀ p : Γ(A.left, W₀) →ₐ[K] K,
      (∀ r : Fin N, ‖p (gens r) - eps (gens r)‖ ≤ ε) →
      Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom) ≫ hW₀.fromSpec) (by
        rw [Category.assoc, A.hom.fromSpec_toSpec hW₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show p.toRingHom.comp (algebraMap K Γ(A.left, W₀)) = RingHom.id K from RingHom.ext p.commutes,
          CommRingCat.ofHom_id, Spec.map_id]; rfl) ∈ H) :
    Finite ((Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) ⧸ H) := by
  classical
  let A_pts := (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A)
  by_contra h_inf
  have : Infinite (A_pts ⧸ H) := not_finite_iff_infinite.mp h_inf
  let emb := Infinite.natEmbedding (A_pts ⧸ H); let a : ℕ → A_pts := fun n ↦ Quotient.out (emb n)
  have ha_distinct (m n : ℕ) (hmn : m ≠ n) : (a m)⁻¹ * a n ∉ H := fun hmem ↦
    emb.injective.ne hmn (by simpa [a] using (QuotientGroup.eq (s := H)).mpr hmem)
  have ha_chart (x : A_pts) : ∃ i : κ, New.LandsIn x.left (L.opens i) ∧
      ∀ j : κ, ‖L.transition i j (.of K) x.left‖ ≤ 1 := by
    obtain ⟨j₀, hj₀⟩ := L.exists_landsIn x.left; let u : κ → K := fun j ↦ L.transition j₀ j (.of K) x.left
    have hcu := hL.isLinearSystem.isHomogeneousCoords_transition hj₀
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖u j‖) Finset.univ_nonempty
    have hu1 : 1 ≤ ‖u i₀‖ := by simpa [u, L.transition_self j₀ (.of K) x.left hj₀] using hi₀ j₀ (Finset.mem_univ j₀)
    have hui_ne : u i₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu1; norm_num at hu1
    refine ⟨i₀, (hcu.landsIn_iff_isUnit i₀).mpr (Ne.isUnit hui_ne), fun j ↦ ?_⟩
    rw [hcu.transition_eq_mul_inverse (Ne.isUnit hui_ne) j, Ring.inverse_eq_inv', norm_mul, norm_inv]
    exact mul_inv_le_one_of_le₀ (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
  choose idx_of hlands_of hnorm_of using fun n ↦ ha_chart (a n)
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx_of
  have : Infinite {n : ℕ // idx_of n = i₀} := hi₀_inf
  let sub₀ : ℕ → ℕ := fun k ↦ ((Infinite.natEmbedding {n : ℕ // idx_of n = i₀}) k).1
  let v_seq : ℕ → κ → K := fun k j ↦ L.transition i₀ j (.of K) (a (sub₀ k)).left
  have hv_mem : ∀ k, v_seq k ∈ Set.univ.pi (fun _ : κ ↦ Metric.closedBall (0 : K) 1) := fun k j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk := ((Infinite.natEmbedding {n : ℕ // idx_of n = i₀}) k).2; have hn := hnorm_of (sub₀ k) j; rwa [hk] at hn
  obtain ⟨v_lim, _, φ_sub, hφ_mono, hv_tendsto⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : K) 1).tendsto_subseq hv_mem
  let b : ℕ → A_pts := fun k ↦ a (sub₀ (φ_sub k))
  have hb_lands (k) : New.LandsIn (b k).left (L.opens i₀) := ((Infinite.natEmbedding {n : ℕ // idx_of n = i₀}) (φ_sub k)).2 ▸ hlands_of (sub₀ (φ_sub k))
  have hb_distinct (k₁ k₂) (hne : k₁ ≠ k₂) : (b k₁)⁻¹ * b k₂ ∉ H := ha_distinct _ _ (fun heq ↦ hne (hφ_mono.injective ((Infinite.natEmbedding _).injective (Subtype.ext heq))))
  obtain ⟨hU, φ, hφ_surj, hφ_base, hφ_ev⟩ := hL.exists_affine_chart (R := .of K) (s := A.hom) i₀
  have hcoord_ev {t : Spec (.of K) ⟶ A.left} (ht : t ≫ A.hom = 𝟙 _) (htL : New.LandsIn t (L.opens i₀))
      (P : MvPolynomial κ K) : New.PointFn.ofSection (φ P) (.of K) t = MvPolynomial.eval (fun j ↦ L.transition i₀ j (.of K) t) P := by rw [hφ_ev htL P, ht, spec_preimage_id_ext]; rfl
  have hker_vanish (P : MvPolynomial κ K) (hP0 : φ P = 0) : MvPolynomial.eval v_lim P = 0 := by
    have hev_zero (k) : MvPolynomial.eval (v_seq (φ_sub k)) P = 0 := by
      have hk := hcoord_ev (b k).w (hb_lands k) P
      rw [hP0, New.PointFn.ofSection_eq (hb_lands k), map_zero] at hk; exact hk.symm
    exact tendsto_nhds_unique ((continuous_mvPolynomial_eval_ext P).continuousAt.tendsto.comp hv_tendsto)
      (tendsto_const_nhds.congr fun k ↦ (hev_zero k).symm)
  let ev_lim : Γ(A.left, L.opens i₀) →+* K :=
    { toFun := fun r ↦ MvPolynomial.eval v_lim (Function.surjInv hφ_surj r)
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
  have hev_lim_φ (P : MvPolynomial κ K) : ev_lim (φ P) = MvPolynomial.eval v_lim P := by
    have h1 := hker_vanish (Function.surjInv hφ_surj (φ P) - P) (by simp [Function.surjInv_eq hφ_surj])
    dsimp only [ev_lim]; rwa [map_sub, sub_eq_zero] at h1
  let a_lim : A_pts := Over.homMk (Spec.map (CommRingCat.ofHom ev_lim) ≫ hU.fromSpec) (by
    rw [Category.assoc, ← hφ_base, New.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show ev_lim.comp (φ.comp MvPolynomial.C) = RingHom.id K from RingHom.ext fun c ↦ by
        change ev_lim (φ (MvPolynomial.C c)) = c; rw [hev_lim_φ, MvPolynomial.eval_C], CommRingCat.ofHom_id, Spec.map_id]; rfl)
  have ha_lim_lands : New.LandsIn a_lim.left (L.opens i₀) := New.landsIn_fromSpec hU _
  have ha_lim_coord (j : κ) : L.transition i₀ j (.of K) a_lim.left = v_lim j := by
    have h1 := hcoord_ev a_lim.w ha_lim_lands (MvPolynomial.X j); rw [MvPolynomial.eval_X] at h1
    change New.PointFn.ofSection (φ (MvPolynomial.X j)) (.of K) (Spec.map (CommRingCat.ofHom ev_lim) ≫ hU.fromSpec) = _ at h1
    rw [New.PointFn.ofSection_map_fromSpec hU (φ (MvPolynomial.X j)) (CommRingCat.ofHom ev_lim)] at h1
    change ev_lim (φ (MvPolynomial.X j)) = _ at h1; rw [hev_lim_φ, MvPolynomial.eval_X] at h1; exact h1.symm
  let tA : A ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) := Over.homMk A.hom (Category.comp_id A.hom)
  let m_inv : A ⟶ A := CartesianMonoidalCategory.lift (tA ≫ a_lim⁻¹) (𝟙 A) ≫ μ[A]
  have hm_inv_apply (y : A_pts) : y ≫ m_inv = a_lim⁻¹ * y := by
    change y ≫ (CartesianMonoidalCategory.lift (tA ≫ a_lim⁻¹) (𝟙 A) ≫ μ[A]) = CartesianMonoidalCategory.lift a_lim⁻¹ y ≫ μ[A]
    rw [← Category.assoc]; congr 1; ext1
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        Over.mkIdTerminal.hom_ext (y ≫ tA) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd, Category.comp_id]
  have ha_lim_inv : a_lim.left (IsLocalRing.closedPoint K) ∈ m_inv.left ⁻¹ᵁ W₀ := by
    change (a_lim ≫ m_inv).left (IsLocalRing.closedPoint K) ∈ W₀; rw [hm_inv_apply a_lim, inv_mul_cancel, one_pt_left_eq_ext]; exact e0_mem
  obtain ⟨f₀, hf₀_le, ha_lim_f₀⟩ := hU.exists_basicOpen_le ⟨_, ha_lim_inv⟩ (ha_lim_lands (Set.mem_univ _))
  obtain ⟨Q₀, hQ₀⟩ := hφ_surj f₀
  have hQ₀_lim : MvPolynomial.eval v_lim Q₀ ≠ 0 := by
    have hne := ((New.PointFn.landsIn_basicOpen ha_lim_lands f₀).mp (New.landsIn_iff_mem.mpr ha_lim_f₀)).ne_zero
    rw [← hQ₀, hcoord_ev a_lim.w ha_lim_lands Q₀] at hne; simpa only [ha_lim_coord] using hne
  have hQ₀_ev_large : ∀ᶠ k in Filter.atTop, New.LandsIn (b k).left (A.left.basicOpen f₀) := by
    filter_upwards [((continuous_mvPolynomial_eval_ext Q₀).continuousAt.tendsto.comp hv_tendsto).eventually_ne hQ₀_lim] with k hk
    rw [New.PointFn.landsIn_basicOpen (hb_lands k) f₀, isUnit_iff_ne_zero, ← hQ₀, hcoord_ev (b k).w (hb_lands k) Q₀]; exact hk
  obtain ⟨ε, hε, hH_ball⟩ := hH_open
  choose P_of d_of hrat_spec using fun r : Fin N ↦ pullback_eval_chart_ext hW₀ m_inv hU f₀ hf₀_le φ hφ_surj
    (fun t j ↦ L.transition i₀ j (.of K) t) (fun {t} ht htL P ↦ hcoord_ev ht htL P) Q₀ hQ₀ (gens r)
  have heps_val (r : Fin N) : eps (gens r) = MvPolynomial.eval v_lim (P_of r) / (MvPolynomial.eval v_lim Q₀) ^ d_of r := by
    let _ := A.hom.sectionsAlgebra W₀
    have h1 := hrat_spec r a_lim.left a_lim.w (New.landsIn_iff_mem.mpr ha_lim_f₀)
    have hlim_1 : a_lim.left ≫ m_inv.left = (1 : A_pts).left := by rw [← Over.comp_left, hm_inv_apply a_lim, inv_mul_cancel]
    rw [hlim_1, one_pt_left_eq_ext, ← heps, New.PointFn.ofSection_map_fromSpec hW₀ (gens r) (CommRingCat.ofHom eps.toRingHom)] at h1
    change eps (gens r) = _ at h1; simpa only [ha_lim_coord] using h1
  have h_close (r : Fin N) : ∀ᶠ k in Filter.atTop, ‖New.PointFn.ofSection (gens r) (.of K) ((b k).left ≫ m_inv.left) - eps (gens r)‖ ≤ ε := by
    have htendDiv := ((continuous_mvPolynomial_eval_ext (P_of r)).continuousAt.tendsto.comp hv_tendsto).div
      (((continuous_mvPolynomial_eval_ext Q₀).continuousAt.tendsto.comp hv_tendsto).pow (d_of r)) (pow_ne_zero _ hQ₀_lim)
    filter_upwards [hQ₀_ev_large, (Metric.tendsto_nhds.mp htendDiv) ε hε] with k hk_f0 hk_ball
    rw [hrat_spec r (b k).left (b k).w hk_f0, heps_val r, ← dist_eq_norm]; exact hk_ball.le
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hQ₀_ev_large.and (Filter.eventually_all.mpr h_close))
  have hmem_H (k : ℕ) (hk : k₀ ≤ k) : a_lim⁻¹ * b k ∈ H := by
    let _ := A.hom.sectionsAlgebra W₀
    have hk_W0 : New.LandsIn (a_lim⁻¹ * b k).left W₀ := by rw [← hm_inv_apply (b k), Over.comp_left]; exact (hk₀ k hk).1.mono hf₀_le
    have h_alg : CommRingCat.ofHom (algebraMap K Γ(A.left, W₀)) ≫ New.PointFn.evalSection (a_lim⁻¹ * b k).left hk_W0 = 𝟙 (CommRingCat.of K) :=
      Spec.map_injective (by rw [Spec.map_comp, ← A.hom.fromSpec_toSpec hW₀, ← Category.assoc,
        New.PointFn.map_evalSection_fromSpec hW₀ hk_W0, (a_lim⁻¹ * b k).w, Spec.map_id]; rfl)
    let p_hom : Γ(A.left, W₀) →ₐ[K] K := { (New.PointFn.evalSection (a_lim⁻¹ * b k).left hk_W0).hom with
      commutes' := fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom h_alg) c }
    have hp_eq : Over.homMk (Spec.map (CommRingCat.ofHom p_hom.toRingHom) ≫ hW₀.fromSpec) (by
        rw [Category.assoc, A.hom.fromSpec_toSpec hW₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show p_hom.toRingHom.comp (algebraMap K Γ(A.left, W₀)) = RingHom.id K from RingHom.ext p_hom.commutes,
          CommRingCat.ofHom_id, Spec.map_id]; rfl) = a_lim⁻¹ * b k := Over.OverMorphism.ext (New.PointFn.map_evalSection_fromSpec hW₀ hk_W0)
    rw [← hp_eq]; refine hH_ball p_hom fun r ↦ ?_; have hr := (hk₀ k hk).2 r; rwa [← Over.comp_left, hm_inv_apply (b k), New.PointFn.ofSection_eq hk_W0] at hr
  exact hb_distinct k₀ (k₀ + 1) (by omega) (by
    rw [show (b k₀)⁻¹ * b (k₀ + 1) = (a_lim⁻¹ * b k₀)⁻¹ * (a_lim⁻¹ * b (k₀ + 1)) by group]; exact H.mul_mem (H.inv_mem (hmem_H k₀ le_rfl)) (hmem_H (k₀ + 1) (Nat.le_succ k₀)))

end ProperSpaceCompactness

section LatticeTorsion

/-- Exact `m`-torsion cardinality `m ^ d` for the quotient `V ⧸ Λ` of a `ℚ`-vector space `V`
by a rank-`d` free abelian subgroup `Λ ≃+ (Fin d → ℤ)`. -/
theorem natCard_torsion_quotient_of_free_lattice {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Λ : AddSubgroup V) {d : ℕ} (eΛ : Λ ≃+ (Fin d → ℤ)) {m : ℕ} (hm : 0 < m) :
    Finite {x : V ⧸ Λ // m • x = 0} ∧ Nat.card {x : V ⧸ Λ // m • x = 0} = m ^ d := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnsmul (n : ℕ) (x : V) : n • x = (n : ℚ) • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [add_nsmul, one_nsmul, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hsmul_inv (v : V) : m • ((m : ℚ)⁻¹ • v) = v := by
    rw [hnsmul, smul_smul, mul_inv_cancel₀ hm0, one_smul]
  have hmem_of (x : {x : V ⧸ Λ // m • x = 0}) : m • Quotient.out x.1 ∈ Λ := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, QuotientAddGroup.out_eq']; exact x.2
  let e_tor : {x : V ⧸ Λ // m • x = 0} ≃ (Fin d → ZMod m) :=
    { toFun := fun x i ↦ (eΛ ⟨m • Quotient.out x.1, hmem_of x⟩ i : ZMod m)
      invFun := fun c ↦ ⟨QuotientAddGroup.mk ((m : ℚ)⁻¹ • (eΛ.symm (fun i ↦ ((c i).val : ℤ)) : V)), by
        rw [← QuotientAddGroup.mk_nsmul, hsmul_inv, QuotientAddGroup.eq_zero_iff]; exact (eΛ.symm _).2⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        let v₀ := Quotient.out x; let k := eΛ ⟨m • v₀, hmem_of ⟨x, hx⟩⟩
        have hdvd (i : Fin d) : (m : ℤ) ∣ (((k i : ZMod m).val : ℤ) - k i) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; simp)
        choose q hq using hdvd
        let w : Λ := eΛ.symm q
        have hdiffΛ : eΛ.symm (fun i ↦ ((k i : ZMod m).val : ℤ)) - ⟨m • v₀, hmem_of ⟨x, hx⟩⟩ = m • w :=
          eΛ.injective (funext fun i ↦ by simpa [w, k, nsmul_eq_mul] using hq i)
        have hdiffV : (eΛ.symm (fun i ↦ ((k i : ZMod m).val : ℤ)) : V) - m • v₀ = (m : ℚ) • (w : V) := by
          rw [← hnsmul]; exact congrArg (Subtype.val : Λ → V) hdiffΛ
        have hq_mem : (m : ℚ)⁻¹ • (eΛ.symm (fun i ↦ ((k i : ZMod m).val : ℤ)) : V) - v₀ ∈ Λ := by
          have h1 := congrArg ((m : ℚ)⁻¹ • ·) hdiffV
          rw [smul_sub, hnsmul m v₀, smul_smul, inv_mul_cancel₀ hm0, one_smul, smul_smul, inv_mul_cancel₀ hm0, one_smul] at h1
          rw [h1]; exact w.2
        refine (QuotientAddGroup.eq.mpr ?_).trans (QuotientAddGroup.out_eq' x)
        have hneg : -((m : ℚ)⁻¹ • (eΛ.symm (fun i ↦ ((k i : ZMod m).val : ℤ)) : V)) + v₀ =
            -((m : ℚ)⁻¹ • (eΛ.symm (fun i ↦ ((k i : ZMod m).val : ℤ)) : V) - v₀) := by abel
        change -((m : ℚ)⁻¹ • (eΛ.symm (fun i ↦ ((k i : ZMod m).val : ℤ)) : V)) + v₀ ∈ Λ
        rw [hneg]; exact Λ.neg_mem hq_mem)
      right_inv := fun c ↦ funext fun i ↦ by
        let l₀ := eΛ.symm (fun j ↦ ((c j).val : ℤ))
        let v₀ := (m : ℚ)⁻¹ • (l₀ : V)
        let v₁ := Quotient.out (QuotientAddGroup.mk v₀ : V ⧸ Λ)
        have hsub : -v₀ + v₁ ∈ Λ := (QuotientAddGroup.eq).mp (QuotientAddGroup.out_eq' (QuotientAddGroup.mk v₀)).symm
        let w : Λ := ⟨-v₀ + v₁, hsub⟩
        have hv₁_eq : m • v₁ = (l₀ : V) + m • (w : V) := by
          have hvw : v₁ = v₀ + (w : V) := by show v₁ = v₀ + (-v₀ + v₁); abel
          rw [hvw, smul_add, hsmul_inv]
        have hx₀ : m • (QuotientAddGroup.mk v₀ : V ⧸ Λ) = 0 := by
          rw [← QuotientAddGroup.mk_nsmul, hsmul_inv, QuotientAddGroup.eq_zero_iff]; exact l₀.2
        have hΛ_eq : (⟨m • v₁, hmem_of ⟨QuotientAddGroup.mk v₀, hx₀⟩⟩ : Λ) = l₀ + m • w :=
          Subtype.ext (by simpa using hv₁_eq)
        have he : (eΛ ⟨m • v₁, hmem_of ⟨QuotientAddGroup.mk v₀, hx₀⟩⟩ i : ZMod m) = c i := by
          rw [hΛ_eq, map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, Int.cast_add, nsmul_eq_mul,
            Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
          simp [l₀]
        exact he }
  have hfin : Finite {x : V ⧸ Λ // m • x = 0} := Finite.of_equiv _ e_tor.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr e_tor, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

end LatticeTorsion

section FieldBaseChange

/-- Base-change precomposition `(Over.mk (𝟙 (Spec (.of K))) ⟶ A) →* (Over.mk (Spec.map (ofHom e)) ⟶ A)`
induced by a field homomorphism `e : K →+* L`. -/
def fieldBaseChangePtsHom {K L : Type} [Field K] [Field L] (e : K →+* L)
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] :
    (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) →*
      (Over.mk (Spec.map (CommRingCat.ofHom e)) ⟶ A) where
  toFun p := (Over.homMk (Spec.map (CommRingCat.ofHom e)) (by simp) :
    Over.mk (Spec.map (CommRingCat.ofHom e)) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ p
  map_one' := by
    change _ ≫ (CartesianMonoidalCategory.toUnit _ ≫ η[A]) = CartesianMonoidalCategory.toUnit _ ≫ η[A]
    rw [← Category.assoc, Subsingleton.elim (_ ≫ CartesianMonoidalCategory.toUnit _) (CartesianMonoidalCategory.toUnit _)]
  map_mul' p q := by
    change _ ≫ (CartesianMonoidalCategory.lift p q ≫ μ[A]) = CartesianMonoidalCategory.lift (_ ≫ p) (_ ≫ q) ≫ μ[A]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]

/-- Base change along a field homomorphism `e : K →+* L` is injective on `K`-points `A(K) ↪ A(L)`. -/
theorem fieldBaseChange_pts_injective {K L : Type} [Field K] [Field L] (e : K →+* L)
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] :
    Function.Injective (fieldBaseChangePtsHom e A) := by
  intro p q hpq
  have hpq_left : Spec.map (CommRingCat.ofHom e) ≫ p.left = Spec.map (CommRingCat.ofHom e) ≫ q.left :=
    congrArg Over.Hom.left hpq
  let xL : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
  let xK : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have h_bot (p0 : PrimeSpectrum K) : p0.asIdeal = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hx0 ↦
      p0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (Ne.isUnit hx0))
  have hpt : Spec.map (CommRingCat.ofHom e) xL = xK :=
    PrimeSpectrum.ext ((h_bot _).trans (h_bot _).symm)
  have hpq_pt : p.left xK = q.left xK := by
    rw [← hpt, ← Scheme.Hom.comp_apply, hpq_left, Scheme.Hom.comp_apply]
  obtain ⟨_, ⟨U, hU_aff, rfl⟩, hpU, _⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p.left xK)) isOpen_univ
  have hU : IsAffineOpen U := hU_aff
  have hpL : New.LandsIn p.left U := New.landsIn_iff_mem.mpr hpU
  have hqL : New.LandsIn q.left U := New.landsIn_iff_mem.mpr (hpq_pt ▸ hpU)
  have hev_eq : New.PointFn.evalSection p.left hpL = New.PointFn.evalSection q.left hqL := by
    refine ConcreteCategory.hom_ext _ _ fun r ↦ e.injective ?_
    have hp_val : New.PointFn.ofSection r (.of L) (Spec.map (CommRingCat.ofHom e) ≫ p.left) =
        e (New.PointFn.evalSection p.left hpL r) := by
      conv_lhs => rw [← New.PointFn.map_evalSection_fromSpec hU hpL]
      rw [← Category.assoc, ← Spec.map_comp, New.PointFn.ofSection_map_fromSpec]; rfl
    have hq_val : New.PointFn.ofSection r (.of L) (Spec.map (CommRingCat.ofHom e) ≫ q.left) =
        e (New.PointFn.evalSection q.left hqL r) := by
      conv_lhs => rw [← New.PointFn.map_evalSection_fromSpec hU hqL]
      rw [← Category.assoc, ← Spec.map_comp, New.PointFn.ofSection_map_fromSpec]; rfl
    rw [← hp_val, ← hq_val, hpq_left]
  exact Over.OverMorphism.ext (by
    rw [← New.PointFn.map_evalSection_fromSpec hU hpL, hev_eq, New.PointFn.map_evalSection_fromSpec hU hqL])

/-- Torsion cardinality bound transfers back along any injective homomorphism `A(L) →* B`. -/
theorem natCard_torsion_le_of_field_embed {K L : Type} [Field K] [Field L] (e : K →+* L)
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] {B : Type*} [CommGroup B]
    (φ : (Over.mk (Spec.map (CommRingCat.ofHom e)) ⟶ A) →* B) (hφ : Function.Injective φ)
    {m M : ℕ} [Finite {b : B // b ^ m = 1}] (hcard : Nat.card {b : B // b ^ m = 1} ≤ M) :
    Finite {a : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) // a ^ m = 1} ∧
      Nat.card {a : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) // a ^ m = 1} ≤ M := by
  let ψ := φ.comp (fieldBaseChangePtsHom e A)
  have hψ : Function.Injective ψ := hφ.comp (fieldBaseChange_pts_injective e A)
  let f_tor : {a : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) // a ^ m = 1} → {b : B // b ^ m = 1} :=
    fun ⟨a, ha⟩ ↦ ⟨ψ a, by rw [← map_pow, ha, map_one]⟩
  have hf_inj : Function.Injective f_tor := fun _ _ h ↦ Subtype.ext (hψ (congrArg Subtype.val h))
  have hfin : Finite {a : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) // a ^ m = 1} := Finite.of_injective f_tor hf_inj
  let _ := Fintype.ofFinite {a : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) // a ^ m = 1}
  let _ := Fintype.ofFinite {b : B // b ^ m = 1}
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card]; exact (Fintype.card_le_of_injective f_tor hf_inj).trans (by rwa [← Nat.card_eq_fintype_card])

/-- Additive version of `natCard_torsion_le_of_field_embed` for `[AddCommGroup B]`. -/
theorem natCard_torsion_le_of_field_embed_add {K L : Type} [Field K] [Field L] (e : K →+* L)
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] {B : Type*} [AddCommGroup B]
    (φ : (Over.mk (Spec.map (CommRingCat.ofHom e)) ⟶ A) →* Multiplicative B) (hφ : Function.Injective φ)
    {m M : ℕ} [Finite {b : B // m • b = 0}] (hcard : Nat.card {b : B // m • b = 0} ≤ M) :
    Finite {a : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) // a ^ m = 1} ∧
      Nat.card {a : (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A) // a ^ m = 1} ≤ M := by
  let eB : {b : Multiplicative B // b ^ m = 1} ≃ {b : B // m • b = 0} :=
    ⟨fun ⟨b, hb⟩ ↦ ⟨Multiplicative.toAdd b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨Multiplicative.ofAdd b, hb⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have : Finite {b : Multiplicative B // b ^ m = 1} := Finite.of_equiv _ eB.symm
  exact natCard_torsion_le_of_field_embed e A φ hφ (by rwa [Nat.card_congr eB])

end FieldBaseChange

end Lib.AlgebraicGeometry.Degeneration
