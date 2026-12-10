module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ConstHom
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Uniqueness

/-!
# Rigidity of Algebraic Constants under `orbitK1ScaleAct` (`K1AlgConst`)

Proves `dominantFunctionFieldMap_orbitK1ScaleAct_eq_of_isAlgebraic`: every `y ∈ K(U'_{c₀, muLine})`
algebraic over `M.KGlob` is fixed by `orbitK1ScaleAct a`. This feeds into
`TensorFixedField.isUnit_of_ne_zero_of_forall_congr_eq` to make the twisted field `L^μ` a `Field`
unconditionally (without proving linear disjointness first).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.PointFn New.Variety
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section K1AlgConst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma exists_generic_orbitK1_in_open (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫)
    {V : Set (InfinitePlace F → ℂ)} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVU : V ⊆ halfSpaceSet F) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    ∃ b ∈ V, ((orbitK1Closure M 𝔫 c₀ T).point
        (fun w ↦ UpperHalfPlane.ofComplex (b w))).left specCPt =
      genericPoint (orbitK1Scheme M 𝔫 c₀ T) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  have : LocallyOfFiniteType (orbitK1Base M 𝔫 c₀ T) := locallyOfFiniteType_orbitK1Base M 𝔫 c₀ T
  have : Countable M.OGlob := M.countable_OGlob
  let φ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ orbitK1Scheme M 𝔫 c₀ T) :=
    fun z ↦ ((orbitK1Closure M 𝔫 c₀ T).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left
  have hφ : ∀ z ∈ halfSpaceSet F, HolomorphicAt φ z := fun _ hz ↦
    holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T hz
  obtain ⟨c, hcV⟩ := hVne
  obtain ⟨b, hbV, hbc⟩ := Variety.exists_mem_eventually_specializes (orbitK1Base M 𝔫 c₀ T)
    isOpen_halfSpaceSet hφ hV (subset_closure hcV) (hVU hcV)
  let G : Set (InfinitePlace F → ℂ) := {x | ∀ᶠ e in nhds x, φ b specCPt ⤳ φ e specCPt}
  have hG : IsOpen G := isOpen_setOfPred_eventually_nhds
  have h_all : halfSpaceSet F ⊆ G := by
    refine isConnected_halfSpaceSet.isPreconnected.subset_of_closure_inter_subset hG
      ⟨c, hVU hcV, hbc⟩ fun x hx ↦ ?_
    obtain ⟨d, hdG, hdx⟩ := Variety.exists_mem_eventually_specializes (orbitK1Base M 𝔫 c₀ T)
      isOpen_halfSpaceSet hφ hG hx.1 hx.2
    exact hdx.mono fun e hde ↦ hdG.self_of_nhds.trans hde
  have hspec : ∀ τ : HilbertHalfSpace F,
      φ b specCPt ⤳ ((orbitK1Closure M 𝔫 c₀ T).point τ).left specCPt := fun τ ↦ by
    have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [φ, hτ_eq] using (h_all hτ_mem).self_of_nhds
  have hdense : IsDenseFamily (fun _ : Unit ↦ φ b) :=
    (orbitK1Closure M 𝔫 c₀ T).isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), hspec τ⟩
  have hcl : closure ({φ b specCPt} : Set (orbitK1Scheme M 𝔫 c₀ T)) = Set.univ := by
    have h1 := hdense.closure_range
    have h_rng : Set.range (fun _ : Unit ↦ φ b specCPt) = {φ b specCPt} := by ext x; simp
    rwa [h_rng] at h1
  exact ⟨b, hbV, ((genericPoint_spec (orbitK1Scheme M 𝔫 c₀ T)).eq
    (isGenericPoint_def.mpr (hcl.trans Set.top_eq_univ.symm))).symm⟩

private lemma exists_const_eval_of_isAlgebraic (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫)
    (y : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ T
      (orbitK1Scheme M 𝔫 c₀ T).functionField)
    (hy : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ T
      @IsAlgebraic M.KGlob (orbitK1Scheme M 𝔫 c₀ T).functionField _ _
        (orbitK1ConstHom M 𝔫 c₀ T).toAlgebra y) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    ∃ z₀ : ℂ, ∀ (W : (orbitK1Scheme M 𝔫 c₀ T).Opens) [Nonempty W], IsAffineOpen W →
      ∀ (τ : HilbertHalfSpace F), LandsIn ((orbitK1Closure M 𝔫 c₀ T).point τ).left W →
      ∀ (s₁ s₂ : Γ(orbitK1Scheme M 𝔫 c₀ T, W)),
        (orbitK1Scheme M 𝔫 c₀ T).germToFunctionField W s₁ =
          y * (orbitK1Scheme M 𝔫 c₀ T).germToFunctionField W s₂ →
        PointFn.ofSection s₁ (.of ℂ) ((orbitK1Closure M 𝔫 c₀ T).point τ).left =
          z₀ * PointFn.ofSection s₂ (.of ℂ) ((orbitK1Closure M 𝔫 c₀ T).point τ).left := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  let X := orbitK1Scheme M 𝔫 c₀ T
  let φ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ X) :=
    fun z ↦ ((orbitK1Closure M 𝔫 c₀ T).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left
  obtain ⟨Q, hQ0, hQy⟩ := exists_clear_denom_poly M (orbitK1ConstHom M 𝔫 c₀ T) hy
  have hQ_ring : Q.eval₂ (schemeConstRingHom M (orbitK1Base M 𝔫 c₀ T)) y = 0 := by
    have hcomp : (orbitK1ConstHom M 𝔫 c₀ T).comp (algebraMap M.OGlob M.KGlob) =
        schemeConstRingHom M (orbitK1Base M 𝔫 c₀ T) := by
      ext r; simp only [RingHom.comp_apply, orbitK1ConstHom]
      exact schemeConstFieldHom_algebraMap M _ _ r
    rwa [← hcomp]
  let Q_ℂ : ℂ[X] := Q.map M.ιO
  have hQ_ℂ0 : Q_ℂ ≠ 0 := (Polynomial.map_ne_zero_iff M.hιO).mpr hQ0
  have hQ_ℂ_deg : Q_ℂ.natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective M.hιO Q
  have hhomog : ∀ (W : X.Opens) [Nonempty W] (τ : HilbertHalfSpace F)
      (hτW : LandsIn ((orbitK1Closure M 𝔫 c₀ T).point τ).left W) (s₁ s₂ : Γ(X, W)),
      X.germToFunctionField W s₁ = y * X.germToFunctionField W s₂ →
      (Q_ℂ.roots.map fun r ↦
        PointFn.ofSection s₁ (.of ℂ) ((orbitK1Closure M 𝔫 c₀ T).point τ).left -
          r * PointFn.ofSection s₂ (.of ℂ) ((orbitK1Closure M 𝔫 c₀ T).point τ).left).prod = 0 := by
    intro W _ τ hτW s₁ s₂ hs
    let cSec (r : M.OGlob) : Γ(X, W) :=
      X.presheaf.map (homOfLE le_top).op
        ((orbitK1Base M 𝔫 c₀ T).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
    let P_sec : Γ(X, W) :=
      ∑ k ∈ Finset.range (Q.natDegree + 1), cSec (Q.coeff k) * s₁ ^ k * s₂ ^ (Q.natDegree - k)
    have hP_zero : P_sec = 0 := by
      apply X.germToFunctionField_injective W
      rw [map_zero, map_sum]
      have hc_germ (r : M.OGlob) :
          X.germToFunctionField W (cSec r) = schemeConstRingHom M (orbitK1Base M 𝔫 c₀ T) r :=
        ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE le_top) (genericPoint X) _) _
      have hterm : ∀ k ∈ Finset.range (Q.natDegree + 1),
          X.germToFunctionField W (cSec (Q.coeff k) * s₁ ^ k * s₂ ^ (Q.natDegree - k)) =
            schemeConstRingHom M (orbitK1Base M 𝔫 c₀ T) (Q.coeff k) * y ^ k *
              (X.germToFunctionField W s₂) ^ Q.natDegree := fun k hk ↦ by
        have hk_le : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [map_mul, map_mul, map_pow, map_pow, hc_germ, hs, mul_pow, mul_assoc, mul_assoc,
          ← pow_add, Nat.add_sub_of_le hk_le]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have heval : ∑ k ∈ Finset.range (Q.natDegree + 1),
          schemeConstRingHom M (orbitK1Base M 𝔫 c₀ T) (Q.coeff k) * y ^ k = 0 := by
        rwa [← Polynomial.eval₂_eq_sum_range]
      rw [heval, zero_mul]
    have hev_c (r : M.OGlob) :
        PointFn.evalSection ((orbitK1Closure M 𝔫 c₀ T).point τ).left hτW (cSec r) = M.ιO r := by
      rw [← PointFn.ofSection_eq hτW,
        PointFn.ofSection_map (s := (orbitK1Base M 𝔫 c₀ T).appTop
          ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) (homOfLE le_top).op hτW,
        PointFn.ofSection_appTop, Over.w ((orbitK1Closure M 𝔫 c₀ T).point τ)]
      exact PointFn.ofSection_ΓSpecIso_inv (CommRingCat.ofHom M.ιO) r
    have hev0 := congrArg (PointFn.evalSection ((orbitK1Closure M 𝔫 c₀ T).point τ).left hτW) hP_zero
    rw [map_zero, map_sum] at hev0
    have hsum_eq : ∑ k ∈ Finset.range (Q_ℂ.natDegree + 1),
        Q_ℂ.coeff k * (PointFn.ofSection s₁ (.of ℂ) ((orbitK1Closure M 𝔫 c₀ T).point τ).left) ^ k *
          (PointFn.ofSection s₂ (.of ℂ) ((orbitK1Closure M 𝔫 c₀ T).point τ).left) ^
            (Q_ℂ.natDegree - k) = 0 := by
      rw [hQ_ℂ_deg, ← hev0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_map, map_mul, map_mul, map_pow, map_pow, hev_c,
        PointFn.ofSection_eq hτW, PointFn.ofSection_eq hτW]
    rw [homog_eval_eq_leadingCoeff_mul_prod_roots Q_ℂ] at hsum_eq
    exact (mul_eq_zero.mp hsum_eq).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hQ_ℂ0)
  let S (z : ℂ) : Set (InfinitePlace F → ℂ) :=
    {b | b ∈ halfSpaceSet F ∧ ∀ (W : X.Opens) [Nonempty W], IsAffineOpen W → LandsIn (φ b) W →
      ∀ (t₁ t₂ : Γ(X, W)), X.germToFunctionField W t₁ = y * X.germToFunctionField W t₂ →
        PointFn.ofSection t₁ (.of ℂ) (φ b) = z * PointFn.ofSection t₂ (.of ℂ) (φ b)}
  have hcover : ∀ b ∈ halfSpaceSet F, ∃ r : ℂ, b ∈ interior (S r) := fun b hb ↦ by
    obtain ⟨Wb, hWb, hbWb⟩ := exists_isAffineOpen_landsIn (φ b)
    have : Nonempty Wb := ⟨⟨_, landsIn_iff_mem.1 hbWb⟩⟩
    have : IsFractionRing Γ(X, Wb) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X Wb hWb
    obtain ⟨s₁, s₂, hs₂_nzd, hs_eq⟩ := IsFractionRing.div_surjective (A := Γ(X, Wb)) y
    have hs₂_ne0 : s₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs₂_nzd
    have hs_mul : X.germToFunctionField Wb s₁ = y * X.germToFunctionField Wb s₂ := by
      have hne : X.germToFunctionField Wb s₂ ≠ 0 :=
        (map_ne_zero_iff _ (X.germToFunctionField_injective Wb)).mpr hs₂_ne0
      change algebraMap Γ(X, Wb) X.functionField s₁ / algebraMap Γ(X, Wb) X.functionField s₂ = y at hs_eq
      exact (div_eq_iff hne).mp hs_eq
    obtain ⟨N, ⟨hN_open, hbN, hN_conn⟩, hN⟩ : ∃ N : Set (InfinitePlace F → ℂ),
        (IsOpen N ∧ b ∈ N ∧ IsConnected N) ∧ ∀ e ∈ N, e ∈ halfSpaceSet F ∧ LandsIn (φ e) Wb :=
      (LocallyConnectedSpace.open_connected_basis b).mem_iff.1
        ((isOpen_halfSpaceSet.eventually_mem hb).and
          (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T hb (isRegularOn_ofSection (0 : Γ(X, Wb))) hbWb).1)
    have han₁ : AnalyticOnNhd ℂ (fun e ↦ PointFn.ofSection s₁ (.of ℂ) (φ e)) N := fun e he ↦
      (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T (hN e he).1 (isRegularOn_ofSection s₁) (hN e he).2).2
    have han₂ : AnalyticOnNhd ℂ (fun e ↦ PointFn.ofSection s₂ (.of ℂ) (φ e)) N := fun e he ↦
      (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T (hN e he).1 (isRegularOn_ofSection s₂) (hN e he).2).2
    obtain ⟨r, -, hr_eq⟩ := exists_root_eqOn_of_prod_zero hN_open hN_conn han₁ han₂ fun e he ↦
      hhomog Wb (fun w ↦ UpperHalfPlane.ofComplex (e w)) (hN e he).2 s₁ s₂ hs_mul
    refine ⟨r, mem_interior.mpr ⟨N, fun e he ↦ ⟨(hN e he).1, fun W _ _ heW t₁ t₂ ht ↦ ?_⟩, hN_open, hbN⟩⟩
    obtain ⟨N', ⟨hN'_open, heN', hN'_conn⟩, hN'⟩ : ∃ N' : Set (InfinitePlace F → ℂ),
        (IsOpen N' ∧ e ∈ N' ∧ IsConnected N') ∧ ∀ u ∈ N', u ∈ N ∧ LandsIn (φ u) W :=
      (LocallyConnectedSpace.open_connected_basis e).mem_iff.1
        ((hN_open.eventually_mem he).and
          (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T (hN e he).1 (isRegularOn_ofSection (0 : Γ(X, W))) heW).1)
    let W' : X.Opens := W ⊓ Wb
    have : Nonempty W' := ⟨⟨_, ⟨landsIn_iff_mem.1 heW, landsIn_iff_mem.1 (hN e he).2⟩⟩⟩
    have hsec_eq : X.presheaf.map (homOfLE inf_le_left).op t₁ * X.presheaf.map (homOfLE inf_le_right).op s₂ =
        X.presheaf.map (homOfLE inf_le_left).op t₂ * X.presheaf.map (homOfLE inf_le_right).op s₁ := by
      apply X.germToFunctionField_injective W'
      have hresL (t : Γ(X, W)) :
          X.germToFunctionField W' (X.presheaf.map (homOfLE inf_le_left).op t) =
            X.germToFunctionField W t :=
        ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE inf_le_left) (genericPoint X) _) t
      have hresR (s : Γ(X, Wb)) :
          X.germToFunctionField W' (X.presheaf.map (homOfLE inf_le_right).op s) =
            X.germToFunctionField Wb s :=
        ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE inf_le_right) (genericPoint X) _) s
      rw [map_mul, map_mul, hresL, hresL, hresR, hresR, ht, hs_mul]; ring
    have hmul0 : ∀ u ∈ N', (PointFn.ofSection t₁ (.of ℂ) (φ u) - r * PointFn.ofSection t₂ (.of ℂ) (φ u)) *
        PointFn.ofSection s₂ (.of ℂ) (φ u) = 0 := fun u hu ↦ by
      have huW' : LandsIn (φ u) W' := landsIn_inf.2 ⟨(hN' u hu).2, (hN u (hN' u hu).1).2⟩
      have h1 := congrArg (PointFn.evalSection (φ u) huW') hsec_eq
      rw [map_mul, map_mul, ← PointFn.ofSection_eq huW', ← PointFn.ofSection_eq huW',
        ← PointFn.ofSection_eq huW', ← PointFn.ofSection_eq huW',
        PointFn.ofSection_map (s := t₁) (homOfLE inf_le_left).op huW',
        PointFn.ofSection_map (s := t₂) (homOfLE inf_le_left).op huW',
        PointFn.ofSection_map (s := s₁) (homOfLE inf_le_right).op huW',
        PointFn.ofSection_map (s := s₂) (homOfLE inf_le_right).op huW',
        hr_eq u (hN' u hu).1] at h1
      linear_combination h1
    have hant₁ : AnalyticOnNhd ℂ (fun u ↦ PointFn.ofSection t₁ (.of ℂ) (φ u)) N' := fun u hu ↦
      (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T (hN u (hN' u hu).1).1 (isRegularOn_ofSection t₁) (hN' u hu).2).2
    have hant₂ : AnalyticOnNhd ℂ (fun u ↦ PointFn.ofSection t₂ (.of ℂ) (φ u)) N' := fun u hu ↦
      (holomorphicAt_orbitK1Closure_point M 𝔫 c₀ T (hN u (hN' u hu).1).1 (isRegularOn_ofSection t₂) (hN' u hu).2).2
    rcases AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero
        (hant₁.sub (analyticOnNhd_const.mul hant₂))
        (han₂.mono fun u hu ↦ (hN' u hu).1) hN'_conn.isPreconnected hN'_open hmul0 with h1 | h2
    · exact sub_eq_zero.mp (h1 heN')
    · exfalso
      obtain ⟨b', hb'N', hb'_gen⟩ := exists_generic_orbitK1_in_open M 𝔫 c₀ T hN'_open
        ⟨e, heN'⟩ fun u hu ↦ (hN u (hN' u hu).1).1
      have hval := h2 hb'N'
      change PointFn.ofSection s₂ (.of ℂ) (φ b') = 0 at hval
      rw [ofSection_eq_genericPtFieldMap hb'_gen (hN b' (hN' b' hb'N').1).2 s₂] at hval
      have hgerm0 : X.germToFunctionField Wb s₂ = 0 :=
        (map_eq_zero_iff (genericPtFieldMap (φ b') hb'_gen).hom
          (genericPtFieldMap (φ b') hb'_gen).hom.injective).mp hval
      exact hs₂_ne0 (X.germToFunctionField_injective Wb (by rw [hgerm0, map_zero]))
  have hdisj : ∀ z₁ z₂ : ℂ, z₁ ≠ z₂ → Disjoint (interior (S z₁)) (interior (S z₂)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_iff]
    rintro b ⟨hb₁, hb₂⟩
    obtain ⟨b', hb'V, hb'_gen⟩ := exists_generic_orbitK1_in_open M 𝔫 c₀ T
      (isOpen_interior.inter isOpen_interior) ⟨b, hb₁, hb₂⟩
      fun u hu ↦ (interior_subset hu.1).1
    obtain ⟨W, hW, hb'W⟩ := exists_isAffineOpen_landsIn (φ b')
    have : Nonempty W := ⟨⟨_, landsIn_iff_mem.1 hb'W⟩⟩
    have : IsFractionRing Γ(X, W) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X W hW
    obtain ⟨s₁, s₂, hs₂_nzd, hs_eq⟩ := IsFractionRing.div_surjective (A := Γ(X, W)) y
    have hs₂_ne0 : s₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs₂_nzd
    have hs_mul : X.germToFunctionField W s₁ = y * X.germToFunctionField W s₂ := by
      have hne' : X.germToFunctionField W s₂ ≠ 0 :=
        (map_ne_zero_iff _ (X.germToFunctionField_injective W)).mpr hs₂_ne0
      change algebraMap Γ(X, W) X.functionField s₁ / algebraMap Γ(X, W) X.functionField s₂ = y at hs_eq
      exact (div_eq_iff hne').mp hs_eq
    have he₁ := (interior_subset hb'V.1).2 W hW hb'W s₁ s₂ hs_mul
    have he₂ := (interior_subset hb'V.2).2 W hW hb'W s₁ s₂ hs_mul
    have hs₂_val : PointFn.ofSection s₂ (.of ℂ) (φ b') ≠ 0 := by
      rw [ofSection_eq_genericPtFieldMap hb'_gen hb'W s₂]
      exact (map_ne_zero_iff (genericPtFieldMap (φ b') hb'_gen).hom
        (genericPtFieldMap (φ b') hb'_gen).hom.injective).mpr
        ((map_ne_zero_iff _ (X.germToFunctionField_injective W)).mpr hs₂_ne0)
    exact hne (mul_right_cancel₀ hs₂_val (he₁.symm.trans he₂))
  obtain ⟨b₀, hb₀⟩ := isConnected_halfSpaceSet (F := F) |>.nonempty
  obtain ⟨z₀, hz₀⟩ := hcover b₀ hb₀
  have hsub : halfSpaceSet F ⊆ interior (S z₀) := by
    let U₁ := interior (S z₀)
    let U₂ := ⋃ (z : ℂ) (_ : z ≠ z₀), interior (S z)
    have hU₂_open : IsOpen U₂ := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_interior
    have hU_cov : halfSpaceSet F ⊆ U₁ ∪ U₂ := fun b hb ↦ by
      obtain ⟨r, hr⟩ := hcover b hb
      by_cases hrz : r = z₀
      · exact Or.inl (show b ∈ interior (S z₀) by rwa [← hrz])
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨r, hrz, hr⟩)
    have hU_disj : halfSpaceSet F ∩ (U₁ ∩ U₂) = ∅ := by
      ext b; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro _ hb₁ hb₂
      obtain ⟨r, hrz, hbr⟩ := Set.mem_iUnion₂.mp hb₂
      exact Set.disjoint_left.mp (hdisj z₀ r (Ne.symm hrz)) hb₁ hbr
    have hnot : ¬ (halfSpaceSet F ∩ U₂).Nonempty := fun hne₂ ↦ by
      have := isConnected_halfSpaceSet.isPreconnected U₁ U₂ isOpen_interior hU₂_open hU_cov
        ⟨b₀, hb₀, hz₀⟩ hne₂
      rw [hU_disj] at this
      exact Set.not_nonempty_empty this
    intro b hb
    rcases hU_cov hb with h1 | h2
    · exact h1
    · exact absurd ⟨b, hb, h2⟩ hnot
  refine ⟨z₀, fun W _ hW τ hτW s₁ s₂ hs ↦ ?_⟩
  have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
  have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hφ_eq : φ (fun w ↦ (τ w : ℂ)) = ((orbitK1Closure M 𝔫 c₀ T).point τ).left := by
    simp only [φ, hτ_eq]
  have := (interior_subset (hsub hτ_mem)).2 W hW (hφ_eq.symm ▸ hτW) s₁ s₂ hs
  rwa [hφ_eq] at this

/-- Every element of `K(U'_{c₀, muLine})` algebraic over `M.KGlob` is fixed by
`orbitK1ScaleAct M 𝔫 c₀ a`. -/
theorem dominantFunctionFieldMap_orbitK1ScaleAct_eq_of_isAlgebraic
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (a : (ZMod (pPartNorm p 𝔫))ˣ)
    (y : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField)
    (hy : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
        isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      @IsAlgebraic M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField _ _
        (orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫)).toAlgebra y) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom y = y := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let X := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let α : X ⟶ X := (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom
  have : IsIso α := inferInstance
  obtain ⟨z₀, hz₀⟩ := exists_const_eval_of_isAlgebraic M 𝔫 c₀ (muLine P 𝔫) y hy
  obtain ⟨τ₀, hτ₀_gen⟩ := orbitK1_genericPoint_exists M 𝔫 c₀ (muLine P 𝔫)
  obtain ⟨W, hW, hτ₀W⟩ := exists_isAffineOpen_landsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left
  have hgenW : genericPoint X ∈ W := hτ₀_gen ▸ landsIn_iff_mem.1 hτ₀W
  have : Nonempty W := ⟨⟨genericPoint X, hgenW⟩⟩
  have : IsFractionRing Γ(X, W) X.functionField := functionField_isFractionRing_of_isAffineOpen X W hW
  obtain ⟨s₁, s₂, hs₂_nzd, hs_eq⟩ := IsFractionRing.div_surjective (A := Γ(X, W)) y
  have hs₂_ne0 : s₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs₂_nzd
  have hgs₂_ne0 : X.germToFunctionField W s₂ ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective W)).mpr hs₂_ne0
  have hs_mul : X.germToFunctionField W s₁ = y * X.germToFunctionField W s₂ := by
    change algebraMap Γ(X, W) X.functionField s₁ / algebraMap Γ(X, W) X.functionField s₂ = y at hs_eq
    exact (div_eq_iff hgs₂_ne0).mp hs_eq
  let W' : X.Opens := W ⊓ α ⁻¹ᵁ W
  have hgenW' : genericPoint X ∈ W' := ⟨hgenW, by
    change α (genericPoint X) ∈ W
    rwa [genericPoint_map_of_isDominant]⟩
  have : Nonempty W' := ⟨⟨genericPoint X, hgenW'⟩⟩
  let s_L : Γ(X, W') := α.appLE W W' inf_le_right s₁ * X.presheaf.map (homOfLE inf_le_left).op s₂
  let s_R : Γ(X, W') := X.presheaf.map (homOfLE inf_le_left).op s₁ * α.appLE W W' inf_le_right s₂
  have h_agree : ∀ τ : HilbertHalfSpace F,
      LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left W' →
      PointFn.ofSection s_L (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left =
        PointFn.ofSection s_R (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left := by
    intro τ hτW'
    have hτW : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left W :=
      hτW'.mono inf_le_left
    have hpt_α : ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫ α =
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((orbitScaleGamma0 M 𝔫 c₀ a)⁻¹ • τ)).left := by
      change ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ ≫ orbitK1ScaleActOver M 𝔫 c₀ a).left = _
      rw [orbitK1ScaleActOver_point]
    have hτ_αW : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
        ((orbitScaleGamma0 M 𝔫 c₀ a)⁻¹ • τ)).left W :=
      hpt_α ▸ landsIn_preimage.1 (hτW'.mono inf_le_right)
    rw [PointFn.ofSection_eq hτW', PointFn.ofSection_eq hτW', map_mul, map_mul,
      ← PointFn.ofSection_eq hτW', ← PointFn.ofSection_eq hτW',
      ← PointFn.ofSection_eq hτW', ← PointFn.ofSection_eq hτW',
      PointFn.ofSection_appLE α inf_le_right s₁ hτW',
      PointFn.ofSection_appLE α inf_le_right s₂ hτW',
      PointFn.ofSection_map (s := s₁) (homOfLE inf_le_left).op hτW',
      PointFn.ofSection_map (s := s₂) (homOfLE inf_le_left).op hτW',
      hpt_α, hz₀ W hW _ hτ_αW s₁ s₂ hs_mul, hz₀ W hW _ hτW s₁ s₂ hs_mul]
    ring
  have hg_eq := (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).isSeparatingFamily.pointFn_ext
    (isRegularOn_ofSection s_L) (isRegularOn_ofSection s_R) h_agree X.functionField
    (X.fromSpecStalk (genericPoint X)) (landsIn_fromSpecStalk hgenW')
  rw [PointFn.ofSection_fromSpecStalk hgenW' s_L, PointFn.ofSection_fromSpecStalk hgenW' s_R] at hg_eq
  change X.germToFunctionField W' s_L = X.germToFunctionField W' s_R at hg_eq
  have hα_germ (s : Γ(X, W)) :
      X.germToFunctionField W' (α.appLE W W' inf_le_right s) =
        dominantFunctionFieldMap α (X.germToFunctionField W s) := by
    have hcmp := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap α W) s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcmp
    have hres : X.germToFunctionField (α ⁻¹ᵁ W) (α.app W s) =
        X.germToFunctionField W' (α.appLE W W' inf_le_right s) :=
      (ConcreteCategory.congr_hom
        (X.presheaf.germ_res (homOfLE inf_le_right) (genericPoint X) hgenW') (α.app W s)).symm
    exact hres.symm.trans hcmp.symm
  have hres_germ (s : Γ(X, W)) :
      X.germToFunctionField W' (X.presheaf.map (homOfLE inf_le_left).op s) =
        X.germToFunctionField W s :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE inf_le_left) (genericPoint X) hgenW') s
  dsimp only [s_L, s_R] at hg_eq
  rw [map_mul, map_mul, hα_germ, hα_germ, hres_germ, hres_germ, hs_mul, map_mul] at hg_eq
  have hα_s₂_ne0 : dominantFunctionFieldMap α (X.germToFunctionField W s₂) ≠ 0 :=
    (map_ne_zero_iff (dominantFunctionFieldMap α).hom
      (dominantFunctionFieldMap α).hom.injective).mpr hgs₂_ne0
  have hfin : (dominantFunctionFieldMap α y) *
      (dominantFunctionFieldMap α (X.germToFunctionField W s₂) * X.germToFunctionField W s₂) =
      y * (dominantFunctionFieldMap α (X.germToFunctionField W s₂) * X.germToFunctionField W s₂) := by
    linear_combination hg_eq
  exact mul_right_cancel₀ (mul_ne_zero hα_s₂_ne0 hgs₂_ne0) hfin

end K1AlgConst

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
